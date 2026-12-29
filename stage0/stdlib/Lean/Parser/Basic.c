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
if (!lean_is_scalar(v_errorMsg_638_))
{
lean_object* v_pos_673_; lean_object* v_val_674_; uint8_t v_decide_675_; 
v_pos_673_ = lean_ctor_get(v_s_637_, 2);
lean_inc(v_pos_673_);
v_val_674_ = lean_ctor_get(v_errorMsg_638_, 0);
lean_inc(v_val_674_);
lean_dec_ref_known(v_errorMsg_638_, 1);
v_decide_675_ = lean_nat_dec_eq(v_pos_673_, v_pos_635_);
lean_dec(v_pos_673_);
if (v_decide_675_ == 0)
{
lean_dec(v_val_674_);
lean_dec(v_iniSz_636_);
lean_dec(v_pos_635_);
lean_dec_ref(v_c_633_);
lean_dec_ref(v_q_631_);
return v_s_637_;
}
else
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
lean_inc(v_pos_635_);
v___x_676_ = l_Lean_Parser_ParserState_restore(v_s_637_, v_iniSz_636_, v_pos_635_);
lean_dec(v_iniSz_636_);
v___x_677_ = lean_apply_2(v_q_631_, v_c_633_, v___x_676_);
v___x_678_ = l_Lean_Parser_mergeOrElseErrors(v___x_677_, v_val_674_, v_pos_635_, v_decide_675_);
lean_dec(v_pos_635_);
return v___x_678_;
}
}
else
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
uint8_t v___x_660_; 
v___x_660_ = lean_nat_dec_lt(v_pos_640_, v_pos_655_);
if (v___x_660_ == 0)
{
uint8_t v___x_661_; 
v___x_661_ = lean_nat_dec_lt(v_pos_655_, v_pos_640_);
lean_dec(v_pos_655_);
if (v___x_661_ == 0)
{
uint8_t v___x_662_; uint8_t v___x_663_; 
v___x_662_ = 2;
v___x_663_ = l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(v_antiquotBehavior_632_, v___x_662_);
if (v___x_663_ == 0)
{
lean_dec_ref(v_stxStack_654_);
lean_dec(v___x_645_);
goto v___jp_651_;
}
else
{
lean_object* v___x_664_; uint8_t v___x_665_; 
v___x_664_ = l_Lean_Parser_ParserState_stackSize(v_s_650_);
v___x_665_ = lean_nat_dec_eq(v___x_664_, v___x_645_);
lean_dec(v___x_645_);
lean_dec(v___x_664_);
if (v___x_665_ == 0)
{
lean_dec_ref(v_stxStack_654_);
goto v___jp_651_;
}
else
{
lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_666_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_654_);
lean_dec_ref(v_stxStack_654_);
lean_inc(v___x_666_);
v___x_667_ = l_Lean_Syntax_isAntiquots(v___x_666_);
if (v___x_667_ == 0)
{
lean_dec(v___x_666_);
goto v___jp_651_;
}
else
{
lean_object* v_s_668_; lean_object* v_s_669_; lean_object* v_s_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
lean_dec(v_pos_640_);
v_s_668_ = l_Lean_Parser_ParserState_popSyntax(v_s_650_);
v_s_669_ = l_Lean_Parser_orelseFnCore___lam__0(v_pBack_647_, v_s_668_);
v_s_670_ = l_Lean_Parser_orelseFnCore___lam__0(v___x_666_, v_s_669_);
v___x_671_ = ((lean_object*)(l_Lean_Parser_orelseFnCore___lam__0___closed__1));
v___x_672_ = l_Lean_Parser_ParserState_mkNode(v_s_670_, v___x_671_, v_iniSz_636_);
lean_dec(v_iniSz_636_);
return v___x_672_;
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
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore___boxed(lean_object* v_p_679_, lean_object* v_q_680_, lean_object* v_antiquotBehavior_681_, lean_object* v_c_682_, lean_object* v_s_683_){
_start:
{
uint8_t v_antiquotBehavior_boxed_684_; lean_object* v_res_685_; 
v_antiquotBehavior_boxed_684_ = lean_unbox(v_antiquotBehavior_681_);
v_res_685_ = l_Lean_Parser_orelseFnCore(v_p_679_, v_q_680_, v_antiquotBehavior_boxed_684_, v_c_682_, v_s_683_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFn(lean_object* v_p_686_, lean_object* v_q_687_, lean_object* v_a_688_, lean_object* v_a_689_){
_start:
{
uint8_t v___x_690_; lean_object* v___x_691_; 
v___x_690_ = 2;
v___x_691_ = l_Lean_Parser_orelseFnCore(v_p_686_, v_q_687_, v___x_690_, v_a_688_, v_a_689_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseInfo(lean_object* v_p_692_, lean_object* v_q_693_){
_start:
{
lean_object* v_collectTokens_694_; lean_object* v_collectKinds_695_; lean_object* v_firstTokens_696_; lean_object* v_collectTokens_697_; lean_object* v_collectKinds_698_; lean_object* v_firstTokens_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_709_; 
v_collectTokens_694_ = lean_ctor_get(v_p_692_, 0);
lean_inc_ref(v_collectTokens_694_);
v_collectKinds_695_ = lean_ctor_get(v_p_692_, 1);
lean_inc_ref(v_collectKinds_695_);
v_firstTokens_696_ = lean_ctor_get(v_p_692_, 2);
lean_inc(v_firstTokens_696_);
lean_dec_ref(v_p_692_);
v_collectTokens_697_ = lean_ctor_get(v_q_693_, 0);
v_collectKinds_698_ = lean_ctor_get(v_q_693_, 1);
v_firstTokens_699_ = lean_ctor_get(v_q_693_, 2);
v_isSharedCheck_709_ = !lean_is_exclusive(v_q_693_);
if (v_isSharedCheck_709_ == 0)
{
v___x_701_ = v_q_693_;
v_isShared_702_ = v_isSharedCheck_709_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_firstTokens_699_);
lean_inc(v_collectKinds_698_);
lean_inc(v_collectTokens_697_);
lean_dec(v_q_693_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_709_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___f_703_; lean_object* v___f_704_; lean_object* v___x_705_; lean_object* v___x_707_; 
v___f_703_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_703_, 0, v_collectKinds_698_);
lean_closure_set(v___f_703_, 1, v_collectKinds_695_);
v___f_704_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_704_, 0, v_collectTokens_697_);
lean_closure_set(v___f_704_, 1, v_collectTokens_694_);
v___x_705_ = l_Lean_Parser_FirstTokens_merge(v_firstTokens_696_, v_firstTokens_699_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 2, v___x_705_);
lean_ctor_set(v___x_701_, 1, v___f_703_);
lean_ctor_set(v___x_701_, 0, v___f_704_);
v___x_707_ = v___x_701_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v___f_704_);
lean_ctor_set(v_reuseFailAlloc_708_, 1, v___f_703_);
lean_ctor_set(v_reuseFailAlloc_708_, 2, v___x_705_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
return v___x_707_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instOrElseParserFn___lam__0(lean_object* v_p1_710_, lean_object* v_p2_711_, lean_object* v___y_712_, lean_object* v___y_713_){
_start:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_714_ = lean_box(0);
v___x_715_ = lean_apply_1(v_p2_711_, v___x_714_);
v___x_716_ = l_Lean_Parser_orelseFn(v_p1_710_, v___x_715_, v___y_712_, v___y_713_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelse(lean_object* v_p_719_, lean_object* v_q_720_){
_start:
{
lean_object* v_info_721_; lean_object* v_fn_722_; lean_object* v_info_723_; lean_object* v_fn_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_733_; 
v_info_721_ = lean_ctor_get(v_p_719_, 0);
lean_inc_ref(v_info_721_);
v_fn_722_ = lean_ctor_get(v_p_719_, 1);
lean_inc_ref(v_fn_722_);
lean_dec_ref(v_p_719_);
v_info_723_ = lean_ctor_get(v_q_720_, 0);
v_fn_724_ = lean_ctor_get(v_q_720_, 1);
v_isSharedCheck_733_ = !lean_is_exclusive(v_q_720_);
if (v_isSharedCheck_733_ == 0)
{
v___x_726_ = v_q_720_;
v_isShared_727_ = v_isSharedCheck_733_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_fn_724_);
lean_inc(v_info_723_);
lean_dec(v_q_720_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_733_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_731_; 
v___x_728_ = l_Lean_Parser_orelseInfo(v_info_721_, v_info_723_);
v___x_729_ = lean_alloc_closure((void*)(l_Lean_Parser_orelseFn), 4, 2);
lean_closure_set(v___x_729_, 0, v_fn_722_);
lean_closure_set(v___x_729_, 1, v_fn_724_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 1, v___x_729_);
lean_ctor_set(v___x_726_, 0, v___x_728_);
v___x_731_ = v___x_726_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_728_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v___x_729_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1(){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_741_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1));
v___x_742_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__2));
v___x_743_ = l_Lean_addBuiltinDocString(v___x_741_, v___x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___boxed(lean_object* v_a_744_){
_start:
{
lean_object* v_res_745_; 
v_res_745_ = l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1();
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instOrElseParser___lam__0(lean_object* v_a_746_, lean_object* v_b_747_){
_start:
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_748_ = lean_box(0);
v___x_749_ = lean_apply_1(v_b_747_, v___x_748_);
v___x_750_ = l_Lean_Parser_orelse(v_a_746_, v___x_749_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_noFirstTokenInfo(lean_object* v_info_753_){
_start:
{
lean_object* v_collectTokens_754_; lean_object* v_collectKinds_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_763_; 
v_collectTokens_754_ = lean_ctor_get(v_info_753_, 0);
v_collectKinds_755_ = lean_ctor_get(v_info_753_, 1);
v_isSharedCheck_763_ = !lean_is_exclusive(v_info_753_);
if (v_isSharedCheck_763_ == 0)
{
lean_object* v_unused_764_; 
v_unused_764_ = lean_ctor_get(v_info_753_, 2);
lean_dec(v_unused_764_);
v___x_757_ = v_info_753_;
v_isShared_758_ = v_isSharedCheck_763_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_collectKinds_755_);
lean_inc(v_collectTokens_754_);
lean_dec(v_info_753_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_763_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_759_; lean_object* v___x_761_; 
v___x_759_ = lean_box(1);
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 2, v___x_759_);
v___x_761_ = v___x_757_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_collectTokens_754_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_collectKinds_755_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v___x_759_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_atomicFn(lean_object* v_p_765_, lean_object* v_c_766_, lean_object* v_s_767_){
_start:
{
lean_object* v_pos_768_; lean_object* v___x_769_; lean_object* v_errorMsg_770_; 
v_pos_768_ = lean_ctor_get(v_s_767_, 2);
lean_inc(v_pos_768_);
v___x_769_ = lean_apply_2(v_p_765_, v_c_766_, v_s_767_);
v_errorMsg_770_ = lean_ctor_get(v___x_769_, 4);
lean_inc(v_errorMsg_770_);
if (lean_obj_tag(v_errorMsg_770_) == 1)
{
lean_object* v_stxStack_771_; lean_object* v_lhsPrec_772_; lean_object* v_cache_773_; lean_object* v_recoveredErrors_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_781_; 
v_stxStack_771_ = lean_ctor_get(v___x_769_, 0);
v_lhsPrec_772_ = lean_ctor_get(v___x_769_, 1);
v_cache_773_ = lean_ctor_get(v___x_769_, 3);
v_recoveredErrors_774_ = lean_ctor_get(v___x_769_, 5);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_769_);
if (v_isSharedCheck_781_ == 0)
{
lean_object* v_unused_782_; lean_object* v_unused_783_; 
v_unused_782_ = lean_ctor_get(v___x_769_, 4);
lean_dec(v_unused_782_);
v_unused_783_ = lean_ctor_get(v___x_769_, 2);
lean_dec(v_unused_783_);
v___x_776_ = v___x_769_;
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_recoveredErrors_774_);
lean_inc(v_cache_773_);
lean_inc(v_lhsPrec_772_);
lean_inc(v_stxStack_771_);
lean_dec(v___x_769_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_779_; 
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 2, v_pos_768_);
v___x_779_ = v___x_776_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_stxStack_771_);
lean_ctor_set(v_reuseFailAlloc_780_, 1, v_lhsPrec_772_);
lean_ctor_set(v_reuseFailAlloc_780_, 2, v_pos_768_);
lean_ctor_set(v_reuseFailAlloc_780_, 3, v_cache_773_);
lean_ctor_set(v_reuseFailAlloc_780_, 4, v_errorMsg_770_);
lean_ctor_set(v_reuseFailAlloc_780_, 5, v_recoveredErrors_774_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
}
else
{
lean_dec(v_errorMsg_770_);
lean_dec(v_pos_768_);
return v___x_769_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_atomic(lean_object* v_p_784_){
_start:
{
lean_object* v_info_785_; lean_object* v_fn_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_794_; 
v_info_785_ = lean_ctor_get(v_p_784_, 0);
v_fn_786_ = lean_ctor_get(v_p_784_, 1);
v_isSharedCheck_794_ = !lean_is_exclusive(v_p_784_);
if (v_isSharedCheck_794_ == 0)
{
v___x_788_ = v_p_784_;
v_isShared_789_ = v_isSharedCheck_794_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_fn_786_);
lean_inc(v_info_785_);
lean_dec(v_p_784_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_794_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_790_; lean_object* v___x_792_; 
v___x_790_ = lean_alloc_closure((void*)(l_Lean_Parser_atomicFn), 3, 1);
lean_closure_set(v___x_790_, 0, v_fn_786_);
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 1, v___x_790_);
v___x_792_ = v___x_788_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_info_785_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v___x_790_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1(){
_start:
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_802_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1));
v___x_803_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__2));
v___x_804_ = l_Lean_addBuiltinDocString(v___x_802_, v___x_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___boxed(lean_object* v_a_805_){
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1();
return v_res_806_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqRecoveryContext_beq(lean_object* v_x_807_, lean_object* v_x_808_){
_start:
{
lean_object* v_initialPos_809_; lean_object* v_initialSize_810_; lean_object* v_initialPos_811_; lean_object* v_initialSize_812_; uint8_t v_decide_813_; 
v_initialPos_809_ = lean_ctor_get(v_x_807_, 0);
v_initialSize_810_ = lean_ctor_get(v_x_807_, 1);
v_initialPos_811_ = lean_ctor_get(v_x_808_, 0);
v_initialSize_812_ = lean_ctor_get(v_x_808_, 1);
v_decide_813_ = lean_nat_dec_eq(v_initialPos_809_, v_initialPos_811_);
if (v_decide_813_ == 0)
{
return v_decide_813_;
}
else
{
uint8_t v___x_814_; 
v___x_814_ = lean_nat_dec_eq(v_initialSize_810_, v_initialSize_812_);
return v___x_814_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqRecoveryContext_beq___boxed(lean_object* v_x_815_, lean_object* v_x_816_){
_start:
{
uint8_t v_res_817_; lean_object* v_r_818_; 
v_res_817_ = l_Lean_Parser_instBEqRecoveryContext_beq(v_x_815_, v_x_816_);
lean_dec_ref(v_x_816_);
lean_dec_ref(v_x_815_);
v_r_818_ = lean_box(v_res_817_);
return v_r_818_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instDecidableEqRecoveryContext_decEq(lean_object* v_x_821_, lean_object* v_x_822_){
_start:
{
lean_object* v_initialPos_823_; lean_object* v_initialSize_824_; lean_object* v_initialPos_825_; lean_object* v_initialSize_826_; uint8_t v_decide_827_; 
v_initialPos_823_ = lean_ctor_get(v_x_821_, 0);
v_initialSize_824_ = lean_ctor_get(v_x_821_, 1);
v_initialPos_825_ = lean_ctor_get(v_x_822_, 0);
v_initialSize_826_ = lean_ctor_get(v_x_822_, 1);
v_decide_827_ = lean_nat_dec_eq(v_initialPos_823_, v_initialPos_825_);
if (v_decide_827_ == 0)
{
return v_decide_827_;
}
else
{
uint8_t v___x_828_; 
v___x_828_ = lean_nat_dec_eq(v_initialSize_824_, v_initialSize_826_);
return v___x_828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instDecidableEqRecoveryContext_decEq___boxed(lean_object* v_x_829_, lean_object* v_x_830_){
_start:
{
uint8_t v_res_831_; lean_object* v_r_832_; 
v_res_831_ = l_Lean_Parser_instDecidableEqRecoveryContext_decEq(v_x_829_, v_x_830_);
lean_dec_ref(v_x_830_);
lean_dec_ref(v_x_829_);
v_r_832_ = lean_box(v_res_831_);
return v_r_832_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instDecidableEqRecoveryContext(lean_object* v_x_833_, lean_object* v_x_834_){
_start:
{
uint8_t v___x_835_; 
v___x_835_ = l_Lean_Parser_instDecidableEqRecoveryContext_decEq(v_x_833_, v_x_834_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instDecidableEqRecoveryContext___boxed(lean_object* v_x_836_, lean_object* v_x_837_){
_start:
{
uint8_t v_res_838_; lean_object* v_r_839_; 
v_res_838_ = l_Lean_Parser_instDecidableEqRecoveryContext(v_x_836_, v_x_837_);
lean_dec_ref(v_x_837_);
lean_dec_ref(v_x_836_);
v_r_839_ = lean_box(v_res_838_);
return v_r_839_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_853_ = lean_unsigned_to_nat(14u);
v___x_854_ = lean_nat_to_int(v___x_853_);
return v___x_854_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_867_ = lean_unsigned_to_nat(15u);
v___x_868_ = lean_nat_to_int(v___x_867_);
return v___x_868_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_869_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__0));
v___x_870_ = lean_string_length(v___x_869_);
return v___x_870_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_871_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17);
v___x_872_ = lean_nat_to_int(v___x_871_);
return v___x_872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg(lean_object* v_x_875_){
_start:
{
lean_object* v_initialPos_876_; lean_object* v_initialSize_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_915_; 
v_initialPos_876_ = lean_ctor_get(v_x_875_, 0);
v_initialSize_877_ = lean_ctor_get(v_x_875_, 1);
v_isSharedCheck_915_ = !lean_is_exclusive(v_x_875_);
if (v_isSharedCheck_915_ == 0)
{
v___x_879_ = v_x_875_;
v_isShared_880_ = v_isSharedCheck_915_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_initialSize_877_);
lean_inc(v_initialPos_876_);
lean_dec(v_x_875_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_915_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_888_; 
v___x_881_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__5));
v___x_882_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__6));
v___x_883_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7);
v___x_884_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__9));
v___x_885_ = l_Nat_reprFast(v_initialPos_876_);
lean_dec(v_initialPos_876_);
v___x_886_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_886_, 0, v___x_885_);
if (v_isShared_880_ == 0)
{
lean_ctor_set_tag(v___x_879_, 5);
lean_ctor_set(v___x_879_, 1, v___x_886_);
lean_ctor_set(v___x_879_, 0, v___x_884_);
v___x_888_ = v___x_879_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v___x_884_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v___x_886_);
v___x_888_ = v_reuseFailAlloc_914_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; uint8_t v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_889_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__11));
v___x_890_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_888_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_883_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = 0;
v___x_893_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_893_, 0, v___x_891_);
lean_ctor_set_uint8(v___x_893_, sizeof(void*)*1, v___x_892_);
v___x_894_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_882_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__13));
v___x_896_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_894_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v___x_897_ = lean_box(1);
v___x_898_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_896_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
v___x_899_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__15));
v___x_900_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_898_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_901_, 0, v___x_900_);
lean_ctor_set(v___x_901_, 1, v___x_881_);
v___x_902_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16);
v___x_903_ = l_Nat_reprFast(v_initialSize_877_);
lean_dec(v_initialSize_877_);
v___x_904_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
v___x_905_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_902_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
v___x_906_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_906_, 0, v___x_905_);
lean_ctor_set_uint8(v___x_906_, sizeof(void*)*1, v___x_892_);
v___x_907_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_901_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
v___x_908_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18);
v___x_909_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__19));
v___x_910_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_909_);
lean_ctor_set(v___x_910_, 1, v___x_907_);
v___x_911_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_911_, 0, v___x_910_);
lean_ctor_set(v___x_911_, 1, v___x_889_);
v___x_912_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_912_, 0, v___x_908_);
lean_ctor_set(v___x_912_, 1, v___x_911_);
v___x_913_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_913_, 0, v___x_912_);
lean_ctor_set_uint8(v___x_913_, sizeof(void*)*1, v___x_892_);
return v___x_913_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr(lean_object* v_x_916_, lean_object* v_prec_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = l_Lean_Parser_instReprRecoveryContext_repr___redArg(v_x_916_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr___boxed(lean_object* v_x_919_, lean_object* v_prec_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l_Lean_Parser_instReprRecoveryContext_repr(v_x_919_, v_prec_920_);
lean_dec(v_prec_920_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recoverFn(lean_object* v_p_924_, lean_object* v_recover_925_, lean_object* v_c_926_, lean_object* v_s_927_){
_start:
{
lean_object* v_stxStack_928_; lean_object* v_pos_929_; lean_object* v_s_930_; lean_object* v_errorMsg_931_; 
v_stxStack_928_ = lean_ctor_get(v_s_927_, 0);
lean_inc_ref(v_stxStack_928_);
v_pos_929_ = lean_ctor_get(v_s_927_, 2);
lean_inc(v_pos_929_);
lean_inc_ref(v_c_926_);
v_s_930_ = lean_apply_2(v_p_924_, v_c_926_, v_s_927_);
v_errorMsg_931_ = lean_ctor_get(v_s_930_, 4);
lean_inc(v_errorMsg_931_);
if (lean_obj_tag(v_errorMsg_931_) == 1)
{
lean_object* v_stxStack_932_; lean_object* v_lhsPrec_933_; lean_object* v_pos_934_; lean_object* v_cache_935_; lean_object* v_recoveredErrors_936_; lean_object* v_val_937_; lean_object* v_iniSz_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v_s_x27_942_; lean_object* v_stxStack_943_; lean_object* v_pos_944_; lean_object* v_errorMsg_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_956_; 
v_stxStack_932_ = lean_ctor_get(v_s_930_, 0);
lean_inc_ref(v_stxStack_932_);
v_lhsPrec_933_ = lean_ctor_get(v_s_930_, 1);
lean_inc_n(v_lhsPrec_933_, 2);
v_pos_934_ = lean_ctor_get(v_s_930_, 2);
lean_inc(v_pos_934_);
v_cache_935_ = lean_ctor_get(v_s_930_, 3);
lean_inc_ref_n(v_cache_935_, 2);
v_recoveredErrors_936_ = lean_ctor_get(v_s_930_, 5);
lean_inc_ref_n(v_recoveredErrors_936_, 2);
v_val_937_ = lean_ctor_get(v_errorMsg_931_, 0);
lean_inc(v_val_937_);
lean_dec_ref_known(v_errorMsg_931_, 1);
v_iniSz_938_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_928_);
lean_dec_ref(v_stxStack_928_);
v___x_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_939_, 0, v_pos_929_);
lean_ctor_set(v___x_939_, 1, v_iniSz_938_);
v___x_940_ = lean_box(0);
v___x_941_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_941_, 0, v_stxStack_932_);
lean_ctor_set(v___x_941_, 1, v_lhsPrec_933_);
lean_ctor_set(v___x_941_, 2, v_pos_934_);
lean_ctor_set(v___x_941_, 3, v_cache_935_);
lean_ctor_set(v___x_941_, 4, v___x_940_);
lean_ctor_set(v___x_941_, 5, v_recoveredErrors_936_);
v_s_x27_942_ = lean_apply_3(v_recover_925_, v___x_939_, v_c_926_, v___x_941_);
v_stxStack_943_ = lean_ctor_get(v_s_x27_942_, 0);
v_pos_944_ = lean_ctor_get(v_s_x27_942_, 2);
v_errorMsg_945_ = lean_ctor_get(v_s_x27_942_, 4);
v_isSharedCheck_956_ = !lean_is_exclusive(v_s_x27_942_);
if (v_isSharedCheck_956_ == 0)
{
lean_object* v_unused_957_; lean_object* v_unused_958_; lean_object* v_unused_959_; 
v_unused_957_ = lean_ctor_get(v_s_x27_942_, 5);
lean_dec(v_unused_957_);
v_unused_958_ = lean_ctor_get(v_s_x27_942_, 3);
lean_dec(v_unused_958_);
v_unused_959_ = lean_ctor_get(v_s_x27_942_, 1);
lean_dec(v_unused_959_);
v___x_947_ = v_s_x27_942_;
v_isShared_948_ = v_isSharedCheck_956_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_errorMsg_945_);
lean_inc(v_pos_944_);
lean_inc(v_stxStack_943_);
lean_dec(v_s_x27_942_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_956_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
uint8_t v___x_949_; 
v___x_949_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_945_, v___x_940_);
lean_dec(v_errorMsg_945_);
if (v___x_949_ == 0)
{
lean_del_object(v___x_947_);
lean_dec(v_pos_944_);
lean_dec_ref(v_stxStack_943_);
lean_dec(v_val_937_);
lean_dec_ref(v_recoveredErrors_936_);
lean_dec_ref(v_cache_935_);
lean_dec(v_lhsPrec_933_);
return v_s_930_;
}
else
{
lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_954_; 
lean_dec_ref(v_s_930_);
lean_inc_ref(v_stxStack_943_);
v___x_950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_950_, 0, v_stxStack_943_);
lean_ctor_set(v___x_950_, 1, v_val_937_);
lean_inc(v_pos_944_);
v___x_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_951_, 0, v_pos_944_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
v___x_952_ = lean_array_push(v_recoveredErrors_936_, v___x_951_);
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 5, v___x_952_);
lean_ctor_set(v___x_947_, 4, v___x_940_);
lean_ctor_set(v___x_947_, 3, v_cache_935_);
lean_ctor_set(v___x_947_, 1, v_lhsPrec_933_);
v___x_954_ = v___x_947_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_stxStack_943_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v_lhsPrec_933_);
lean_ctor_set(v_reuseFailAlloc_955_, 2, v_pos_944_);
lean_ctor_set(v_reuseFailAlloc_955_, 3, v_cache_935_);
lean_ctor_set(v_reuseFailAlloc_955_, 4, v___x_940_);
lean_ctor_set(v_reuseFailAlloc_955_, 5, v___x_952_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
else
{
lean_dec(v_errorMsg_931_);
lean_dec(v_pos_929_);
lean_dec_ref(v_stxStack_928_);
lean_dec_ref(v_c_926_);
lean_dec_ref(v_recover_925_);
return v_s_930_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover_x27___lam__0(lean_object* v_handler_960_, lean_object* v_s_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
lean_object* v___x_964_; lean_object* v_fn_965_; lean_object* v___x_966_; 
v___x_964_ = lean_apply_1(v_handler_960_, v_s_961_);
v_fn_965_ = lean_ctor_get(v___x_964_, 1);
lean_inc_ref(v_fn_965_);
lean_dec_ref(v___x_964_);
v___x_966_ = lean_apply_2(v_fn_965_, v___y_962_, v___y_963_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover_x27(lean_object* v_parser_967_, lean_object* v_handler_968_){
_start:
{
lean_object* v_info_969_; lean_object* v_fn_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_979_; 
v_info_969_ = lean_ctor_get(v_parser_967_, 0);
v_fn_970_ = lean_ctor_get(v_parser_967_, 1);
v_isSharedCheck_979_ = !lean_is_exclusive(v_parser_967_);
if (v_isSharedCheck_979_ == 0)
{
v___x_972_ = v_parser_967_;
v_isShared_973_ = v_isSharedCheck_979_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_fn_970_);
lean_inc(v_info_969_);
lean_dec(v_parser_967_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_979_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___f_974_; lean_object* v___x_975_; lean_object* v___x_977_; 
v___f_974_ = lean_alloc_closure((void*)(l_Lean_Parser_recover_x27___lam__0), 4, 1);
lean_closure_set(v___f_974_, 0, v_handler_968_);
v___x_975_ = lean_alloc_closure((void*)(l_Lean_Parser_recoverFn), 4, 2);
lean_closure_set(v___x_975_, 0, v_fn_970_);
lean_closure_set(v___x_975_, 1, v___f_974_);
if (v_isShared_973_ == 0)
{
lean_ctor_set(v___x_972_, 1, v___x_975_);
v___x_977_ = v___x_972_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_info_969_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v___x_975_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1(){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_987_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1));
v___x_988_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__2));
v___x_989_ = l_Lean_addBuiltinDocString(v___x_987_, v___x_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___boxed(lean_object* v_a_990_){
_start:
{
lean_object* v_res_991_; 
v_res_991_ = l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1();
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover___lam__0(lean_object* v_handler_992_, lean_object* v_x_993_){
_start:
{
lean_inc_ref(v_handler_992_);
return v_handler_992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover___lam__0___boxed(lean_object* v_handler_994_, lean_object* v_x_995_){
_start:
{
lean_object* v_res_996_; 
v_res_996_ = l_Lean_Parser_recover___lam__0(v_handler_994_, v_x_995_);
lean_dec_ref(v_x_995_);
lean_dec_ref(v_handler_994_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover(lean_object* v_parser_997_, lean_object* v_handler_998_){
_start:
{
lean_object* v___f_999_; lean_object* v___x_1000_; 
v___f_999_ = lean_alloc_closure((void*)(l_Lean_Parser_recover___lam__0___boxed), 2, 1);
lean_closure_set(v___f_999_, 0, v_handler_998_);
v___x_1000_ = l_Lean_Parser_recover_x27(v_parser_997_, v___f_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1(){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1008_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1));
v___x_1009_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__2));
v___x_1010_ = l_Lean_addBuiltinDocString(v___x_1008_, v___x_1009_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___boxed(lean_object* v_a_1011_){
_start:
{
lean_object* v_res_1012_; 
v_res_1012_ = l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1();
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalFn(lean_object* v_p_1016_, lean_object* v_c_1017_, lean_object* v_s_1018_){
_start:
{
lean_object* v_pos_1019_; lean_object* v_iniSz_1020_; lean_object* v___y_1022_; lean_object* v_s_1025_; lean_object* v_pos_1026_; lean_object* v_errorMsg_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; 
v_pos_1019_ = lean_ctor_get(v_s_1018_, 2);
lean_inc(v_pos_1019_);
v_iniSz_1020_ = l_Lean_Parser_ParserState_stackSize(v_s_1018_);
v_s_1025_ = lean_apply_2(v_p_1016_, v_c_1017_, v_s_1018_);
v_pos_1026_ = lean_ctor_get(v_s_1025_, 2);
lean_inc(v_pos_1026_);
v_errorMsg_1027_ = lean_ctor_get(v_s_1025_, 4);
lean_inc(v_errorMsg_1027_);
v___x_1028_ = lean_box(0);
v___x_1029_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1027_, v___x_1028_);
lean_dec(v_errorMsg_1027_);
if (v___x_1029_ == 0)
{
uint8_t v_decide_1030_; 
v_decide_1030_ = lean_nat_dec_eq(v_pos_1026_, v_pos_1019_);
lean_dec(v_pos_1026_);
if (v_decide_1030_ == 0)
{
lean_dec(v_pos_1019_);
v___y_1022_ = v_s_1025_;
goto v___jp_1021_;
}
else
{
lean_object* v___x_1031_; 
v___x_1031_ = l_Lean_Parser_ParserState_restore(v_s_1025_, v_iniSz_1020_, v_pos_1019_);
v___y_1022_ = v___x_1031_;
goto v___jp_1021_;
}
}
else
{
lean_dec(v_pos_1026_);
lean_dec(v_pos_1019_);
v___y_1022_ = v_s_1025_;
goto v___jp_1021_;
}
v___jp_1021_:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1023_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1024_ = l_Lean_Parser_ParserState_mkNode(v___y_1022_, v___x_1023_, v_iniSz_1020_);
lean_dec(v_iniSz_1020_);
return v___x_1024_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalInfo(lean_object* v_p_1032_){
_start:
{
lean_object* v_collectTokens_1033_; lean_object* v_collectKinds_1034_; lean_object* v_firstTokens_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1043_; 
v_collectTokens_1033_ = lean_ctor_get(v_p_1032_, 0);
v_collectKinds_1034_ = lean_ctor_get(v_p_1032_, 1);
v_firstTokens_1035_ = lean_ctor_get(v_p_1032_, 2);
v_isSharedCheck_1043_ = !lean_is_exclusive(v_p_1032_);
if (v_isSharedCheck_1043_ == 0)
{
v___x_1037_ = v_p_1032_;
v_isShared_1038_ = v_isSharedCheck_1043_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_firstTokens_1035_);
lean_inc(v_collectKinds_1034_);
lean_inc(v_collectTokens_1033_);
lean_dec(v_p_1032_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1043_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v___x_1039_; lean_object* v___x_1041_; 
v___x_1039_ = l_Lean_Parser_FirstTokens_toOptional(v_firstTokens_1035_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 2, v___x_1039_);
v___x_1041_ = v___x_1037_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v_collectTokens_1033_);
lean_ctor_set(v_reuseFailAlloc_1042_, 1, v_collectKinds_1034_);
lean_ctor_set(v_reuseFailAlloc_1042_, 2, v___x_1039_);
v___x_1041_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
return v___x_1041_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalNoAntiquot(lean_object* v_p_1044_){
_start:
{
lean_object* v_info_1045_; lean_object* v_fn_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1055_; 
v_info_1045_ = lean_ctor_get(v_p_1044_, 0);
v_fn_1046_ = lean_ctor_get(v_p_1044_, 1);
v_isSharedCheck_1055_ = !lean_is_exclusive(v_p_1044_);
if (v_isSharedCheck_1055_ == 0)
{
v___x_1048_ = v_p_1044_;
v_isShared_1049_ = v_isSharedCheck_1055_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_fn_1046_);
lean_inc(v_info_1045_);
lean_dec(v_p_1044_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1055_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1053_; 
v___x_1050_ = l_Lean_Parser_optionalInfo(v_info_1045_);
v___x_1051_ = lean_alloc_closure((void*)(l_Lean_Parser_optionalFn), 3, 1);
lean_closure_set(v___x_1051_, 0, v_fn_1046_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 1, v___x_1051_);
lean_ctor_set(v___x_1048_, 0, v___x_1050_);
v___x_1053_ = v___x_1048_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v___x_1050_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v___x_1051_);
v___x_1053_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
return v___x_1053_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_lookaheadFn(lean_object* v_p_1056_, lean_object* v_c_1057_, lean_object* v_s_1058_){
_start:
{
lean_object* v_pos_1059_; lean_object* v_iniSz_1060_; lean_object* v_s_1061_; lean_object* v_errorMsg_1062_; lean_object* v___x_1063_; uint8_t v___x_1064_; 
v_pos_1059_ = lean_ctor_get(v_s_1058_, 2);
lean_inc(v_pos_1059_);
v_iniSz_1060_ = l_Lean_Parser_ParserState_stackSize(v_s_1058_);
v_s_1061_ = lean_apply_2(v_p_1056_, v_c_1057_, v_s_1058_);
v_errorMsg_1062_ = lean_ctor_get(v_s_1061_, 4);
lean_inc(v_errorMsg_1062_);
v___x_1063_ = lean_box(0);
v___x_1064_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1062_, v___x_1063_);
lean_dec(v_errorMsg_1062_);
if (v___x_1064_ == 0)
{
lean_dec(v_iniSz_1060_);
lean_dec(v_pos_1059_);
return v_s_1061_;
}
else
{
lean_object* v___x_1065_; 
v___x_1065_ = l_Lean_Parser_ParserState_restore(v_s_1061_, v_iniSz_1060_, v_pos_1059_);
lean_dec(v_iniSz_1060_);
return v___x_1065_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_lookahead(lean_object* v_p_1066_){
_start:
{
lean_object* v_info_1067_; lean_object* v_fn_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1076_; 
v_info_1067_ = lean_ctor_get(v_p_1066_, 0);
v_fn_1068_ = lean_ctor_get(v_p_1066_, 1);
v_isSharedCheck_1076_ = !lean_is_exclusive(v_p_1066_);
if (v_isSharedCheck_1076_ == 0)
{
v___x_1070_ = v_p_1066_;
v_isShared_1071_ = v_isSharedCheck_1076_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_fn_1068_);
lean_inc(v_info_1067_);
lean_dec(v_p_1066_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1076_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
lean_object* v___x_1072_; lean_object* v___x_1074_; 
v___x_1072_ = lean_alloc_closure((void*)(l_Lean_Parser_lookaheadFn), 3, 1);
lean_closure_set(v___x_1072_, 0, v_fn_1068_);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 1, v___x_1072_);
v___x_1074_ = v___x_1070_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v_info_1067_);
lean_ctor_set(v_reuseFailAlloc_1075_, 1, v___x_1072_);
v___x_1074_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
return v___x_1074_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1(){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1084_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1));
v___x_1085_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__2));
v___x_1086_ = l_Lean_addBuiltinDocString(v___x_1084_, v___x_1085_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___boxed(lean_object* v_a_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1();
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedByFn(lean_object* v_p_1090_, lean_object* v_msg_1091_, lean_object* v_c_1092_, lean_object* v_s_1093_){
_start:
{
lean_object* v_pos_1094_; lean_object* v_iniSz_1095_; lean_object* v_s_1096_; lean_object* v_errorMsg_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; 
v_pos_1094_ = lean_ctor_get(v_s_1093_, 2);
lean_inc(v_pos_1094_);
v_iniSz_1095_ = l_Lean_Parser_ParserState_stackSize(v_s_1093_);
v_s_1096_ = lean_apply_2(v_p_1090_, v_c_1092_, v_s_1093_);
v_errorMsg_1097_ = lean_ctor_get(v_s_1096_, 4);
lean_inc(v_errorMsg_1097_);
v___x_1098_ = lean_box(0);
v___x_1099_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1097_, v___x_1098_);
lean_dec(v_errorMsg_1097_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; 
v___x_1100_ = l_Lean_Parser_ParserState_restore(v_s_1096_, v_iniSz_1095_, v_pos_1094_);
lean_dec(v_iniSz_1095_);
return v___x_1100_;
}
else
{
lean_object* v_s_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v_s_1101_ = l_Lean_Parser_ParserState_restore(v_s_1096_, v_iniSz_1095_, v_pos_1094_);
lean_dec(v_iniSz_1095_);
v___x_1102_ = ((lean_object*)(l_Lean_Parser_notFollowedByFn___closed__0));
v___x_1103_ = lean_string_append(v___x_1102_, v_msg_1091_);
v___x_1104_ = lean_box(0);
v___x_1105_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1101_, v___x_1103_, v___x_1104_, v___x_1099_);
return v___x_1105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedByFn___boxed(lean_object* v_p_1106_, lean_object* v_msg_1107_, lean_object* v_c_1108_, lean_object* v_s_1109_){
_start:
{
lean_object* v_res_1110_; 
v_res_1110_ = l_Lean_Parser_notFollowedByFn(v_p_1106_, v_msg_1107_, v_c_1108_, v_s_1109_);
lean_dec_ref(v_msg_1107_);
return v_res_1110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedBy(lean_object* v_p_1111_, lean_object* v_msg_1112_){
_start:
{
lean_object* v_fn_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1122_; 
v_fn_1113_ = lean_ctor_get(v_p_1111_, 1);
v_isSharedCheck_1122_ = !lean_is_exclusive(v_p_1111_);
if (v_isSharedCheck_1122_ == 0)
{
lean_object* v_unused_1123_; 
v_unused_1123_ = lean_ctor_get(v_p_1111_, 0);
lean_dec(v_unused_1123_);
v___x_1115_ = v_p_1111_;
v_isShared_1116_ = v_isSharedCheck_1122_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_fn_1113_);
lean_dec(v_p_1111_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1122_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1120_; 
v___x_1117_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_1118_ = lean_alloc_closure((void*)(l_Lean_Parser_notFollowedByFn___boxed), 4, 2);
lean_closure_set(v___x_1118_, 0, v_fn_1113_);
lean_closure_set(v___x_1118_, 1, v_msg_1112_);
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 1, v___x_1118_);
lean_ctor_set(v___x_1115_, 0, v___x_1117_);
v___x_1120_ = v___x_1115_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v___x_1117_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v___x_1118_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
return v___x_1120_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1(){
_start:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1131_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1));
v___x_1132_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__2));
v___x_1133_ = l_Lean_addBuiltinDocString(v___x_1131_, v___x_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___boxed(lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1();
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyAux(lean_object* v_p_1137_, lean_object* v_c_1138_, lean_object* v_s_1139_){
_start:
{
lean_object* v_pos_1140_; lean_object* v_iniSz_1141_; lean_object* v_s_1142_; lean_object* v_pos_1143_; lean_object* v_errorMsg_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v_pos_1140_ = lean_ctor_get(v_s_1139_, 2);
lean_inc(v_pos_1140_);
v_iniSz_1141_ = l_Lean_Parser_ParserState_stackSize(v_s_1139_);
lean_inc_ref(v_p_1137_);
lean_inc_ref(v_c_1138_);
v_s_1142_ = lean_apply_2(v_p_1137_, v_c_1138_, v_s_1139_);
v_pos_1143_ = lean_ctor_get(v_s_1142_, 2);
lean_inc(v_pos_1143_);
v_errorMsg_1144_ = lean_ctor_get(v_s_1142_, 4);
lean_inc(v_errorMsg_1144_);
v___x_1145_ = lean_box(0);
v___x_1146_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1144_, v___x_1145_);
lean_dec(v_errorMsg_1144_);
if (v___x_1146_ == 0)
{
uint8_t v_decide_1147_; 
lean_dec_ref(v_c_1138_);
lean_dec_ref(v_p_1137_);
v_decide_1147_ = lean_nat_dec_eq(v_pos_1140_, v_pos_1143_);
lean_dec(v_pos_1143_);
if (v_decide_1147_ == 0)
{
lean_dec(v_iniSz_1141_);
lean_dec(v_pos_1140_);
return v_s_1142_;
}
else
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Lean_Parser_ParserState_restore(v_s_1142_, v_iniSz_1141_, v_pos_1140_);
lean_dec(v_iniSz_1141_);
return v___x_1148_;
}
}
else
{
uint8_t v_decide_1149_; 
v_decide_1149_ = lean_nat_dec_eq(v_pos_1140_, v_pos_1143_);
lean_dec(v_pos_1143_);
lean_dec(v_pos_1140_);
if (v_decide_1149_ == 0)
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v___x_1150_ = lean_unsigned_to_nat(1u);
v___x_1151_ = lean_nat_add(v_iniSz_1141_, v___x_1150_);
v___x_1152_ = l_Lean_Parser_ParserState_stackSize(v_s_1142_);
v___x_1153_ = lean_nat_dec_lt(v___x_1151_, v___x_1152_);
lean_dec(v___x_1152_);
lean_dec(v___x_1151_);
if (v___x_1153_ == 0)
{
lean_dec(v_iniSz_1141_);
v_s_1139_ = v_s_1142_;
goto _start;
}
else
{
lean_object* v___x_1155_; lean_object* v_s_1156_; 
v___x_1155_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1156_ = l_Lean_Parser_ParserState_mkNode(v_s_1142_, v___x_1155_, v_iniSz_1141_);
lean_dec(v_iniSz_1141_);
v_s_1139_ = v_s_1156_;
goto _start;
}
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
lean_dec(v_iniSz_1141_);
lean_dec_ref(v_c_1138_);
lean_dec_ref(v_p_1137_);
v___x_1158_ = ((lean_object*)(l_Lean_Parser_manyAux___closed__0));
v___x_1159_ = lean_box(0);
v___x_1160_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1142_, v___x_1158_, v___x_1159_, v___x_1146_);
return v___x_1160_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyFn(lean_object* v_p_1161_, lean_object* v_c_1162_, lean_object* v_s_1163_){
_start:
{
lean_object* v_iniSz_1164_; lean_object* v_s_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v_iniSz_1164_ = l_Lean_Parser_ParserState_stackSize(v_s_1163_);
v_s_1165_ = l_Lean_Parser_manyAux(v_p_1161_, v_c_1162_, v_s_1163_);
v___x_1166_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1167_ = l_Lean_Parser_ParserState_mkNode(v_s_1165_, v___x_1166_, v_iniSz_1164_);
lean_dec(v_iniSz_1164_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyNoAntiquot(lean_object* v_p_1168_){
_start:
{
lean_object* v_info_1169_; lean_object* v_fn_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1179_; 
v_info_1169_ = lean_ctor_get(v_p_1168_, 0);
v_fn_1170_ = lean_ctor_get(v_p_1168_, 1);
v_isSharedCheck_1179_ = !lean_is_exclusive(v_p_1168_);
if (v_isSharedCheck_1179_ == 0)
{
v___x_1172_ = v_p_1168_;
v_isShared_1173_ = v_isSharedCheck_1179_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_fn_1170_);
lean_inc(v_info_1169_);
lean_dec(v_p_1168_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1179_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1177_; 
v___x_1174_ = l_Lean_Parser_noFirstTokenInfo(v_info_1169_);
v___x_1175_ = lean_alloc_closure((void*)(l_Lean_Parser_manyFn), 3, 1);
lean_closure_set(v___x_1175_, 0, v_fn_1170_);
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 1, v___x_1175_);
lean_ctor_set(v___x_1172_, 0, v___x_1174_);
v___x_1177_ = v___x_1172_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v___x_1174_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v___x_1175_);
v___x_1177_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
return v___x_1177_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Fn(lean_object* v_p_1180_, lean_object* v_c_1181_, lean_object* v_s_1182_){
_start:
{
lean_object* v_iniSz_1183_; lean_object* v___x_1184_; lean_object* v_s_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v_iniSz_1183_ = l_Lean_Parser_ParserState_stackSize(v_s_1182_);
lean_inc_ref(v_p_1180_);
v___x_1184_ = lean_alloc_closure((void*)(l_Lean_Parser_manyAux), 3, 1);
lean_closure_set(v___x_1184_, 0, v_p_1180_);
v_s_1185_ = l_Lean_Parser_andthenFn(v_p_1180_, v___x_1184_, v_c_1181_, v_s_1182_);
v___x_1186_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1187_ = l_Lean_Parser_ParserState_mkNode(v_s_1185_, v___x_1186_, v_iniSz_1183_);
lean_dec(v_iniSz_1183_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1NoAntiquot(lean_object* v_p_1188_){
_start:
{
lean_object* v_info_1189_; lean_object* v_fn_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1198_; 
v_info_1189_ = lean_ctor_get(v_p_1188_, 0);
v_fn_1190_ = lean_ctor_get(v_p_1188_, 1);
v_isSharedCheck_1198_ = !lean_is_exclusive(v_p_1188_);
if (v_isSharedCheck_1198_ == 0)
{
v___x_1192_ = v_p_1188_;
v_isShared_1193_ = v_isSharedCheck_1198_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_fn_1190_);
lean_inc(v_info_1189_);
lean_dec(v_p_1188_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1198_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1194_; lean_object* v___x_1196_; 
v___x_1194_ = lean_alloc_closure((void*)(l_Lean_Parser_many1Fn), 3, 1);
lean_closure_set(v___x_1194_, 0, v_fn_1190_);
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 1, v___x_1194_);
v___x_1196_ = v___x_1192_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v_info_1189_);
lean_ctor_set(v_reuseFailAlloc_1197_, 1, v___x_1194_);
v___x_1196_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
return v___x_1196_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(lean_object* v_p_1199_, lean_object* v_sep_1200_, uint8_t v_allowTrailingSep_1201_, lean_object* v_iniSz_1202_, uint8_t v_pOpt_1203_, lean_object* v_c_1204_, lean_object* v_s_1205_){
_start:
{
lean_object* v_s_1207_; lean_object* v_pos_1208_; lean_object* v_pos_1225_; lean_object* v_sz_1226_; lean_object* v_s_1227_; lean_object* v_pos_1228_; lean_object* v_errorMsg_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; 
v_pos_1225_ = lean_ctor_get(v_s_1205_, 2);
lean_inc(v_pos_1225_);
v_sz_1226_ = l_Lean_Parser_ParserState_stackSize(v_s_1205_);
lean_inc_ref(v_p_1199_);
lean_inc_ref(v_c_1204_);
v_s_1227_ = lean_apply_2(v_p_1199_, v_c_1204_, v_s_1205_);
v_pos_1228_ = lean_ctor_get(v_s_1227_, 2);
lean_inc(v_pos_1228_);
v_errorMsg_1229_ = lean_ctor_get(v_s_1227_, 4);
lean_inc(v_errorMsg_1229_);
v___x_1230_ = lean_box(0);
v___x_1231_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1229_, v___x_1230_);
lean_dec(v_errorMsg_1229_);
if (v___x_1231_ == 0)
{
uint8_t v___x_1232_; 
lean_dec_ref(v_c_1204_);
lean_dec_ref(v_sep_1200_);
lean_dec_ref(v_p_1199_);
v___x_1232_ = lean_nat_dec_lt(v_pos_1225_, v_pos_1228_);
lean_dec(v_pos_1228_);
if (v___x_1232_ == 0)
{
if (v_pOpt_1203_ == 0)
{
lean_object* v___x_1233_; lean_object* v_s_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
lean_dec(v_sz_1226_);
lean_dec(v_pos_1225_);
v___x_1233_ = lean_box(0);
v_s_1234_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1227_, v___x_1233_);
v___x_1235_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1236_ = l_Lean_Parser_ParserState_mkNode(v_s_1234_, v___x_1235_, v_iniSz_1202_);
return v___x_1236_;
}
else
{
lean_object* v_s_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; 
v_s_1237_ = l_Lean_Parser_ParserState_restore(v_s_1227_, v_sz_1226_, v_pos_1225_);
lean_dec(v_sz_1226_);
v___x_1238_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1239_ = l_Lean_Parser_ParserState_mkNode(v_s_1237_, v___x_1238_, v_iniSz_1202_);
return v___x_1239_;
}
}
else
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
lean_dec(v_sz_1226_);
lean_dec(v_pos_1225_);
v___x_1240_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1241_ = l_Lean_Parser_ParserState_mkNode(v_s_1227_, v___x_1240_, v_iniSz_1202_);
return v___x_1241_;
}
}
else
{
lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; uint8_t v___x_1245_; 
lean_dec(v_pos_1225_);
v___x_1242_ = lean_unsigned_to_nat(1u);
v___x_1243_ = lean_nat_add(v_sz_1226_, v___x_1242_);
v___x_1244_ = l_Lean_Parser_ParserState_stackSize(v_s_1227_);
v___x_1245_ = lean_nat_dec_lt(v___x_1243_, v___x_1244_);
lean_dec(v___x_1244_);
lean_dec(v___x_1243_);
if (v___x_1245_ == 0)
{
lean_dec(v_sz_1226_);
v_s_1207_ = v_s_1227_;
v_pos_1208_ = v_pos_1228_;
goto v___jp_1206_;
}
else
{
lean_object* v___x_1246_; lean_object* v_s_1247_; lean_object* v_pos_1248_; 
lean_dec(v_pos_1228_);
v___x_1246_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1247_ = l_Lean_Parser_ParserState_mkNode(v_s_1227_, v___x_1246_, v_sz_1226_);
lean_dec(v_sz_1226_);
v_pos_1248_ = lean_ctor_get(v_s_1247_, 2);
lean_inc(v_pos_1248_);
v_s_1207_ = v_s_1247_;
v_pos_1208_ = v_pos_1248_;
goto v___jp_1206_;
}
}
v___jp_1206_:
{
lean_object* v_sz_1209_; lean_object* v_s_1210_; lean_object* v_errorMsg_1211_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
v_sz_1209_ = l_Lean_Parser_ParserState_stackSize(v_s_1207_);
lean_inc_ref(v_sep_1200_);
lean_inc_ref(v_c_1204_);
v_s_1210_ = lean_apply_2(v_sep_1200_, v_c_1204_, v_s_1207_);
v_errorMsg_1211_ = lean_ctor_get(v_s_1210_, 4);
lean_inc(v_errorMsg_1211_);
v___x_1212_ = lean_box(0);
v___x_1213_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1211_, v___x_1212_);
lean_dec(v_errorMsg_1211_);
if (v___x_1213_ == 0)
{
lean_object* v_s_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; 
lean_dec_ref(v_c_1204_);
lean_dec_ref(v_sep_1200_);
lean_dec_ref(v_p_1199_);
v_s_1214_ = l_Lean_Parser_ParserState_restore(v_s_1210_, v_sz_1209_, v_pos_1208_);
lean_dec(v_sz_1209_);
v___x_1215_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1216_ = l_Lean_Parser_ParserState_mkNode(v_s_1214_, v___x_1215_, v_iniSz_1202_);
return v___x_1216_;
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
lean_dec(v_pos_1208_);
v___x_1217_ = lean_unsigned_to_nat(1u);
v___x_1218_ = lean_nat_add(v_sz_1209_, v___x_1217_);
v___x_1219_ = l_Lean_Parser_ParserState_stackSize(v_s_1210_);
v___x_1220_ = lean_nat_dec_lt(v___x_1218_, v___x_1219_);
lean_dec(v___x_1219_);
lean_dec(v___x_1218_);
if (v___x_1220_ == 0)
{
lean_dec(v_sz_1209_);
{
uint8_t _tmp_4 = v_allowTrailingSep_1201_;
lean_object* _tmp_6 = v_s_1210_;
v_pOpt_1203_ = _tmp_4;
v_s_1205_ = _tmp_6;
}
goto _start;
}
else
{
lean_object* v___x_1222_; lean_object* v_s_1223_; 
v___x_1222_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1223_ = l_Lean_Parser_ParserState_mkNode(v_s_1210_, v___x_1222_, v_sz_1209_);
lean_dec(v_sz_1209_);
{
uint8_t _tmp_4 = v_allowTrailingSep_1201_;
lean_object* _tmp_6 = v_s_1223_;
v_pOpt_1203_ = _tmp_4;
v_s_1205_ = _tmp_6;
}
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse___boxed(lean_object* v_p_1249_, lean_object* v_sep_1250_, lean_object* v_allowTrailingSep_1251_, lean_object* v_iniSz_1252_, lean_object* v_pOpt_1253_, lean_object* v_c_1254_, lean_object* v_s_1255_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1256_; uint8_t v_pOpt_boxed_1257_; lean_object* v_res_1258_; 
v_allowTrailingSep_boxed_1256_ = lean_unbox(v_allowTrailingSep_1251_);
v_pOpt_boxed_1257_ = lean_unbox(v_pOpt_1253_);
v_res_1258_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1249_, v_sep_1250_, v_allowTrailingSep_boxed_1256_, v_iniSz_1252_, v_pOpt_boxed_1257_, v_c_1254_, v_s_1255_);
lean_dec(v_iniSz_1252_);
return v_res_1258_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux(lean_object* v_p_1259_, lean_object* v_sep_1260_, uint8_t v_allowTrailingSep_1261_, lean_object* v_iniSz_1262_, uint8_t v_pOpt_1263_, lean_object* v_c_1264_, lean_object* v_s_1265_){
_start:
{
lean_object* v___x_1266_; 
v___x_1266_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1259_, v_sep_1260_, v_allowTrailingSep_1261_, v_iniSz_1262_, v_pOpt_1263_, v_c_1264_, v_s_1265_);
return v___x_1266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux___boxed(lean_object* v_p_1267_, lean_object* v_sep_1268_, lean_object* v_allowTrailingSep_1269_, lean_object* v_iniSz_1270_, lean_object* v_pOpt_1271_, lean_object* v_c_1272_, lean_object* v_s_1273_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1274_; uint8_t v_pOpt_boxed_1275_; lean_object* v_res_1276_; 
v_allowTrailingSep_boxed_1274_ = lean_unbox(v_allowTrailingSep_1269_);
v_pOpt_boxed_1275_ = lean_unbox(v_pOpt_1271_);
v_res_1276_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux(v_p_1267_, v_sep_1268_, v_allowTrailingSep_boxed_1274_, v_iniSz_1270_, v_pOpt_boxed_1275_, v_c_1272_, v_s_1273_);
lean_dec(v_iniSz_1270_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByFn(uint8_t v_allowTrailingSep_1277_, lean_object* v_p_1278_, lean_object* v_sep_1279_, lean_object* v_c_1280_, lean_object* v_s_1281_){
_start:
{
lean_object* v_iniSz_1282_; uint8_t v___x_1283_; lean_object* v___x_1284_; 
v_iniSz_1282_ = l_Lean_Parser_ParserState_stackSize(v_s_1281_);
v___x_1283_ = 1;
v___x_1284_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1278_, v_sep_1279_, v_allowTrailingSep_1277_, v_iniSz_1282_, v___x_1283_, v_c_1280_, v_s_1281_);
lean_dec(v_iniSz_1282_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByFn___boxed(lean_object* v_allowTrailingSep_1285_, lean_object* v_p_1286_, lean_object* v_sep_1287_, lean_object* v_c_1288_, lean_object* v_s_1289_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1290_; lean_object* v_res_1291_; 
v_allowTrailingSep_boxed_1290_ = lean_unbox(v_allowTrailingSep_1285_);
v_res_1291_ = l_Lean_Parser_sepByFn(v_allowTrailingSep_boxed_1290_, v_p_1286_, v_sep_1287_, v_c_1288_, v_s_1289_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Fn(uint8_t v_allowTrailingSep_1292_, lean_object* v_p_1293_, lean_object* v_sep_1294_, lean_object* v_c_1295_, lean_object* v_s_1296_){
_start:
{
lean_object* v_iniSz_1297_; uint8_t v___x_1298_; lean_object* v___x_1299_; 
v_iniSz_1297_ = l_Lean_Parser_ParserState_stackSize(v_s_1296_);
v___x_1298_ = 0;
v___x_1299_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1293_, v_sep_1294_, v_allowTrailingSep_1292_, v_iniSz_1297_, v___x_1298_, v_c_1295_, v_s_1296_);
lean_dec(v_iniSz_1297_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Fn___boxed(lean_object* v_allowTrailingSep_1300_, lean_object* v_p_1301_, lean_object* v_sep_1302_, lean_object* v_c_1303_, lean_object* v_s_1304_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1305_; lean_object* v_res_1306_; 
v_allowTrailingSep_boxed_1305_ = lean_unbox(v_allowTrailingSep_1300_);
v_res_1306_ = l_Lean_Parser_sepBy1Fn(v_allowTrailingSep_boxed_1305_, v_p_1301_, v_sep_1302_, v_c_1303_, v_s_1304_);
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByInfo(lean_object* v_p_1307_, lean_object* v_sep_1308_){
_start:
{
lean_object* v_collectTokens_1309_; lean_object* v_collectKinds_1310_; lean_object* v_collectTokens_1311_; lean_object* v_collectKinds_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1322_; 
v_collectTokens_1309_ = lean_ctor_get(v_p_1307_, 0);
lean_inc_ref(v_collectTokens_1309_);
v_collectKinds_1310_ = lean_ctor_get(v_p_1307_, 1);
lean_inc_ref(v_collectKinds_1310_);
lean_dec_ref(v_p_1307_);
v_collectTokens_1311_ = lean_ctor_get(v_sep_1308_, 0);
v_collectKinds_1312_ = lean_ctor_get(v_sep_1308_, 1);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_sep_1308_);
if (v_isSharedCheck_1322_ == 0)
{
lean_object* v_unused_1323_; 
v_unused_1323_ = lean_ctor_get(v_sep_1308_, 2);
lean_dec(v_unused_1323_);
v___x_1314_ = v_sep_1308_;
v_isShared_1315_ = v_isSharedCheck_1322_;
goto v_resetjp_1313_;
}
else
{
lean_inc(v_collectKinds_1312_);
lean_inc(v_collectTokens_1311_);
lean_dec(v_sep_1308_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1322_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
lean_object* v___f_1316_; lean_object* v___f_1317_; lean_object* v___x_1318_; lean_object* v___x_1320_; 
v___f_1316_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_1316_, 0, v_collectKinds_1312_);
lean_closure_set(v___f_1316_, 1, v_collectKinds_1310_);
v___f_1317_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_1317_, 0, v_collectTokens_1311_);
lean_closure_set(v___f_1317_, 1, v_collectTokens_1309_);
v___x_1318_ = lean_box(1);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 2, v___x_1318_);
lean_ctor_set(v___x_1314_, 1, v___f_1316_);
lean_ctor_set(v___x_1314_, 0, v___f_1317_);
v___x_1320_ = v___x_1314_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v___f_1317_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v___f_1316_);
lean_ctor_set(v_reuseFailAlloc_1321_, 2, v___x_1318_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Info(lean_object* v_p_1324_, lean_object* v_sep_1325_){
_start:
{
lean_object* v_collectTokens_1326_; lean_object* v_collectKinds_1327_; lean_object* v_firstTokens_1328_; lean_object* v_collectTokens_1329_; lean_object* v_collectKinds_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1339_; 
v_collectTokens_1326_ = lean_ctor_get(v_p_1324_, 0);
lean_inc_ref(v_collectTokens_1326_);
v_collectKinds_1327_ = lean_ctor_get(v_p_1324_, 1);
lean_inc_ref(v_collectKinds_1327_);
v_firstTokens_1328_ = lean_ctor_get(v_p_1324_, 2);
lean_inc(v_firstTokens_1328_);
lean_dec_ref(v_p_1324_);
v_collectTokens_1329_ = lean_ctor_get(v_sep_1325_, 0);
v_collectKinds_1330_ = lean_ctor_get(v_sep_1325_, 1);
v_isSharedCheck_1339_ = !lean_is_exclusive(v_sep_1325_);
if (v_isSharedCheck_1339_ == 0)
{
lean_object* v_unused_1340_; 
v_unused_1340_ = lean_ctor_get(v_sep_1325_, 2);
lean_dec(v_unused_1340_);
v___x_1332_ = v_sep_1325_;
v_isShared_1333_ = v_isSharedCheck_1339_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_collectKinds_1330_);
lean_inc(v_collectTokens_1329_);
lean_dec(v_sep_1325_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1339_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___f_1334_; lean_object* v___f_1335_; lean_object* v___x_1337_; 
v___f_1334_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_1334_, 0, v_collectKinds_1330_);
lean_closure_set(v___f_1334_, 1, v_collectKinds_1327_);
v___f_1335_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_1335_, 0, v_collectTokens_1329_);
lean_closure_set(v___f_1335_, 1, v_collectTokens_1326_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 2, v_firstTokens_1328_);
lean_ctor_set(v___x_1332_, 1, v___f_1334_);
lean_ctor_set(v___x_1332_, 0, v___f_1335_);
v___x_1337_ = v___x_1332_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v___f_1335_);
lean_ctor_set(v_reuseFailAlloc_1338_, 1, v___f_1334_);
lean_ctor_set(v_reuseFailAlloc_1338_, 2, v_firstTokens_1328_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_sepByNoAntiquot(lean_object* v_p_1341_, lean_object* v_sep_1342_, uint8_t v_allowTrailingSep_1343_){
_start:
{
lean_object* v_info_1344_; lean_object* v_fn_1345_; lean_object* v_info_1346_; lean_object* v_fn_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1357_; 
v_info_1344_ = lean_ctor_get(v_p_1341_, 0);
lean_inc_ref(v_info_1344_);
v_fn_1345_ = lean_ctor_get(v_p_1341_, 1);
lean_inc_ref(v_fn_1345_);
lean_dec_ref(v_p_1341_);
v_info_1346_ = lean_ctor_get(v_sep_1342_, 0);
v_fn_1347_ = lean_ctor_get(v_sep_1342_, 1);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_sep_1342_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1349_ = v_sep_1342_;
v_isShared_1350_ = v_isSharedCheck_1357_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_fn_1347_);
lean_inc(v_info_1346_);
lean_dec(v_sep_1342_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1357_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1355_; 
v___x_1351_ = l_Lean_Parser_sepByInfo(v_info_1344_, v_info_1346_);
v___x_1352_ = lean_box(v_allowTrailingSep_1343_);
v___x_1353_ = lean_alloc_closure((void*)(l_Lean_Parser_sepByFn___boxed), 5, 3);
lean_closure_set(v___x_1353_, 0, v___x_1352_);
lean_closure_set(v___x_1353_, 1, v_fn_1345_);
lean_closure_set(v___x_1353_, 2, v_fn_1347_);
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 1, v___x_1353_);
lean_ctor_set(v___x_1349_, 0, v___x_1351_);
v___x_1355_ = v___x_1349_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1351_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v___x_1353_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByNoAntiquot___boxed(lean_object* v_p_1358_, lean_object* v_sep_1359_, lean_object* v_allowTrailingSep_1360_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1361_; lean_object* v_res_1362_; 
v_allowTrailingSep_boxed_1361_ = lean_unbox(v_allowTrailingSep_1360_);
v_res_1362_ = l_Lean_Parser_sepByNoAntiquot(v_p_1358_, v_sep_1359_, v_allowTrailingSep_boxed_1361_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1NoAntiquot(lean_object* v_p_1363_, lean_object* v_sep_1364_, uint8_t v_allowTrailingSep_1365_){
_start:
{
lean_object* v_info_1366_; lean_object* v_fn_1367_; lean_object* v_info_1368_; lean_object* v_fn_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1379_; 
v_info_1366_ = lean_ctor_get(v_p_1363_, 0);
lean_inc_ref(v_info_1366_);
v_fn_1367_ = lean_ctor_get(v_p_1363_, 1);
lean_inc_ref(v_fn_1367_);
lean_dec_ref(v_p_1363_);
v_info_1368_ = lean_ctor_get(v_sep_1364_, 0);
v_fn_1369_ = lean_ctor_get(v_sep_1364_, 1);
v_isSharedCheck_1379_ = !lean_is_exclusive(v_sep_1364_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1371_ = v_sep_1364_;
v_isShared_1372_ = v_isSharedCheck_1379_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_fn_1369_);
lean_inc(v_info_1368_);
lean_dec(v_sep_1364_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1379_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1377_; 
v___x_1373_ = l_Lean_Parser_sepBy1Info(v_info_1366_, v_info_1368_);
v___x_1374_ = lean_box(v_allowTrailingSep_1365_);
v___x_1375_ = lean_alloc_closure((void*)(l_Lean_Parser_sepBy1Fn___boxed), 5, 3);
lean_closure_set(v___x_1375_, 0, v___x_1374_);
lean_closure_set(v___x_1375_, 1, v_fn_1367_);
lean_closure_set(v___x_1375_, 2, v_fn_1369_);
if (v_isShared_1372_ == 0)
{
lean_ctor_set(v___x_1371_, 1, v___x_1375_);
lean_ctor_set(v___x_1371_, 0, v___x_1373_);
v___x_1377_ = v___x_1371_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1373_);
lean_ctor_set(v_reuseFailAlloc_1378_, 1, v___x_1375_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
return v___x_1377_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1NoAntiquot___boxed(lean_object* v_p_1380_, lean_object* v_sep_1381_, lean_object* v_allowTrailingSep_1382_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1383_; lean_object* v_res_1384_; 
v_allowTrailingSep_boxed_1383_ = lean_unbox(v_allowTrailingSep_1382_);
v_res_1384_ = l_Lean_Parser_sepBy1NoAntiquot(v_p_1380_, v_sep_1381_, v_allowTrailingSep_boxed_1383_);
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOfFn(lean_object* v_p_1385_, lean_object* v_f_1386_, lean_object* v_c_1387_, lean_object* v_s_1388_){
_start:
{
lean_object* v_s_1389_; lean_object* v_stxStack_1390_; lean_object* v_errorMsg_1391_; lean_object* v___x_1392_; uint8_t v___x_1393_; 
v_s_1389_ = lean_apply_2(v_p_1385_, v_c_1387_, v_s_1388_);
v_stxStack_1390_ = lean_ctor_get(v_s_1389_, 0);
lean_inc_ref(v_stxStack_1390_);
v_errorMsg_1391_ = lean_ctor_get(v_s_1389_, 4);
lean_inc(v_errorMsg_1391_);
v___x_1392_ = lean_box(0);
v___x_1393_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1391_, v___x_1392_);
lean_dec(v_errorMsg_1391_);
if (v___x_1393_ == 0)
{
lean_dec_ref(v_stxStack_1390_);
lean_dec_ref(v_f_1386_);
return v_s_1389_;
}
else
{
lean_object* v_stx_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; 
v_stx_1394_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1390_);
lean_dec_ref(v_stxStack_1390_);
v___x_1395_ = l_Lean_Parser_ParserState_popSyntax(v_s_1389_);
v___x_1396_ = lean_apply_1(v_f_1386_, v_stx_1394_);
v___x_1397_ = l_Lean_Parser_ParserState_pushSyntax(v___x_1395_, v___x_1396_);
return v___x_1397_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOfInfo(lean_object* v_p_1398_){
_start:
{
lean_object* v_collectTokens_1399_; lean_object* v_collectKinds_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1408_; 
v_collectTokens_1399_ = lean_ctor_get(v_p_1398_, 0);
v_collectKinds_1400_ = lean_ctor_get(v_p_1398_, 1);
v_isSharedCheck_1408_ = !lean_is_exclusive(v_p_1398_);
if (v_isSharedCheck_1408_ == 0)
{
lean_object* v_unused_1409_; 
v_unused_1409_ = lean_ctor_get(v_p_1398_, 2);
lean_dec(v_unused_1409_);
v___x_1402_ = v_p_1398_;
v_isShared_1403_ = v_isSharedCheck_1408_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_collectKinds_1400_);
lean_inc(v_collectTokens_1399_);
lean_dec(v_p_1398_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1408_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v___x_1404_; lean_object* v___x_1406_; 
v___x_1404_ = lean_box(1);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 2, v___x_1404_);
v___x_1406_ = v___x_1402_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v_collectTokens_1399_);
lean_ctor_set(v_reuseFailAlloc_1407_, 1, v_collectKinds_1400_);
lean_ctor_set(v_reuseFailAlloc_1407_, 2, v___x_1404_);
v___x_1406_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
return v___x_1406_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOf(lean_object* v_p_1410_, lean_object* v_f_1411_){
_start:
{
lean_object* v_info_1412_; lean_object* v_fn_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1422_; 
v_info_1412_ = lean_ctor_get(v_p_1410_, 0);
v_fn_1413_ = lean_ctor_get(v_p_1410_, 1);
v_isSharedCheck_1422_ = !lean_is_exclusive(v_p_1410_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1415_ = v_p_1410_;
v_isShared_1416_ = v_isSharedCheck_1422_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_fn_1413_);
lean_inc(v_info_1412_);
lean_dec(v_p_1410_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1422_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1420_; 
v___x_1417_ = l_Lean_Parser_withResultOfInfo(v_info_1412_);
v___x_1418_ = lean_alloc_closure((void*)(l_Lean_Parser_withResultOfFn), 4, 2);
lean_closure_set(v___x_1418_, 0, v_fn_1413_);
lean_closure_set(v___x_1418_, 1, v_f_1411_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 1, v___x_1418_);
lean_ctor_set(v___x_1415_, 0, v___x_1417_);
v___x_1420_ = v___x_1415_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v___x_1417_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v___x_1418_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox___lam__0(lean_object* v_stx_1423_){
_start:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; uint8_t v___x_1426_; 
v___x_1424_ = l_Lean_Syntax_getNumArgs(v_stx_1423_);
v___x_1425_ = lean_unsigned_to_nat(1u);
v___x_1426_ = lean_nat_dec_eq(v___x_1424_, v___x_1425_);
lean_dec(v___x_1424_);
if (v___x_1426_ == 0)
{
lean_inc(v_stx_1423_);
return v_stx_1423_;
}
else
{
lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1427_ = lean_unsigned_to_nat(0u);
v___x_1428_ = l_Lean_Syntax_getArg(v_stx_1423_, v___x_1427_);
return v___x_1428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox___lam__0___boxed(lean_object* v_stx_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Lean_Parser_many1Unbox___lam__0(v_stx_1429_);
lean_dec(v_stx_1429_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox(lean_object* v_p_1432_){
_start:
{
lean_object* v___f_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
v___f_1433_ = ((lean_object*)(l_Lean_Parser_many1Unbox___closed__0));
v___x_1434_ = l_Lean_Parser_many1NoAntiquot(v_p_1432_);
v___x_1435_ = l_Lean_Parser_withResultOf(v___x_1434_, v___f_1433_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfyFn(lean_object* v_p_1436_, lean_object* v_errorMsg_1437_, lean_object* v_c_1438_, lean_object* v_s_1439_){
_start:
{
lean_object* v_pos_1440_; lean_object* v_toInputContext_1441_; uint8_t v___x_1442_; 
v_pos_1440_ = lean_ctor_get(v_s_1439_, 2);
v_toInputContext_1441_ = lean_ctor_get(v_c_1438_, 0);
v___x_1442_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1441_, v_pos_1440_);
if (v___x_1442_ == 0)
{
lean_object* v_inputString_1443_; uint32_t v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; uint8_t v___x_1447_; 
v_inputString_1443_ = lean_ctor_get(v_toInputContext_1441_, 0);
v___x_1444_ = lean_string_utf8_get_fast(v_inputString_1443_, v_pos_1440_);
v___x_1445_ = lean_box_uint32(v___x_1444_);
v___x_1446_ = lean_apply_1(v_p_1436_, v___x_1445_);
v___x_1447_ = lean_unbox(v___x_1446_);
if (v___x_1447_ == 0)
{
uint8_t v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; 
v___x_1448_ = 1;
v___x_1449_ = lean_box(0);
v___x_1450_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1439_, v_errorMsg_1437_, v___x_1449_, v___x_1448_);
return v___x_1450_;
}
else
{
lean_object* v___x_1451_; 
lean_inc(v_pos_1440_);
lean_dec_ref(v_errorMsg_1437_);
v___x_1451_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1439_, v_c_1438_, v_pos_1440_);
lean_dec(v_pos_1440_);
return v___x_1451_;
}
}
else
{
lean_object* v___x_1452_; lean_object* v___x_1453_; 
lean_dec_ref(v_errorMsg_1437_);
lean_dec_ref(v_p_1436_);
v___x_1452_ = lean_box(0);
v___x_1453_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1439_, v___x_1452_);
return v___x_1453_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfyFn___boxed(lean_object* v_p_1454_, lean_object* v_errorMsg_1455_, lean_object* v_c_1456_, lean_object* v_s_1457_){
_start:
{
lean_object* v_res_1458_; 
v_res_1458_ = l_Lean_Parser_satisfyFn(v_p_1454_, v_errorMsg_1455_, v_c_1456_, v_s_1457_);
lean_dec_ref(v_c_1456_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeUntilFn(lean_object* v_p_1459_, lean_object* v_c_1460_, lean_object* v_s_1461_){
_start:
{
lean_object* v_pos_1462_; lean_object* v_toInputContext_1463_; uint8_t v___x_1464_; 
v_pos_1462_ = lean_ctor_get(v_s_1461_, 2);
v_toInputContext_1463_ = lean_ctor_get(v_c_1460_, 0);
v___x_1464_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1463_, v_pos_1462_);
if (v___x_1464_ == 0)
{
lean_object* v_inputString_1465_; uint32_t v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; uint8_t v___x_1469_; 
v_inputString_1465_ = lean_ctor_get(v_toInputContext_1463_, 0);
v___x_1466_ = lean_string_utf8_get_fast(v_inputString_1465_, v_pos_1462_);
v___x_1467_ = lean_box_uint32(v___x_1466_);
lean_inc_ref(v_p_1459_);
v___x_1468_ = lean_apply_1(v_p_1459_, v___x_1467_);
v___x_1469_ = lean_unbox(v___x_1468_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; 
lean_inc(v_pos_1462_);
v___x_1470_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1461_, v_c_1460_, v_pos_1462_);
lean_dec(v_pos_1462_);
v_s_1461_ = v___x_1470_;
goto _start;
}
else
{
lean_dec_ref(v_p_1459_);
return v_s_1461_;
}
}
else
{
lean_dec_ref(v_p_1459_);
return v_s_1461_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeUntilFn___boxed(lean_object* v_p_1472_, lean_object* v_c_1473_, lean_object* v_s_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_Lean_Parser_takeUntilFn(v_p_1472_, v_c_1473_, v_s_1474_);
lean_dec_ref(v_c_1473_);
return v_res_1475_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_takeWhileFn___lam__0(lean_object* v_p_1476_, uint32_t v_c_1477_){
_start:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; uint8_t v___x_1480_; 
v___x_1478_ = lean_box_uint32(v_c_1477_);
v___x_1479_ = lean_apply_1(v_p_1476_, v___x_1478_);
v___x_1480_ = lean_unbox(v___x_1479_);
if (v___x_1480_ == 0)
{
uint8_t v___x_1481_; 
v___x_1481_ = 1;
return v___x_1481_;
}
else
{
uint8_t v___x_1482_; 
v___x_1482_ = 0;
return v___x_1482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn___lam__0___boxed(lean_object* v_p_1483_, lean_object* v_c_1484_){
_start:
{
uint32_t v_c_boxed_1485_; uint8_t v_res_1486_; lean_object* v_r_1487_; 
v_c_boxed_1485_ = lean_unbox_uint32(v_c_1484_);
lean_dec(v_c_1484_);
v_res_1486_ = l_Lean_Parser_takeWhileFn___lam__0(v_p_1483_, v_c_boxed_1485_);
v_r_1487_ = lean_box(v_res_1486_);
return v_r_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn(lean_object* v_p_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_){
_start:
{
lean_object* v___f_1491_; lean_object* v___x_1492_; 
v___f_1491_ = lean_alloc_closure((void*)(l_Lean_Parser_takeWhileFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1491_, 0, v_p_1488_);
v___x_1492_ = l_Lean_Parser_takeUntilFn(v___f_1491_, v_a_1489_, v_a_1490_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn___boxed(lean_object* v_p_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l_Lean_Parser_takeWhileFn(v_p_1493_, v_a_1494_, v_a_1495_);
lean_dec_ref(v_a_1494_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhile1Fn(lean_object* v_p_1497_, lean_object* v_errorMsg_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; 
lean_inc_ref(v_p_1497_);
v___x_1501_ = lean_alloc_closure((void*)(l_Lean_Parser_satisfyFn___boxed), 4, 2);
lean_closure_set(v___x_1501_, 0, v_p_1497_);
lean_closure_set(v___x_1501_, 1, v_errorMsg_1498_);
v___x_1502_ = lean_alloc_closure((void*)(l_Lean_Parser_takeWhileFn___boxed), 3, 1);
lean_closure_set(v___x_1502_, 0, v_p_1497_);
v___x_1503_ = l_Lean_Parser_andthenFn(v___x_1501_, v___x_1502_, v_a_1499_, v_a_1500_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(uint8_t v_pushMissingOnError_1505_, lean_object* v_s_1506_){
_start:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1507_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___closed__0));
v___x_1508_ = lean_box(0);
v___x_1509_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1506_, v___x_1507_, v___x_1508_, v_pushMissingOnError_1505_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___boxed(lean_object* v_pushMissingOnError_1510_, lean_object* v_s_1511_){
_start:
{
uint8_t v_pushMissingOnError_boxed_1512_; lean_object* v_res_1513_; 
v_pushMissingOnError_boxed_1512_ = lean_unbox(v_pushMissingOnError_1510_);
v_res_1513_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_boxed_1512_, v_s_1511_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_finishCommentBlock(uint8_t v_pushMissingOnError_1514_, lean_object* v_nesting_1515_, lean_object* v_c_1516_, lean_object* v_s_1517_){
_start:
{
lean_object* v_pos_1518_; lean_object* v_toInputContext_1519_; uint8_t v___x_1520_; 
v_pos_1518_ = lean_ctor_get(v_s_1517_, 2);
v_toInputContext_1519_ = lean_ctor_get(v_c_1516_, 0);
v___x_1520_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1519_, v_pos_1518_);
if (v___x_1520_ == 0)
{
lean_object* v_inputString_1521_; uint32_t v_curr_1522_; lean_object* v_i_1523_; uint32_t v___x_1524_; uint8_t v___x_1525_; 
v_inputString_1521_ = lean_ctor_get(v_toInputContext_1519_, 0);
v_curr_1522_ = lean_string_utf8_get_fast(v_inputString_1521_, v_pos_1518_);
v_i_1523_ = lean_string_utf8_next_fast(v_inputString_1521_, v_pos_1518_);
v___x_1524_ = 45;
v___x_1525_ = lean_uint32_dec_eq(v_curr_1522_, v___x_1524_);
if (v___x_1525_ == 0)
{
uint32_t v___x_1526_; uint8_t v___x_1527_; 
v___x_1526_ = 47;
v___x_1527_ = lean_uint32_dec_eq(v_curr_1522_, v___x_1526_);
if (v___x_1527_ == 0)
{
lean_object* v___x_1528_; 
v___x_1528_ = l_Lean_Parser_ParserState_setPos(v_s_1517_, v_i_1523_);
v_s_1517_ = v___x_1528_;
goto _start;
}
else
{
uint8_t v___x_1530_; 
v___x_1530_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1519_, v_i_1523_);
if (v___x_1530_ == 0)
{
uint32_t v_curr_1531_; uint8_t v___x_1532_; 
v_curr_1531_ = lean_string_utf8_get_fast(v_inputString_1521_, v_i_1523_);
v___x_1532_ = lean_uint32_dec_eq(v_curr_1531_, v___x_1524_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; 
v___x_1533_ = l_Lean_Parser_ParserState_setPos(v_s_1517_, v_i_1523_);
v_s_1517_ = v___x_1533_;
goto _start;
}
else
{
lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1535_ = lean_unsigned_to_nat(1u);
v___x_1536_ = lean_nat_add(v_nesting_1515_, v___x_1535_);
lean_dec(v_nesting_1515_);
v___x_1537_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1517_, v_c_1516_, v_i_1523_);
v_nesting_1515_ = v___x_1536_;
v_s_1517_ = v___x_1537_;
goto _start;
}
}
else
{
lean_object* v___x_1539_; 
lean_dec(v_nesting_1515_);
v___x_1539_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1514_, v_s_1517_);
return v___x_1539_;
}
}
}
else
{
uint8_t v___x_1540_; 
v___x_1540_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1519_, v_i_1523_);
if (v___x_1540_ == 0)
{
uint32_t v_curr_1541_; uint32_t v___x_1542_; uint8_t v___x_1543_; 
v_curr_1541_ = lean_string_utf8_get_fast(v_inputString_1521_, v_i_1523_);
v___x_1542_ = 47;
v___x_1543_ = lean_uint32_dec_eq(v_curr_1541_, v___x_1542_);
if (v___x_1543_ == 0)
{
lean_object* v___x_1544_; 
v___x_1544_ = l_Lean_Parser_ParserState_setPos(v_s_1517_, v_i_1523_);
v_s_1517_ = v___x_1544_;
goto _start;
}
else
{
lean_object* v___x_1546_; uint8_t v___x_1547_; 
v___x_1546_ = lean_unsigned_to_nat(1u);
v___x_1547_ = lean_nat_dec_eq(v_nesting_1515_, v___x_1546_);
if (v___x_1547_ == 0)
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1548_ = lean_nat_sub(v_nesting_1515_, v___x_1546_);
lean_dec(v_nesting_1515_);
v___x_1549_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1517_, v_c_1516_, v_i_1523_);
v_nesting_1515_ = v___x_1548_;
v_s_1517_ = v___x_1549_;
goto _start;
}
else
{
lean_object* v___x_1551_; 
lean_dec(v_nesting_1515_);
v___x_1551_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1517_, v_c_1516_, v_i_1523_);
return v___x_1551_;
}
}
}
else
{
lean_object* v___x_1552_; 
lean_dec(v_nesting_1515_);
v___x_1552_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1514_, v_s_1517_);
return v___x_1552_;
}
}
}
else
{
lean_object* v___x_1553_; 
lean_dec(v_nesting_1515_);
v___x_1553_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1514_, v_s_1517_);
return v___x_1553_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_finishCommentBlock___boxed(lean_object* v_pushMissingOnError_1554_, lean_object* v_nesting_1555_, lean_object* v_c_1556_, lean_object* v_s_1557_){
_start:
{
uint8_t v_pushMissingOnError_boxed_1558_; lean_object* v_res_1559_; 
v_pushMissingOnError_boxed_1558_ = lean_unbox(v_pushMissingOnError_1554_);
v_res_1559_ = l_Lean_Parser_finishCommentBlock(v_pushMissingOnError_boxed_1558_, v_nesting_1555_, v_c_1556_, v_s_1557_);
lean_dec_ref(v_c_1556_);
return v_res_1559_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_whitespace___lam__0(uint32_t v_c_1560_){
_start:
{
uint32_t v___x_1561_; uint8_t v___x_1562_; 
v___x_1561_ = 10;
v___x_1562_ = lean_uint32_dec_eq(v_c_1560_, v___x_1561_);
return v___x_1562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_whitespace___lam__0___boxed(lean_object* v_c_1563_){
_start:
{
uint32_t v_c_boxed_1564_; uint8_t v_res_1565_; lean_object* v_r_1566_; 
v_c_boxed_1564_ = lean_unbox_uint32(v_c_1563_);
lean_dec(v_c_1563_);
v_res_1565_ = l_Lean_Parser_whitespace___lam__0(v_c_boxed_1564_);
v_r_1566_ = lean_box(v_res_1565_);
return v_r_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_whitespace(lean_object* v_c_1572_, lean_object* v_s_1573_){
_start:
{
lean_object* v_pos_1574_; lean_object* v_toInputContext_1578_; uint8_t v___x_1579_; 
v_pos_1574_ = lean_ctor_get(v_s_1573_, 2);
v_toInputContext_1578_ = lean_ctor_get(v_c_1572_, 0);
v___x_1579_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1578_, v_pos_1574_);
if (v___x_1579_ == 0)
{
lean_object* v_inputString_1580_; uint32_t v_curr_1581_; uint32_t v___x_1582_; uint8_t v___x_1583_; 
v_inputString_1580_ = lean_ctor_get(v_toInputContext_1578_, 0);
v_curr_1581_ = lean_string_utf8_get_fast(v_inputString_1580_, v_pos_1574_);
v___x_1582_ = 9;
v___x_1583_ = lean_uint32_dec_eq(v_curr_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
uint32_t v___x_1584_; uint8_t v___x_1585_; 
v___x_1584_ = 13;
v___x_1585_ = lean_uint32_dec_eq(v_curr_1581_, v___x_1584_);
if (v___x_1585_ == 0)
{
uint32_t v___x_1586_; uint8_t v___x_1587_; 
v___x_1586_ = 32;
v___x_1587_ = lean_uint32_dec_eq(v_curr_1581_, v___x_1586_);
if (v___x_1587_ == 0)
{
uint32_t v___x_1588_; uint8_t v___x_1589_; 
v___x_1588_ = 10;
v___x_1589_ = lean_uint32_dec_eq(v_curr_1581_, v___x_1588_);
if (v___x_1589_ == 0)
{
uint32_t v___x_1590_; uint8_t v___x_1591_; 
v___x_1590_ = 45;
v___x_1591_ = lean_uint32_dec_eq(v_curr_1581_, v___x_1590_);
if (v___x_1591_ == 0)
{
uint32_t v___x_1592_; uint8_t v___x_1593_; 
v___x_1592_ = 47;
v___x_1593_ = lean_uint32_dec_eq(v_curr_1581_, v___x_1592_);
if (v___x_1593_ == 0)
{
lean_dec_ref(v_c_1572_);
return v_s_1573_;
}
else
{
lean_object* v_i_1594_; uint32_t v_curr_1595_; uint8_t v___x_1596_; 
v_i_1594_ = lean_string_utf8_next_fast(v_inputString_1580_, v_pos_1574_);
v_curr_1595_ = lean_string_utf8_get(v_inputString_1580_, v_i_1594_);
v___x_1596_ = lean_uint32_dec_eq(v_curr_1595_, v___x_1590_);
if (v___x_1596_ == 0)
{
lean_dec_ref(v_c_1572_);
return v_s_1573_;
}
else
{
lean_object* v_i_1597_; uint32_t v_curr_1598_; uint8_t v___x_1599_; 
v_i_1597_ = lean_string_utf8_next(v_inputString_1580_, v_i_1594_);
v_curr_1598_ = lean_string_utf8_get(v_inputString_1580_, v_i_1597_);
v___x_1599_ = lean_uint32_dec_eq(v_curr_1598_, v___x_1590_);
if (v___x_1599_ == 0)
{
uint32_t v___x_1600_; uint8_t v___x_1601_; 
v___x_1600_ = 33;
v___x_1601_ = lean_uint32_dec_eq(v_curr_1598_, v___x_1600_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1602_ = lean_unsigned_to_nat(1u);
v___x_1603_ = lean_box(v___x_1601_);
v___x_1604_ = lean_alloc_closure((void*)(l_Lean_Parser_finishCommentBlock___boxed), 4, 2);
lean_closure_set(v___x_1604_, 0, v___x_1603_);
lean_closure_set(v___x_1604_, 1, v___x_1602_);
v___x_1605_ = lean_alloc_closure((void*)(l_Lean_Parser_whitespace), 2, 0);
v___x_1606_ = l_Lean_Parser_ParserState_next(v_s_1573_, v_c_1572_, v_i_1597_);
lean_dec(v_i_1597_);
v___x_1607_ = l_Lean_Parser_andthenFn(v___x_1604_, v___x_1605_, v_c_1572_, v___x_1606_);
return v___x_1607_;
}
else
{
lean_dec(v_i_1597_);
lean_dec_ref(v_c_1572_);
return v_s_1573_;
}
}
else
{
lean_dec(v_i_1597_);
lean_dec_ref(v_c_1572_);
return v_s_1573_;
}
}
}
}
else
{
lean_object* v_i_1608_; uint32_t v_curr_1609_; uint8_t v___x_1610_; 
v_i_1608_ = lean_string_utf8_next_fast(v_inputString_1580_, v_pos_1574_);
v_curr_1609_ = lean_string_utf8_get(v_inputString_1580_, v_i_1608_);
v___x_1610_ = lean_uint32_dec_eq(v_curr_1609_, v___x_1590_);
if (v___x_1610_ == 0)
{
lean_dec_ref(v_c_1572_);
return v_s_1573_;
}
else
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1611_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__1));
v___x_1612_ = lean_alloc_closure((void*)(l_Lean_Parser_whitespace), 2, 0);
v___x_1613_ = l_Lean_Parser_ParserState_next(v_s_1573_, v_c_1572_, v_i_1608_);
v___x_1614_ = l_Lean_Parser_andthenFn(v___x_1611_, v___x_1612_, v_c_1572_, v___x_1613_);
return v___x_1614_;
}
}
}
else
{
lean_inc(v_pos_1574_);
goto v___jp_1575_;
}
}
else
{
lean_inc(v_pos_1574_);
goto v___jp_1575_;
}
}
else
{
lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; 
lean_dec_ref(v_c_1572_);
v___x_1615_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__2));
v___x_1616_ = lean_box(0);
v___x_1617_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1573_, v___x_1615_, v___x_1616_, v___x_1583_);
return v___x_1617_;
}
}
else
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
lean_dec_ref(v_c_1572_);
v___x_1618_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__3));
v___x_1619_ = lean_box(0);
v___x_1620_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1573_, v___x_1618_, v___x_1619_, v___x_1579_);
return v___x_1620_;
}
}
else
{
lean_dec_ref(v_c_1572_);
return v_s_1573_;
}
v___jp_1575_:
{
lean_object* v___x_1576_; 
v___x_1576_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1573_, v_c_1572_, v_pos_1574_);
lean_dec(v_pos_1574_);
v_s_1573_ = v___x_1576_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_mkEmptySubstringAt(lean_object* v_c_1621_, lean_object* v_p_1622_){
_start:
{
lean_object* v_toInputContext_1623_; lean_object* v_inputString_1624_; lean_object* v_endPos_1625_; uint8_t v___x_1626_; 
v_toInputContext_1623_ = lean_ctor_get(v_c_1621_, 0);
v_inputString_1624_ = lean_ctor_get(v_toInputContext_1623_, 0);
v_endPos_1625_ = lean_ctor_get(v_toInputContext_1623_, 3);
v___x_1626_ = lean_nat_dec_le(v_p_1622_, v_endPos_1625_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1627_; 
lean_inc(v_endPos_1625_);
lean_inc_ref(v_inputString_1624_);
v___x_1627_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1627_, 0, v_inputString_1624_);
lean_ctor_set(v___x_1627_, 1, v_p_1622_);
lean_ctor_set(v___x_1627_, 2, v_endPos_1625_);
return v___x_1627_;
}
else
{
lean_object* v___x_1628_; 
lean_inc(v_p_1622_);
lean_inc_ref(v_inputString_1624_);
v___x_1628_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1628_, 0, v_inputString_1624_);
lean_ctor_set(v___x_1628_, 1, v_p_1622_);
lean_ctor_set(v___x_1628_, 2, v_p_1622_);
return v___x_1628_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_mkEmptySubstringAt___boxed(lean_object* v_c_1629_, lean_object* v_p_1630_){
_start:
{
lean_object* v_res_1631_; 
v_res_1631_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1629_, v_p_1630_);
lean_dec_ref(v_c_1629_);
return v_res_1631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(lean_object* v_startPos_1632_, uint8_t v_trailingWs_1633_, lean_object* v_c_1634_, lean_object* v_s_1635_){
_start:
{
lean_object* v_toInputContext_1636_; lean_object* v_pos_1637_; lean_object* v_inputString_1638_; lean_object* v_endPos_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1667_; 
v_toInputContext_1636_ = lean_ctor_get(v_c_1634_, 0);
lean_inc_ref(v_toInputContext_1636_);
v_pos_1637_ = lean_ctor_get(v_s_1635_, 2);
v_inputString_1638_ = lean_ctor_get(v_toInputContext_1636_, 0);
v_endPos_1639_ = lean_ctor_get(v_toInputContext_1636_, 3);
v_isSharedCheck_1667_ = !lean_is_exclusive(v_toInputContext_1636_);
if (v_isSharedCheck_1667_ == 0)
{
lean_object* v_unused_1668_; lean_object* v_unused_1669_; 
v_unused_1668_ = lean_ctor_get(v_toInputContext_1636_, 2);
lean_dec(v_unused_1668_);
v_unused_1669_ = lean_ctor_get(v_toInputContext_1636_, 1);
lean_dec(v_unused_1669_);
v___x_1641_ = v_toInputContext_1636_;
v_isShared_1642_ = v_isSharedCheck_1667_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_endPos_1639_);
lean_inc(v_inputString_1638_);
lean_dec(v_toInputContext_1636_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1667_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v_leading_1643_; lean_object* v_val_1644_; 
lean_inc(v_startPos_1632_);
v_leading_1643_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1634_, v_startPos_1632_);
v_val_1644_ = lean_string_utf8_extract(v_inputString_1638_, v_startPos_1632_, v_pos_1637_);
if (v_trailingWs_1633_ == 0)
{
lean_object* v_trailing_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1649_; 
lean_dec(v_endPos_1639_);
lean_dec_ref(v_inputString_1638_);
lean_inc(v_pos_1637_);
v_trailing_1645_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1634_, v_pos_1637_);
lean_dec_ref(v_c_1634_);
v___x_1646_ = lean_string_utf8_byte_size(v_val_1644_);
v___x_1647_ = lean_nat_add(v_startPos_1632_, v___x_1646_);
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 3, v___x_1647_);
lean_ctor_set(v___x_1641_, 2, v_trailing_1645_);
lean_ctor_set(v___x_1641_, 1, v_startPos_1632_);
lean_ctor_set(v___x_1641_, 0, v_leading_1643_);
v___x_1649_ = v___x_1641_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v_leading_1643_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v_startPos_1632_);
lean_ctor_set(v_reuseFailAlloc_1652_, 2, v_trailing_1645_);
lean_ctor_set(v_reuseFailAlloc_1652_, 3, v___x_1647_);
v___x_1649_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
lean_object* v_atom_1650_; lean_object* v___x_1651_; 
v_atom_1650_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_1650_, 0, v___x_1649_);
lean_ctor_set(v_atom_1650_, 1, v_val_1644_);
v___x_1651_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1635_, v_atom_1650_);
return v___x_1651_;
}
}
else
{
lean_object* v_s_1653_; lean_object* v___y_1655_; lean_object* v_pos_1663_; uint8_t v___x_1664_; 
lean_inc(v_pos_1637_);
v_s_1653_ = l_Lean_Parser_whitespace(v_c_1634_, v_s_1635_);
v_pos_1663_ = lean_ctor_get(v_s_1653_, 2);
v___x_1664_ = lean_nat_dec_le(v_pos_1663_, v_endPos_1639_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; 
v___x_1665_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1665_, 0, v_inputString_1638_);
lean_ctor_set(v___x_1665_, 1, v_pos_1637_);
lean_ctor_set(v___x_1665_, 2, v_endPos_1639_);
v___y_1655_ = v___x_1665_;
goto v___jp_1654_;
}
else
{
lean_object* v___x_1666_; 
lean_dec(v_endPos_1639_);
lean_inc(v_pos_1663_);
v___x_1666_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1666_, 0, v_inputString_1638_);
lean_ctor_set(v___x_1666_, 1, v_pos_1637_);
lean_ctor_set(v___x_1666_, 2, v_pos_1663_);
v___y_1655_ = v___x_1666_;
goto v___jp_1654_;
}
v___jp_1654_:
{
lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1659_; 
v___x_1656_ = lean_string_utf8_byte_size(v_val_1644_);
v___x_1657_ = lean_nat_add(v_startPos_1632_, v___x_1656_);
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 3, v___x_1657_);
lean_ctor_set(v___x_1641_, 2, v___y_1655_);
lean_ctor_set(v___x_1641_, 1, v_startPos_1632_);
lean_ctor_set(v___x_1641_, 0, v_leading_1643_);
v___x_1659_ = v___x_1641_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_leading_1643_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_startPos_1632_);
lean_ctor_set(v_reuseFailAlloc_1662_, 2, v___y_1655_);
lean_ctor_set(v_reuseFailAlloc_1662_, 3, v___x_1657_);
v___x_1659_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_object* v_atom_1660_; lean_object* v___x_1661_; 
v_atom_1660_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_1660_, 0, v___x_1659_);
lean_ctor_set(v_atom_1660_, 1, v_val_1644_);
v___x_1661_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1653_, v_atom_1660_);
return v___x_1661_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux___boxed(lean_object* v_startPos_1670_, lean_object* v_trailingWs_1671_, lean_object* v_c_1672_, lean_object* v_s_1673_){
_start:
{
uint8_t v_trailingWs_boxed_1674_; lean_object* v_res_1675_; 
v_trailingWs_boxed_1674_ = lean_unbox(v_trailingWs_1671_);
v_res_1675_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(v_startPos_1670_, v_trailingWs_boxed_1674_, v_c_1672_, v_s_1673_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawFn(lean_object* v_p_1676_, uint8_t v_trailingWs_1677_, lean_object* v_c_1678_, lean_object* v_s_1679_){
_start:
{
lean_object* v_pos_1680_; lean_object* v_s_1681_; lean_object* v_errorMsg_1682_; lean_object* v___x_1683_; uint8_t v___x_1684_; 
v_pos_1680_ = lean_ctor_get(v_s_1679_, 2);
lean_inc(v_pos_1680_);
lean_inc_ref(v_c_1678_);
v_s_1681_ = lean_apply_2(v_p_1676_, v_c_1678_, v_s_1679_);
v_errorMsg_1682_ = lean_ctor_get(v_s_1681_, 4);
lean_inc(v_errorMsg_1682_);
v___x_1683_ = lean_box(0);
v___x_1684_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1682_, v___x_1683_);
lean_dec(v_errorMsg_1682_);
if (v___x_1684_ == 0)
{
lean_dec(v_pos_1680_);
lean_dec_ref(v_c_1678_);
return v_s_1681_;
}
else
{
lean_object* v___x_1685_; 
v___x_1685_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(v_pos_1680_, v_trailingWs_1677_, v_c_1678_, v_s_1681_);
return v___x_1685_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawFn___boxed(lean_object* v_p_1686_, lean_object* v_trailingWs_1687_, lean_object* v_c_1688_, lean_object* v_s_1689_){
_start:
{
uint8_t v_trailingWs_boxed_1690_; lean_object* v_res_1691_; 
v_trailingWs_boxed_1690_ = lean_unbox(v_trailingWs_1687_);
v_res_1691_ = l_Lean_Parser_rawFn(v_p_1686_, v_trailingWs_boxed_1690_, v_c_1688_, v_s_1689_);
return v_res_1691_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_chFn___lam__0(uint32_t v_c_1692_, uint32_t v_d_1693_){
_start:
{
uint8_t v___x_1694_; 
v___x_1694_ = lean_uint32_dec_eq(v_c_1692_, v_d_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn___lam__0___boxed(lean_object* v_c_1695_, lean_object* v_d_1696_){
_start:
{
uint32_t v_c_boxed_1697_; uint32_t v_d_boxed_1698_; uint8_t v_res_1699_; lean_object* v_r_1700_; 
v_c_boxed_1697_ = lean_unbox_uint32(v_c_1695_);
lean_dec(v_c_1695_);
v_d_boxed_1698_ = lean_unbox_uint32(v_d_1696_);
lean_dec(v_d_1696_);
v_res_1699_ = l_Lean_Parser_chFn___lam__0(v_c_boxed_1697_, v_d_boxed_1698_);
v_r_1700_ = lean_box(v_res_1699_);
return v_r_1700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn(uint32_t v_c_1703_, uint8_t v_trailingWs_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_){
_start:
{
lean_object* v___x_1707_; lean_object* v___f_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1707_ = lean_box_uint32(v_c_1703_);
v___f_1708_ = lean_alloc_closure((void*)(l_Lean_Parser_chFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1708_, 0, v___x_1707_);
v___x_1709_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_1710_ = ((lean_object*)(l_Lean_Parser_chFn___closed__1));
v___x_1711_ = lean_string_push(v___x_1710_, v_c_1703_);
v___x_1712_ = lean_string_append(v___x_1709_, v___x_1711_);
lean_dec_ref(v___x_1711_);
v___x_1713_ = lean_string_append(v___x_1712_, v___x_1709_);
v___x_1714_ = lean_alloc_closure((void*)(l_Lean_Parser_satisfyFn___boxed), 4, 2);
lean_closure_set(v___x_1714_, 0, v___f_1708_);
lean_closure_set(v___x_1714_, 1, v___x_1713_);
v___x_1715_ = l_Lean_Parser_rawFn(v___x_1714_, v_trailingWs_1704_, v_a_1705_, v_a_1706_);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn___boxed(lean_object* v_c_1716_, lean_object* v_trailingWs_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_){
_start:
{
uint32_t v_c_boxed_1720_; uint8_t v_trailingWs_boxed_1721_; lean_object* v_res_1722_; 
v_c_boxed_1720_ = lean_unbox_uint32(v_c_1716_);
lean_dec(v_c_1716_);
v_trailingWs_boxed_1721_ = lean_unbox(v_trailingWs_1717_);
v_res_1722_ = l_Lean_Parser_chFn(v_c_boxed_1720_, v_trailingWs_boxed_1721_, v_a_1718_, v_a_1719_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawCh(uint32_t v_c_1723_, uint8_t v_trailingWs_1724_){
_start:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1725_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_1726_ = lean_box_uint32(v_c_1723_);
v___x_1727_ = lean_box(v_trailingWs_1724_);
v___x_1728_ = lean_alloc_closure((void*)(l_Lean_Parser_chFn___boxed), 4, 2);
lean_closure_set(v___x_1728_, 0, v___x_1726_);
lean_closure_set(v___x_1728_, 1, v___x_1727_);
v___x_1729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1725_);
lean_ctor_set(v___x_1729_, 1, v___x_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawCh___boxed(lean_object* v_c_1730_, lean_object* v_trailingWs_1731_){
_start:
{
uint32_t v_c_boxed_1732_; uint8_t v_trailingWs_boxed_1733_; lean_object* v_res_1734_; 
v_c_boxed_1732_ = lean_unbox_uint32(v_c_1730_);
lean_dec(v_c_1730_);
v_trailingWs_boxed_1733_ = lean_unbox(v_trailingWs_1731_);
v_res_1734_ = l_Lean_Parser_rawCh(v_c_boxed_1732_, v_trailingWs_boxed_1733_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexDigitFn(lean_object* v_c_1736_, lean_object* v_s_1737_){
_start:
{
lean_object* v_pos_1738_; lean_object* v_toInputContext_1739_; uint8_t v___x_1740_; 
v_pos_1738_ = lean_ctor_get(v_s_1737_, 2);
v_toInputContext_1739_ = lean_ctor_get(v_c_1736_, 0);
v___x_1740_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1739_, v_pos_1738_);
if (v___x_1740_ == 0)
{
lean_object* v_inputString_1741_; uint8_t v___x_1742_; uint32_t v_curr_1747_; lean_object* v_i_1748_; uint32_t v___x_1761_; uint8_t v___x_1762_; 
v_inputString_1741_ = lean_ctor_get(v_toInputContext_1739_, 0);
v___x_1742_ = 1;
v_curr_1747_ = lean_string_utf8_get_fast(v_inputString_1741_, v_pos_1738_);
v_i_1748_ = lean_string_utf8_next_fast(v_inputString_1741_, v_pos_1738_);
v___x_1761_ = 48;
v___x_1762_ = lean_uint32_dec_le(v___x_1761_, v_curr_1747_);
if (v___x_1762_ == 0)
{
goto v___jp_1755_;
}
else
{
uint32_t v___x_1763_; uint8_t v___x_1764_; 
v___x_1763_ = 57;
v___x_1764_ = lean_uint32_dec_le(v_curr_1747_, v___x_1763_);
if (v___x_1764_ == 0)
{
goto v___jp_1755_;
}
else
{
lean_object* v___x_1765_; 
v___x_1765_ = l_Lean_Parser_ParserState_setPos(v_s_1737_, v_i_1748_);
return v___x_1765_;
}
}
v___jp_1743_:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1744_ = ((lean_object*)(l_Lean_Parser_hexDigitFn___closed__0));
v___x_1745_ = lean_box(0);
v___x_1746_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1737_, v___x_1744_, v___x_1745_, v___x_1742_);
return v___x_1746_;
}
v___jp_1749_:
{
uint32_t v___x_1750_; uint8_t v___x_1751_; 
v___x_1750_ = 65;
v___x_1751_ = lean_uint32_dec_le(v___x_1750_, v_curr_1747_);
if (v___x_1751_ == 0)
{
goto v___jp_1743_;
}
else
{
uint32_t v___x_1752_; uint8_t v___x_1753_; 
v___x_1752_ = 70;
v___x_1753_ = lean_uint32_dec_le(v_curr_1747_, v___x_1752_);
if (v___x_1753_ == 0)
{
goto v___jp_1743_;
}
else
{
lean_object* v___x_1754_; 
v___x_1754_ = l_Lean_Parser_ParserState_setPos(v_s_1737_, v_i_1748_);
return v___x_1754_;
}
}
}
v___jp_1755_:
{
uint32_t v___x_1756_; uint8_t v___x_1757_; 
v___x_1756_ = 97;
v___x_1757_ = lean_uint32_dec_le(v___x_1756_, v_curr_1747_);
if (v___x_1757_ == 0)
{
goto v___jp_1749_;
}
else
{
uint32_t v___x_1758_; uint8_t v___x_1759_; 
v___x_1758_ = 102;
v___x_1759_ = lean_uint32_dec_le(v_curr_1747_, v___x_1758_);
if (v___x_1759_ == 0)
{
goto v___jp_1749_;
}
else
{
lean_object* v___x_1760_; 
v___x_1760_ = l_Lean_Parser_ParserState_setPos(v_s_1737_, v_i_1748_);
return v___x_1760_;
}
}
}
}
else
{
lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1766_ = lean_box(0);
v___x_1767_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1737_, v___x_1766_);
return v___x_1767_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexDigitFn___boxed(lean_object* v_c_1768_, lean_object* v_s_1769_){
_start:
{
lean_object* v_res_1770_; 
v_res_1770_ = l_Lean_Parser_hexDigitFn(v_c_1768_, v_s_1769_);
lean_dec_ref(v_c_1768_);
return v_res_1770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_stringGapFn(uint8_t v_seenNewline_1773_, lean_object* v_c_1774_, lean_object* v_s_1775_){
_start:
{
lean_object* v_pos_1776_; lean_object* v_toInputContext_1780_; uint8_t v___x_1781_; 
v_pos_1776_ = lean_ctor_get(v_s_1775_, 2);
v_toInputContext_1780_ = lean_ctor_get(v_c_1774_, 0);
v___x_1781_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1780_, v_pos_1776_);
if (v___x_1781_ == 0)
{
lean_object* v_inputString_1782_; uint8_t v___x_1783_; uint32_t v_curr_1784_; uint32_t v___x_1785_; uint8_t v___x_1786_; 
v_inputString_1782_ = lean_ctor_get(v_toInputContext_1780_, 0);
v___x_1783_ = 1;
v_curr_1784_ = lean_string_utf8_get_fast(v_inputString_1782_, v_pos_1776_);
v___x_1785_ = 10;
v___x_1786_ = lean_uint32_dec_eq(v_curr_1784_, v___x_1785_);
if (v___x_1786_ == 0)
{
uint32_t v___x_1787_; uint8_t v___x_1788_; 
v___x_1787_ = 32;
v___x_1788_ = lean_uint32_dec_eq(v_curr_1784_, v___x_1787_);
if (v___x_1788_ == 0)
{
uint32_t v___x_1789_; uint8_t v___x_1790_; 
v___x_1789_ = 9;
v___x_1790_ = lean_uint32_dec_eq(v_curr_1784_, v___x_1789_);
if (v___x_1790_ == 0)
{
uint32_t v___x_1791_; uint8_t v___x_1792_; 
v___x_1791_ = 13;
v___x_1792_ = lean_uint32_dec_eq(v_curr_1784_, v___x_1791_);
if (v___x_1792_ == 0)
{
if (v_seenNewline_1773_ == 0)
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1793_ = ((lean_object*)(l_Lean_Parser_stringGapFn___closed__0));
v___x_1794_ = lean_box(0);
v___x_1795_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1775_, v___x_1793_, v___x_1794_, v___x_1783_);
return v___x_1795_;
}
else
{
return v_s_1775_;
}
}
else
{
lean_inc(v_pos_1776_);
goto v___jp_1777_;
}
}
else
{
lean_inc(v_pos_1776_);
goto v___jp_1777_;
}
}
else
{
lean_inc(v_pos_1776_);
goto v___jp_1777_;
}
}
else
{
if (v_seenNewline_1773_ == 0)
{
lean_object* v___x_1796_; 
lean_inc(v_pos_1776_);
v___x_1796_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1775_, v_c_1774_, v_pos_1776_);
lean_dec(v_pos_1776_);
v_seenNewline_1773_ = v___x_1783_;
v_s_1775_ = v___x_1796_;
goto _start;
}
else
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1798_ = ((lean_object*)(l_Lean_Parser_stringGapFn___closed__1));
v___x_1799_ = lean_box(0);
v___x_1800_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1775_, v___x_1798_, v___x_1799_, v___x_1783_);
return v___x_1800_;
}
}
}
else
{
return v_s_1775_;
}
v___jp_1777_:
{
lean_object* v___x_1778_; 
v___x_1778_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1775_, v_c_1774_, v_pos_1776_);
lean_dec(v_pos_1776_);
v_s_1775_ = v___x_1778_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_stringGapFn___boxed(lean_object* v_seenNewline_1801_, lean_object* v_c_1802_, lean_object* v_s_1803_){
_start:
{
uint8_t v_seenNewline_boxed_1804_; lean_object* v_res_1805_; 
v_seenNewline_boxed_1804_ = lean_unbox(v_seenNewline_1801_);
v_res_1805_ = l_Lean_Parser_stringGapFn(v_seenNewline_boxed_1804_, v_c_1802_, v_s_1803_);
lean_dec_ref(v_c_1802_);
return v_res_1805_;
}
}
static lean_object* _init_l_Lean_Parser_quotedCharCoreFn___closed__1(void){
_start:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1807_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
lean_inc_ref(v___x_1807_);
v___x_1808_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_1808_, 0, v___x_1807_);
lean_closure_set(v___x_1808_, 1, v___x_1807_);
return v___x_1808_;
}
}
static lean_object* _init_l_Lean_Parser_quotedCharCoreFn___closed__2(void){
_start:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; 
v___x_1809_ = lean_obj_once(&l_Lean_Parser_quotedCharCoreFn___closed__1, &l_Lean_Parser_quotedCharCoreFn___closed__1_once, _init_l_Lean_Parser_quotedCharCoreFn___closed__1);
v___x_1810_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1811_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_1811_, 0, v___x_1810_);
lean_closure_set(v___x_1811_, 1, v___x_1809_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharCoreFn(lean_object* v_isQuotable_1812_, uint8_t v_inString_1813_, lean_object* v_c_1814_, lean_object* v_s_1815_){
_start:
{
lean_object* v_pos_1816_; lean_object* v_toInputContext_1817_; uint8_t v___x_1818_; 
v_pos_1816_ = lean_ctor_get(v_s_1815_, 2);
v_toInputContext_1817_ = lean_ctor_get(v_c_1814_, 0);
v___x_1818_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1817_, v_pos_1816_);
if (v___x_1818_ == 0)
{
lean_object* v_inputString_1819_; uint32_t v_curr_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; 
v_inputString_1819_ = lean_ctor_get(v_toInputContext_1817_, 0);
v_curr_1820_ = lean_string_utf8_get_fast(v_inputString_1819_, v_pos_1816_);
v___x_1821_ = lean_box_uint32(v_curr_1820_);
v___x_1822_ = lean_apply_1(v_isQuotable_1812_, v___x_1821_);
v___x_1823_ = lean_unbox(v___x_1822_);
if (v___x_1823_ == 0)
{
uint32_t v___x_1824_; uint8_t v___x_1825_; 
v___x_1824_ = 120;
v___x_1825_ = lean_uint32_dec_eq(v_curr_1820_, v___x_1824_);
if (v___x_1825_ == 0)
{
uint32_t v___x_1826_; uint8_t v___x_1827_; 
v___x_1826_ = 117;
v___x_1827_ = lean_uint32_dec_eq(v_curr_1820_, v___x_1826_);
if (v___x_1827_ == 0)
{
uint8_t v___x_1828_; 
v___x_1828_ = 1;
if (v_inString_1813_ == 0)
{
lean_dec_ref(v_c_1814_);
goto v___jp_1829_;
}
else
{
uint32_t v___x_1833_; uint8_t v___x_1834_; 
v___x_1833_ = 10;
v___x_1834_ = lean_uint32_dec_eq(v_curr_1820_, v___x_1833_);
if (v___x_1834_ == 0)
{
lean_dec_ref(v_c_1814_);
goto v___jp_1829_;
}
else
{
lean_object* v___x_1835_; 
v___x_1835_ = l_Lean_Parser_stringGapFn(v___x_1827_, v_c_1814_, v_s_1815_);
lean_dec_ref(v_c_1814_);
return v___x_1835_;
}
}
v___jp_1829_:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1830_ = ((lean_object*)(l_Lean_Parser_quotedCharCoreFn___closed__0));
v___x_1831_ = lean_box(0);
v___x_1832_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1815_, v___x_1830_, v___x_1831_, v___x_1828_);
return v___x_1832_;
}
}
else
{
lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
lean_inc(v_pos_1816_);
v___x_1836_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1837_ = lean_obj_once(&l_Lean_Parser_quotedCharCoreFn___closed__2, &l_Lean_Parser_quotedCharCoreFn___closed__2_once, _init_l_Lean_Parser_quotedCharCoreFn___closed__2);
v___x_1838_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1815_, v_c_1814_, v_pos_1816_);
lean_dec(v_pos_1816_);
v___x_1839_ = l_Lean_Parser_andthenFn(v___x_1836_, v___x_1837_, v_c_1814_, v___x_1838_);
return v___x_1839_;
}
}
else
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
lean_inc(v_pos_1816_);
v___x_1840_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1841_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1815_, v_c_1814_, v_pos_1816_);
lean_dec(v_pos_1816_);
lean_inc_ref(v___x_1840_);
v___x_1842_ = l_Lean_Parser_andthenFn(v___x_1840_, v___x_1840_, v_c_1814_, v___x_1841_);
return v___x_1842_;
}
}
else
{
lean_object* v___x_1843_; 
lean_inc(v_pos_1816_);
v___x_1843_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1815_, v_c_1814_, v_pos_1816_);
lean_dec(v_pos_1816_);
lean_dec_ref(v_c_1814_);
return v___x_1843_;
}
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_dec_ref(v_c_1814_);
lean_dec_ref(v_isQuotable_1812_);
v___x_1844_ = lean_box(0);
v___x_1845_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1815_, v___x_1844_);
return v___x_1845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharCoreFn___boxed(lean_object* v_isQuotable_1846_, lean_object* v_inString_1847_, lean_object* v_c_1848_, lean_object* v_s_1849_){
_start:
{
uint8_t v_inString_boxed_1850_; lean_object* v_res_1851_; 
v_inString_boxed_1850_ = lean_unbox(v_inString_1847_);
v_res_1851_ = l_Lean_Parser_quotedCharCoreFn(v_isQuotable_1846_, v_inString_boxed_1850_, v_c_1848_, v_s_1849_);
return v_res_1851_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isQuotableCharDefault(uint32_t v_c_1852_){
_start:
{
uint32_t v___x_1853_; uint8_t v___x_1854_; 
v___x_1853_ = 92;
v___x_1854_ = lean_uint32_dec_eq(v_c_1852_, v___x_1853_);
if (v___x_1854_ == 0)
{
uint32_t v___x_1855_; uint8_t v___x_1856_; 
v___x_1855_ = 34;
v___x_1856_ = lean_uint32_dec_eq(v_c_1852_, v___x_1855_);
if (v___x_1856_ == 0)
{
uint32_t v___x_1857_; uint8_t v___x_1858_; 
v___x_1857_ = 39;
v___x_1858_ = lean_uint32_dec_eq(v_c_1852_, v___x_1857_);
if (v___x_1858_ == 0)
{
uint32_t v___x_1859_; uint8_t v___x_1860_; 
v___x_1859_ = 114;
v___x_1860_ = lean_uint32_dec_eq(v_c_1852_, v___x_1859_);
if (v___x_1860_ == 0)
{
uint32_t v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = 110;
v___x_1862_ = lean_uint32_dec_eq(v_c_1852_, v___x_1861_);
if (v___x_1862_ == 0)
{
uint32_t v___x_1863_; uint8_t v___x_1864_; 
v___x_1863_ = 116;
v___x_1864_ = lean_uint32_dec_eq(v_c_1852_, v___x_1863_);
return v___x_1864_;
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
else
{
return v___x_1856_;
}
}
else
{
return v___x_1854_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isQuotableCharDefault___boxed(lean_object* v_c_1865_){
_start:
{
uint32_t v_c_boxed_1866_; uint8_t v_res_1867_; lean_object* v_r_1868_; 
v_c_boxed_1866_ = lean_unbox_uint32(v_c_1865_);
lean_dec(v_c_1865_);
v_res_1867_ = l_Lean_Parser_isQuotableCharDefault(v_c_boxed_1866_);
v_r_1868_ = lean_box(v_res_1867_);
return v_r_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharFn(lean_object* v_a_1870_, lean_object* v_a_1871_){
_start:
{
lean_object* v___x_1872_; uint8_t v___x_1873_; lean_object* v___x_1874_; 
v___x_1872_ = ((lean_object*)(l_Lean_Parser_quotedCharFn___closed__0));
v___x_1873_ = 0;
v___x_1874_ = l_Lean_Parser_quotedCharCoreFn(v___x_1872_, v___x_1873_, v_a_1870_, v_a_1871_);
return v___x_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedStringFn(lean_object* v_a_1875_, lean_object* v_a_1876_){
_start:
{
lean_object* v___x_1877_; uint8_t v___x_1878_; lean_object* v___x_1879_; 
v___x_1877_ = ((lean_object*)(l_Lean_Parser_quotedCharFn___closed__0));
v___x_1878_ = 1;
v___x_1879_ = l_Lean_Parser_quotedCharCoreFn(v___x_1877_, v___x_1878_, v_a_1875_, v_a_1876_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkNodeToken(lean_object* v_n_1880_, lean_object* v_startPos_1881_, uint8_t v_includeWhitespace_1882_, lean_object* v_c_1883_, lean_object* v_s_1884_){
_start:
{
lean_object* v_pos_1885_; lean_object* v_errorMsg_1886_; lean_object* v___x_1887_; uint8_t v___x_1888_; 
v_pos_1885_ = lean_ctor_get(v_s_1884_, 2);
v_errorMsg_1886_ = lean_ctor_get(v_s_1884_, 4);
v___x_1887_ = lean_box(0);
v___x_1888_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1886_, v___x_1887_);
if (v___x_1888_ == 0)
{
lean_dec_ref(v_c_1883_);
lean_dec(v_startPos_1881_);
lean_dec(v_n_1880_);
return v_s_1884_;
}
else
{
lean_object* v_toInputContext_1889_; lean_object* v_inputString_1890_; lean_object* v_endPos_1891_; lean_object* v___x_1893_; uint8_t v_isShared_1894_; uint8_t v_isSharedCheck_1913_; 
lean_inc(v_pos_1885_);
v_toInputContext_1889_ = lean_ctor_get(v_c_1883_, 0);
lean_inc_ref(v_toInputContext_1889_);
v_inputString_1890_ = lean_ctor_get(v_toInputContext_1889_, 0);
v_endPos_1891_ = lean_ctor_get(v_toInputContext_1889_, 3);
v_isSharedCheck_1913_ = !lean_is_exclusive(v_toInputContext_1889_);
if (v_isSharedCheck_1913_ == 0)
{
lean_object* v_unused_1914_; lean_object* v_unused_1915_; 
v_unused_1914_ = lean_ctor_get(v_toInputContext_1889_, 2);
lean_dec(v_unused_1914_);
v_unused_1915_ = lean_ctor_get(v_toInputContext_1889_, 1);
lean_dec(v_unused_1915_);
v___x_1893_ = v_toInputContext_1889_;
v_isShared_1894_ = v_isSharedCheck_1913_;
goto v_resetjp_1892_;
}
else
{
lean_inc(v_endPos_1891_);
lean_inc(v_inputString_1890_);
lean_dec(v_toInputContext_1889_);
v___x_1893_ = lean_box(0);
v_isShared_1894_ = v_isSharedCheck_1913_;
goto v_resetjp_1892_;
}
v_resetjp_1892_:
{
lean_object* v_leading_1895_; lean_object* v_val_1896_; lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1906_; lean_object* v_pos_1907_; 
lean_inc(v_startPos_1881_);
v_leading_1895_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1883_, v_startPos_1881_);
v_val_1896_ = lean_string_utf8_extract(v_inputString_1890_, v_startPos_1881_, v_pos_1885_);
if (v_includeWhitespace_1882_ == 0)
{
lean_dec_ref(v_c_1883_);
lean_inc(v_pos_1885_);
v___y_1906_ = v_s_1884_;
v_pos_1907_ = v_pos_1885_;
goto v___jp_1905_;
}
else
{
lean_object* v___x_1911_; lean_object* v_pos_1912_; 
v___x_1911_ = l_Lean_Parser_whitespace(v_c_1883_, v_s_1884_);
v_pos_1912_ = lean_ctor_get(v___x_1911_, 2);
lean_inc(v_pos_1912_);
v___y_1906_ = v___x_1911_;
v_pos_1907_ = v_pos_1912_;
goto v___jp_1905_;
}
v___jp_1897_:
{
lean_object* v_info_1901_; 
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 3, v_pos_1885_);
lean_ctor_set(v___x_1893_, 2, v___y_1899_);
lean_ctor_set(v___x_1893_, 1, v_startPos_1881_);
lean_ctor_set(v___x_1893_, 0, v_leading_1895_);
v_info_1901_ = v___x_1893_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v_leading_1895_);
lean_ctor_set(v_reuseFailAlloc_1904_, 1, v_startPos_1881_);
lean_ctor_set(v_reuseFailAlloc_1904_, 2, v___y_1899_);
lean_ctor_set(v_reuseFailAlloc_1904_, 3, v_pos_1885_);
v_info_1901_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1900_;
}
v_reusejp_1900_:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1902_ = l_Lean_Syntax_mkLit(v_n_1880_, v_val_1896_, v_info_1901_);
v___x_1903_ = l_Lean_Parser_ParserState_pushSyntax(v___y_1898_, v___x_1902_);
return v___x_1903_;
}
}
v___jp_1905_:
{
uint8_t v___x_1908_; 
v___x_1908_ = lean_nat_dec_le(v_pos_1907_, v_endPos_1891_);
if (v___x_1908_ == 0)
{
lean_object* v___x_1909_; 
lean_dec(v_pos_1907_);
lean_inc(v_pos_1885_);
v___x_1909_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1909_, 0, v_inputString_1890_);
lean_ctor_set(v___x_1909_, 1, v_pos_1885_);
lean_ctor_set(v___x_1909_, 2, v_endPos_1891_);
v___y_1898_ = v___y_1906_;
v___y_1899_ = v___x_1909_;
goto v___jp_1897_;
}
else
{
lean_object* v___x_1910_; 
lean_dec(v_endPos_1891_);
lean_inc(v_pos_1885_);
v___x_1910_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1910_, 0, v_inputString_1890_);
lean_ctor_set(v___x_1910_, 1, v_pos_1885_);
lean_ctor_set(v___x_1910_, 2, v_pos_1907_);
v___y_1898_ = v___y_1906_;
v___y_1899_ = v___x_1910_;
goto v___jp_1897_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkNodeToken___boxed(lean_object* v_n_1916_, lean_object* v_startPos_1917_, lean_object* v_includeWhitespace_1918_, lean_object* v_c_1919_, lean_object* v_s_1920_){
_start:
{
uint8_t v_includeWhitespace_boxed_1921_; lean_object* v_res_1922_; 
v_includeWhitespace_boxed_1921_ = lean_unbox(v_includeWhitespace_1918_);
v_res_1922_ = l_Lean_Parser_mkNodeToken(v_n_1916_, v_startPos_1917_, v_includeWhitespace_boxed_1921_, v_c_1919_, v_s_1920_);
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_charLitFnAux(lean_object* v_startPos_1927_, lean_object* v_c_1928_, lean_object* v_s_1929_){
_start:
{
lean_object* v_pos_1930_; lean_object* v_toInputContext_1931_; uint8_t v___x_1932_; 
v_pos_1930_ = lean_ctor_get(v_s_1929_, 2);
v_toInputContext_1931_ = lean_ctor_get(v_c_1928_, 0);
v___x_1932_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1931_, v_pos_1930_);
if (v___x_1932_ == 0)
{
lean_object* v_inputString_1933_; uint8_t v___x_1934_; lean_object* v___y_1936_; uint32_t v_curr_1951_; lean_object* v___x_1952_; lean_object* v_s_1953_; uint32_t v___x_1954_; uint8_t v___x_1955_; 
v_inputString_1933_ = lean_ctor_get(v_toInputContext_1931_, 0);
v___x_1934_ = 1;
v_curr_1951_ = lean_string_utf8_get_fast(v_inputString_1933_, v_pos_1930_);
v___x_1952_ = lean_string_utf8_next_fast(v_inputString_1933_, v_pos_1930_);
v_s_1953_ = l_Lean_Parser_ParserState_setPos(v_s_1929_, v___x_1952_);
v___x_1954_ = 92;
v___x_1955_ = lean_uint32_dec_eq(v_curr_1951_, v___x_1954_);
if (v___x_1955_ == 0)
{
v___y_1936_ = v_s_1953_;
goto v___jp_1935_;
}
else
{
lean_object* v___x_1956_; 
lean_inc_ref(v_c_1928_);
v___x_1956_ = l_Lean_Parser_quotedCharFn(v_c_1928_, v_s_1953_);
v___y_1936_ = v___x_1956_;
goto v___jp_1935_;
}
v___jp_1935_:
{
lean_object* v_pos_1937_; lean_object* v_errorMsg_1938_; lean_object* v___x_1939_; uint8_t v___x_1940_; 
v_pos_1937_ = lean_ctor_get(v___y_1936_, 2);
v_errorMsg_1938_ = lean_ctor_get(v___y_1936_, 4);
v___x_1939_ = lean_box(0);
v___x_1940_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1938_, v___x_1939_);
if (v___x_1940_ == 0)
{
lean_dec_ref(v_c_1928_);
lean_dec(v_startPos_1927_);
return v___y_1936_;
}
else
{
uint32_t v_curr_1941_; lean_object* v___x_1942_; lean_object* v_s_1943_; uint32_t v___x_1944_; uint8_t v___x_1945_; 
v_curr_1941_ = lean_string_utf8_get(v_inputString_1933_, v_pos_1937_);
v___x_1942_ = lean_string_utf8_next(v_inputString_1933_, v_pos_1937_);
v_s_1943_ = l_Lean_Parser_ParserState_setPos(v___y_1936_, v___x_1942_);
v___x_1944_ = 39;
v___x_1945_ = lean_uint32_dec_eq(v_curr_1941_, v___x_1944_);
if (v___x_1945_ == 0)
{
lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
lean_dec_ref(v_c_1928_);
lean_dec(v_startPos_1927_);
v___x_1946_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__0));
v___x_1947_ = lean_box(0);
v___x_1948_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1943_, v___x_1946_, v___x_1947_, v___x_1934_);
return v___x_1948_;
}
else
{
lean_object* v___x_1949_; lean_object* v___x_1950_; 
v___x_1949_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__2));
v___x_1950_ = l_Lean_Parser_mkNodeToken(v___x_1949_, v_startPos_1927_, v___x_1934_, v_c_1928_, v_s_1943_);
return v___x_1950_;
}
}
}
}
else
{
lean_object* v___x_1957_; lean_object* v___x_1958_; 
lean_dec_ref(v_c_1928_);
lean_dec(v_startPos_1927_);
v___x_1957_ = lean_box(0);
v___x_1958_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1929_, v___x_1957_);
return v___x_1958_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFnAux___boxed(lean_object* v_startPos_1963_, lean_object* v_includeWhitespace_1964_, lean_object* v_c_1965_, lean_object* v_s_1966_){
_start:
{
uint8_t v_includeWhitespace_boxed_1967_; lean_object* v_res_1968_; 
v_includeWhitespace_boxed_1967_ = lean_unbox(v_includeWhitespace_1964_);
v_res_1968_ = l_Lean_Parser_strLitFnAux(v_startPos_1963_, v_includeWhitespace_boxed_1967_, v_c_1965_, v_s_1966_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFnAux(lean_object* v_startPos_1969_, uint8_t v_includeWhitespace_1970_, lean_object* v_c_1971_, lean_object* v_s_1972_){
_start:
{
lean_object* v_pos_1973_; lean_object* v_toInputContext_1974_; uint8_t v___x_1975_; 
v_pos_1973_ = lean_ctor_get(v_s_1972_, 2);
v_toInputContext_1974_ = lean_ctor_get(v_c_1971_, 0);
v___x_1975_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1974_, v_pos_1973_);
if (v___x_1975_ == 0)
{
lean_object* v_inputString_1976_; uint32_t v_curr_1977_; lean_object* v___x_1978_; lean_object* v_s_1979_; uint32_t v___x_1980_; uint8_t v___x_1981_; 
v_inputString_1976_ = lean_ctor_get(v_toInputContext_1974_, 0);
v_curr_1977_ = lean_string_utf8_get_fast(v_inputString_1976_, v_pos_1973_);
v___x_1978_ = lean_string_utf8_next_fast(v_inputString_1976_, v_pos_1973_);
v_s_1979_ = l_Lean_Parser_ParserState_setPos(v_s_1972_, v___x_1978_);
v___x_1980_ = 34;
v___x_1981_ = lean_uint32_dec_eq(v_curr_1977_, v___x_1980_);
if (v___x_1981_ == 0)
{
uint32_t v___x_1982_; uint8_t v___x_1983_; 
v___x_1982_ = 92;
v___x_1983_ = lean_uint32_dec_eq(v_curr_1977_, v___x_1982_);
if (v___x_1983_ == 0)
{
v_s_1972_ = v_s_1979_;
goto _start;
}
else
{
lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1985_ = lean_alloc_closure((void*)(l_Lean_Parser_quotedStringFn), 2, 0);
v___x_1986_ = lean_box(v_includeWhitespace_1970_);
v___x_1987_ = lean_alloc_closure((void*)(l_Lean_Parser_strLitFnAux___boxed), 4, 2);
lean_closure_set(v___x_1987_, 0, v_startPos_1969_);
lean_closure_set(v___x_1987_, 1, v___x_1986_);
v___x_1988_ = l_Lean_Parser_andthenFn(v___x_1985_, v___x_1987_, v_c_1971_, v_s_1979_);
return v___x_1988_;
}
}
else
{
lean_object* v___x_1989_; lean_object* v___x_1990_; 
v___x_1989_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_1990_ = l_Lean_Parser_mkNodeToken(v___x_1989_, v_startPos_1969_, v_includeWhitespace_1970_, v_c_1971_, v_s_1979_);
return v___x_1990_;
}
}
else
{
lean_object* v___x_1991_; lean_object* v___x_1992_; 
lean_dec_ref(v_c_1971_);
v___x_1991_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__2));
v___x_1992_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_1972_, v___x_1991_, v_startPos_1969_);
return v___x_1992_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitFnAux(lean_object* v_startPos_1999_, lean_object* v_c_2000_, lean_object* v_s_2001_){
_start:
{
lean_object* v_pos_2002_; lean_object* v_toInputContext_2003_; uint8_t v___x_2004_; 
v_pos_2002_ = lean_ctor_get(v_s_2001_, 2);
v_toInputContext_2003_ = lean_ctor_get(v_c_2000_, 0);
v___x_2004_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2003_, v_pos_2002_);
if (v___x_2004_ == 0)
{
lean_object* v_inputString_2005_; uint8_t v___x_2006_; uint32_t v_curr_2007_; uint32_t v___x_2008_; uint8_t v___x_2009_; 
v_inputString_2005_ = lean_ctor_get(v_toInputContext_2003_, 0);
v___x_2006_ = 1;
v_curr_2007_ = lean_string_utf8_get_fast(v_inputString_2005_, v_pos_2002_);
v___x_2008_ = 34;
v___x_2009_ = lean_uint32_dec_eq(v_curr_2007_, v___x_2008_);
if (v___x_2009_ == 0)
{
uint32_t v___x_2010_; uint8_t v___x_2011_; 
v___x_2010_ = 92;
v___x_2011_ = lean_uint32_dec_eq(v_curr_2007_, v___x_2010_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2012_; lean_object* v___x_2013_; uint8_t v___x_2014_; 
v___x_2012_ = lean_unsigned_to_nat(128u);
v___x_2013_ = lean_uint32_to_nat(v_curr_2007_);
v___x_2014_ = lean_nat_dec_le(v___x_2012_, v___x_2013_);
lean_dec(v___x_2013_);
if (v___x_2014_ == 0)
{
lean_object* v___x_2015_; 
lean_inc(v_pos_2002_);
v___x_2015_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2001_, v_c_2000_, v_pos_2002_);
lean_dec(v_pos_2002_);
v_s_2001_ = v___x_2015_;
goto _start;
}
else
{
lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
lean_dec_ref(v_c_2000_);
lean_dec(v_startPos_1999_);
v___x_2017_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__0));
v___x_2018_ = lean_box(0);
v___x_2019_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2001_, v___x_2017_, v___x_2018_, v___x_2006_);
return v___x_2019_;
}
}
else
{
lean_object* v_s_2020_; lean_object* v_pos_2021_; uint8_t v___x_2022_; 
lean_inc(v_pos_2002_);
v_s_2020_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2001_, v_c_2000_, v_pos_2002_);
lean_dec(v_pos_2002_);
v_pos_2021_ = lean_ctor_get(v_s_2020_, 2);
v___x_2022_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2003_, v_pos_2021_);
if (v___x_2022_ == 0)
{
uint32_t v___x_2023_; uint32_t v___x_2024_; uint8_t v___x_2025_; 
v___x_2023_ = lean_string_utf8_get_fast(v_inputString_2005_, v_pos_2021_);
v___x_2024_ = 117;
v___x_2025_ = lean_uint32_dec_eq(v___x_2023_, v___x_2024_);
if (v___x_2025_ == 0)
{
lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2026_ = lean_alloc_closure((void*)(l_Lean_Parser_quotedStringFn), 2, 0);
v___x_2027_ = lean_alloc_closure((void*)(l_Lean_Parser_byteStrLitFnAux), 3, 1);
lean_closure_set(v___x_2027_, 0, v_startPos_1999_);
v___x_2028_ = l_Lean_Parser_andthenFn(v___x_2026_, v___x_2027_, v_c_2000_, v_s_2020_);
return v___x_2028_;
}
else
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
lean_dec_ref(v_c_2000_);
lean_dec(v_startPos_1999_);
v___x_2029_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__1));
v___x_2030_ = lean_box(0);
v___x_2031_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2020_, v___x_2029_, v___x_2030_, v___x_2006_);
return v___x_2031_;
}
}
else
{
lean_object* v___x_2032_; lean_object* v___x_2033_; 
lean_dec_ref(v_c_2000_);
lean_dec(v_startPos_1999_);
v___x_2032_ = lean_box(0);
v___x_2033_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2020_, v___x_2032_);
return v___x_2033_;
}
}
}
else
{
lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; 
lean_inc(v_pos_2002_);
v___x_2034_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__3));
v___x_2035_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2001_, v_c_2000_, v_pos_2002_);
lean_dec(v_pos_2002_);
v___x_2036_ = l_Lean_Parser_mkNodeToken(v___x_2034_, v_startPos_1999_, v___x_2006_, v_c_2000_, v___x_2035_);
return v___x_2036_;
}
}
else
{
lean_object* v___x_2037_; lean_object* v___x_2038_; 
lean_dec_ref(v_c_2000_);
v___x_2037_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__4));
v___x_2038_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2001_, v___x_2037_, v_startPos_1999_);
return v___x_2038_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isRawStrLitStart(lean_object* v_c_2039_, lean_object* v_i_2040_){
_start:
{
lean_object* v_toInputContext_2041_; uint8_t v___x_2042_; 
v_toInputContext_2041_ = lean_ctor_get(v_c_2039_, 0);
v___x_2042_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2041_, v_i_2040_);
if (v___x_2042_ == 0)
{
lean_object* v_inputString_2043_; uint32_t v_curr_2044_; uint32_t v___x_2045_; uint8_t v___x_2046_; 
v_inputString_2043_ = lean_ctor_get(v_toInputContext_2041_, 0);
v_curr_2044_ = lean_string_utf8_get_fast(v_inputString_2043_, v_i_2040_);
v___x_2045_ = 35;
v___x_2046_ = lean_uint32_dec_eq(v_curr_2044_, v___x_2045_);
if (v___x_2046_ == 0)
{
uint32_t v___x_2047_; uint8_t v___x_2048_; 
lean_dec(v_i_2040_);
v___x_2047_ = 34;
v___x_2048_ = lean_uint32_dec_eq(v_curr_2044_, v___x_2047_);
return v___x_2048_;
}
else
{
lean_object* v___x_2049_; 
v___x_2049_ = lean_string_utf8_next_fast(v_inputString_2043_, v_i_2040_);
lean_dec(v_i_2040_);
v_i_2040_ = v___x_2049_;
goto _start;
}
}
else
{
uint8_t v___x_2051_; 
lean_dec(v_i_2040_);
v___x_2051_ = 0;
return v___x_2051_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isRawStrLitStart___boxed(lean_object* v_c_2052_, lean_object* v_i_2053_){
_start:
{
uint8_t v_res_2054_; lean_object* v_r_2055_; 
v_res_2054_ = l_Lean_Parser_isRawStrLitStart(v_c_2052_, v_i_2053_);
lean_dec_ref(v_c_2052_);
v_r_2055_ = lean_box(v_res_2054_);
return v_r_2055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(lean_object* v_startPos_2057_, lean_object* v_s_2058_){
_start:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2059_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated___closed__0));
v___x_2060_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2058_, v___x_2059_, v_startPos_2057_);
return v___x_2060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(lean_object* v_startPos_2061_, lean_object* v_num_2062_, lean_object* v_closingNum_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v_pos_2066_; lean_object* v_toInputContext_2067_; uint8_t v___x_2068_; 
v_pos_2066_ = lean_ctor_get(v_a_2065_, 2);
v_toInputContext_2067_ = lean_ctor_get(v_a_2064_, 0);
v___x_2068_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2067_, v_pos_2066_);
if (v___x_2068_ == 0)
{
lean_object* v_inputString_2069_; uint32_t v_curr_2070_; lean_object* v___x_2071_; lean_object* v_s_2072_; uint32_t v___x_2073_; uint8_t v___x_2074_; 
v_inputString_2069_ = lean_ctor_get(v_toInputContext_2067_, 0);
v_curr_2070_ = lean_string_utf8_get_fast(v_inputString_2069_, v_pos_2066_);
v___x_2071_ = lean_string_utf8_next_fast(v_inputString_2069_, v_pos_2066_);
v_s_2072_ = l_Lean_Parser_ParserState_setPos(v_a_2065_, v___x_2071_);
v___x_2073_ = 35;
v___x_2074_ = lean_uint32_dec_eq(v_curr_2070_, v___x_2073_);
if (v___x_2074_ == 0)
{
uint32_t v___x_2075_; uint8_t v___x_2076_; 
lean_dec(v_closingNum_2063_);
v___x_2075_ = 34;
v___x_2076_ = lean_uint32_dec_eq(v_curr_2070_, v___x_2075_);
if (v___x_2076_ == 0)
{
lean_object* v___x_2077_; 
v___x_2077_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2061_, v_num_2062_, v_a_2064_, v_s_2072_);
return v___x_2077_;
}
else
{
lean_object* v___x_2078_; 
v___x_2078_ = lean_unsigned_to_nat(0u);
v_closingNum_2063_ = v___x_2078_;
v_a_2065_ = v_s_2072_;
goto _start;
}
}
else
{
lean_object* v___x_2080_; lean_object* v___x_2081_; uint8_t v___x_2082_; 
v___x_2080_ = lean_unsigned_to_nat(1u);
v___x_2081_ = lean_nat_add(v_closingNum_2063_, v___x_2080_);
lean_dec(v_closingNum_2063_);
v___x_2082_ = lean_nat_dec_eq(v___x_2081_, v_num_2062_);
if (v___x_2082_ == 0)
{
v_closingNum_2063_ = v___x_2081_;
v_a_2065_ = v_s_2072_;
goto _start;
}
else
{
lean_object* v___x_2084_; lean_object* v___x_2085_; 
lean_dec(v___x_2081_);
v___x_2084_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_2085_ = l_Lean_Parser_mkNodeToken(v___x_2084_, v_startPos_2061_, v___x_2082_, v_a_2064_, v_s_2072_);
return v___x_2085_;
}
}
}
else
{
lean_object* v___x_2086_; 
lean_dec_ref(v_a_2064_);
lean_dec(v_closingNum_2063_);
v___x_2086_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2061_, v_a_2065_);
return v___x_2086_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(lean_object* v_startPos_2087_, lean_object* v_num_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_){
_start:
{
lean_object* v_pos_2091_; lean_object* v_toInputContext_2092_; uint8_t v___x_2093_; 
v_pos_2091_ = lean_ctor_get(v_a_2090_, 2);
v_toInputContext_2092_ = lean_ctor_get(v_a_2089_, 0);
v___x_2093_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2092_, v_pos_2091_);
if (v___x_2093_ == 0)
{
lean_object* v_inputString_2094_; uint32_t v_curr_2095_; lean_object* v___x_2096_; lean_object* v_s_2097_; uint32_t v___x_2098_; uint8_t v___x_2099_; 
v_inputString_2094_ = lean_ctor_get(v_toInputContext_2092_, 0);
v_curr_2095_ = lean_string_utf8_get_fast(v_inputString_2094_, v_pos_2091_);
v___x_2096_ = lean_string_utf8_next_fast(v_inputString_2094_, v_pos_2091_);
v_s_2097_ = l_Lean_Parser_ParserState_setPos(v_a_2090_, v___x_2096_);
v___x_2098_ = 34;
v___x_2099_ = lean_uint32_dec_eq(v_curr_2095_, v___x_2098_);
if (v___x_2099_ == 0)
{
v_a_2090_ = v_s_2097_;
goto _start;
}
else
{
lean_object* v___x_2101_; uint8_t v___x_2102_; 
v___x_2101_ = lean_unsigned_to_nat(0u);
v___x_2102_ = lean_nat_dec_eq(v_num_2088_, v___x_2101_);
if (v___x_2102_ == 0)
{
lean_object* v___x_2103_; 
v___x_2103_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(v_startPos_2087_, v_num_2088_, v___x_2101_, v_a_2089_, v_s_2097_);
return v___x_2103_;
}
else
{
lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2104_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_2105_ = l_Lean_Parser_mkNodeToken(v___x_2104_, v_startPos_2087_, v___x_2102_, v_a_2089_, v_s_2097_);
return v___x_2105_;
}
}
}
else
{
lean_object* v___x_2106_; 
lean_dec_ref(v_a_2089_);
v___x_2106_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2087_, v_a_2090_);
return v___x_2106_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState___boxed(lean_object* v_startPos_2107_, lean_object* v_num_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_){
_start:
{
lean_object* v_res_2111_; 
v_res_2111_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2107_, v_num_2108_, v_a_2109_, v_a_2110_);
lean_dec(v_num_2108_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState___boxed(lean_object* v_startPos_2112_, lean_object* v_num_2113_, lean_object* v_closingNum_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_){
_start:
{
lean_object* v_res_2117_; 
v_res_2117_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(v_startPos_2112_, v_num_2113_, v_closingNum_2114_, v_a_2115_, v_a_2116_);
lean_dec(v_num_2113_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_initState(lean_object* v_startPos_2118_, lean_object* v_num_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_){
_start:
{
lean_object* v_pos_2122_; lean_object* v_toInputContext_2123_; uint8_t v___x_2124_; 
v_pos_2122_ = lean_ctor_get(v_a_2121_, 2);
v_toInputContext_2123_ = lean_ctor_get(v_a_2120_, 0);
v___x_2124_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2123_, v_pos_2122_);
if (v___x_2124_ == 0)
{
lean_object* v_inputString_2125_; uint32_t v_curr_2126_; lean_object* v___x_2127_; lean_object* v_s_2128_; uint32_t v___x_2129_; uint8_t v___x_2130_; 
v_inputString_2125_ = lean_ctor_get(v_toInputContext_2123_, 0);
v_curr_2126_ = lean_string_utf8_get_fast(v_inputString_2125_, v_pos_2122_);
v___x_2127_ = lean_string_utf8_next_fast(v_inputString_2125_, v_pos_2122_);
v_s_2128_ = l_Lean_Parser_ParserState_setPos(v_a_2121_, v___x_2127_);
v___x_2129_ = 35;
v___x_2130_ = lean_uint32_dec_eq(v_curr_2126_, v___x_2129_);
if (v___x_2130_ == 0)
{
uint32_t v___x_2131_; uint8_t v___x_2132_; 
v___x_2131_ = 34;
v___x_2132_ = lean_uint32_dec_eq(v_curr_2126_, v___x_2131_);
if (v___x_2132_ == 0)
{
lean_object* v___x_2133_; 
lean_dec_ref(v_a_2120_);
lean_dec(v_num_2119_);
v___x_2133_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2118_, v_s_2128_);
return v___x_2133_;
}
else
{
lean_object* v___x_2134_; 
v___x_2134_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2118_, v_num_2119_, v_a_2120_, v_s_2128_);
lean_dec(v_num_2119_);
return v___x_2134_;
}
}
else
{
lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2135_ = lean_unsigned_to_nat(1u);
v___x_2136_ = lean_nat_add(v_num_2119_, v___x_2135_);
lean_dec(v_num_2119_);
v_num_2119_ = v___x_2136_;
v_a_2121_ = v_s_2128_;
goto _start;
}
}
else
{
lean_object* v___x_2138_; 
lean_dec_ref(v_a_2120_);
lean_dec(v_num_2119_);
v___x_2138_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2118_, v_a_2121_);
return v___x_2138_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawStrLitFnAux(lean_object* v_startPos_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_){
_start:
{
lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2142_ = lean_unsigned_to_nat(0u);
v___x_2143_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_initState(v_startPos_2139_, v___x_2142_, v_a_2140_, v_a_2141_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeDigitsFn(lean_object* v_isDigit_2145_, lean_object* v_expecting_2146_, uint8_t v_needDigit_2147_, lean_object* v_c_2148_, lean_object* v_s_2149_){
_start:
{
lean_object* v_pos_2150_; lean_object* v_toInputContext_2151_; uint8_t v___x_2152_; 
v_pos_2150_ = lean_ctor_get(v_s_2149_, 2);
v_toInputContext_2151_ = lean_ctor_get(v_c_2148_, 0);
v___x_2152_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2151_, v_pos_2150_);
if (v___x_2152_ == 0)
{
lean_object* v_inputString_2153_; uint8_t v___x_2154_; uint32_t v_curr_2155_; uint32_t v___x_2156_; uint8_t v___x_2157_; 
v_inputString_2153_ = lean_ctor_get(v_toInputContext_2151_, 0);
v___x_2154_ = 1;
v_curr_2155_ = lean_string_utf8_get_fast(v_inputString_2153_, v_pos_2150_);
v___x_2156_ = 95;
v___x_2157_ = lean_uint32_dec_eq(v_curr_2155_, v___x_2156_);
if (v___x_2157_ == 0)
{
lean_object* v___x_2158_; lean_object* v___x_2159_; uint8_t v___x_2160_; 
v___x_2158_ = lean_box_uint32(v_curr_2155_);
lean_inc_ref(v_isDigit_2145_);
v___x_2159_ = lean_apply_1(v_isDigit_2145_, v___x_2158_);
v___x_2160_ = lean_unbox(v___x_2159_);
if (v___x_2160_ == 0)
{
lean_dec_ref(v_isDigit_2145_);
if (v_needDigit_2147_ == 0)
{
lean_dec_ref(v_expecting_2146_);
return v_s_2149_;
}
else
{
lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2161_ = ((lean_object*)(l_Lean_Parser_takeDigitsFn___closed__0));
v___x_2162_ = lean_box(0);
v___x_2163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2163_, 0, v_expecting_2146_);
lean_ctor_set(v___x_2163_, 1, v___x_2162_);
v___x_2164_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2149_, v___x_2161_, v___x_2163_, v___x_2154_);
return v___x_2164_;
}
}
else
{
lean_object* v___x_2165_; 
lean_inc(v_pos_2150_);
v___x_2165_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2149_, v_c_2148_, v_pos_2150_);
lean_dec(v_pos_2150_);
v_needDigit_2147_ = v___x_2157_;
v_s_2149_ = v___x_2165_;
goto _start;
}
}
else
{
lean_object* v___x_2167_; 
lean_inc(v_pos_2150_);
v___x_2167_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2149_, v_c_2148_, v_pos_2150_);
lean_dec(v_pos_2150_);
v_needDigit_2147_ = v___x_2154_;
v_s_2149_ = v___x_2167_;
goto _start;
}
}
else
{
lean_dec_ref(v_isDigit_2145_);
if (v_needDigit_2147_ == 0)
{
lean_dec_ref(v_expecting_2146_);
return v_s_2149_;
}
else
{
lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
v___x_2169_ = lean_box(0);
v___x_2170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2170_, 0, v_expecting_2146_);
lean_ctor_set(v___x_2170_, 1, v___x_2169_);
v___x_2171_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2149_, v___x_2170_);
return v___x_2171_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeDigitsFn___boxed(lean_object* v_isDigit_2172_, lean_object* v_expecting_2173_, lean_object* v_needDigit_2174_, lean_object* v_c_2175_, lean_object* v_s_2176_){
_start:
{
uint8_t v_needDigit_boxed_2177_; lean_object* v_res_2178_; 
v_needDigit_boxed_2177_ = lean_unbox(v_needDigit_2174_);
v_res_2178_ = l_Lean_Parser_takeDigitsFn(v_isDigit_2172_, v_expecting_2173_, v_needDigit_boxed_2177_, v_c_2175_, v_s_2176_);
lean_dec_ref(v_c_2175_);
return v_res_2178_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0(uint32_t v_c_2179_){
_start:
{
uint32_t v___x_2180_; uint8_t v___x_2181_; 
v___x_2180_ = 48;
v___x_2181_ = lean_uint32_dec_le(v___x_2180_, v_c_2179_);
if (v___x_2181_ == 0)
{
return v___x_2181_;
}
else
{
uint32_t v___x_2182_; uint8_t v___x_2183_; 
v___x_2182_ = 57;
v___x_2183_ = lean_uint32_dec_le(v_c_2179_, v___x_2182_);
return v___x_2183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0___boxed(lean_object* v_c_2184_){
_start:
{
uint32_t v_c_boxed_2185_; uint8_t v_res_2186_; lean_object* v_r_2187_; 
v_c_boxed_2185_ = lean_unbox_uint32(v_c_2184_);
lean_dec(v_c_2184_);
v_res_2186_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0(v_c_boxed_2185_);
v_r_2187_ = lean_box(v_res_2186_);
return v_r_2187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(lean_object* v_startPos_2192_, lean_object* v_c_2193_, lean_object* v_s_2194_, uint8_t v_hasBareDot_2195_){
_start:
{
lean_object* v_toInputContext_2196_; lean_object* v_pos_2197_; uint8_t v___x_2198_; 
v_toInputContext_2196_ = lean_ctor_get(v_c_2193_, 0);
v_pos_2197_ = lean_ctor_get(v_s_2194_, 2);
v___x_2198_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2196_, v_pos_2197_);
if (v___x_2198_ == 0)
{
lean_object* v_inputString_2199_; lean_object* v___f_2200_; uint8_t v___x_2201_; lean_object* v___y_2207_; lean_object* v___y_2217_; lean_object* v___y_2218_; uint32_t v_curr_2232_; uint32_t v___x_2244_; uint8_t v___x_2245_; 
v_inputString_2199_ = lean_ctor_get(v_toInputContext_2196_, 0);
v___f_2200_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2201_ = 1;
v_curr_2232_ = lean_string_utf8_get_fast(v_inputString_2199_, v_pos_2197_);
v___x_2244_ = 101;
v___x_2245_ = lean_uint32_dec_eq(v_curr_2232_, v___x_2244_);
if (v___x_2245_ == 0)
{
uint32_t v___x_2246_; uint8_t v___x_2247_; 
v___x_2246_ = 69;
v___x_2247_ = lean_uint32_dec_eq(v_curr_2232_, v___x_2246_);
if (v___x_2247_ == 0)
{
if (v_hasBareDot_2195_ == 0)
{
lean_dec(v_startPos_2192_);
return v_s_2194_;
}
else
{
uint32_t v___x_2248_; uint8_t v___x_2249_; 
v___x_2248_ = 65;
v___x_2249_ = lean_uint32_dec_le(v___x_2248_, v_curr_2232_);
if (v___x_2249_ == 0)
{
goto v___jp_2239_;
}
else
{
uint32_t v___x_2250_; uint8_t v___x_2251_; 
v___x_2250_ = 90;
v___x_2251_ = lean_uint32_dec_le(v_curr_2232_, v___x_2250_);
if (v___x_2251_ == 0)
{
goto v___jp_2239_;
}
else
{
goto v___jp_2227_;
}
}
}
}
else
{
lean_dec(v_startPos_2192_);
goto v___jp_2220_;
}
}
else
{
lean_dec(v_startPos_2192_);
goto v___jp_2220_;
}
v___jp_2202_:
{
lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
v___x_2203_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__1));
v___x_2204_ = lean_box(0);
v___x_2205_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2194_, v___x_2203_, v___x_2204_, v___x_2201_);
return v___x_2205_;
}
v___jp_2206_:
{
uint32_t v_curr_2208_; uint32_t v___x_2209_; uint8_t v___x_2210_; 
v_curr_2208_ = lean_string_utf8_get(v_inputString_2199_, v___y_2207_);
v___x_2209_ = 48;
v___x_2210_ = lean_uint32_dec_le(v___x_2209_, v_curr_2208_);
if (v___x_2210_ == 0)
{
lean_dec(v___y_2207_);
goto v___jp_2202_;
}
else
{
uint32_t v___x_2211_; uint8_t v___x_2212_; 
v___x_2211_ = 57;
v___x_2212_ = lean_uint32_dec_le(v_curr_2208_, v___x_2211_);
if (v___x_2212_ == 0)
{
lean_dec(v___y_2207_);
goto v___jp_2202_;
}
else
{
lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2213_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2214_ = l_Lean_Parser_ParserState_setPos(v_s_2194_, v___y_2207_);
v___x_2215_ = l_Lean_Parser_takeDigitsFn(v___f_2200_, v___x_2213_, v___x_2198_, v_c_2193_, v___x_2214_);
return v___x_2215_;
}
}
}
v___jp_2216_:
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_string_utf8_next(v___y_2218_, v___y_2217_);
lean_dec(v___y_2217_);
v___y_2207_ = v___x_2219_;
goto v___jp_2206_;
}
v___jp_2220_:
{
lean_object* v_i_2221_; uint32_t v___x_2222_; uint32_t v___x_2223_; uint8_t v___x_2224_; 
v_i_2221_ = lean_string_utf8_next(v_inputString_2199_, v_pos_2197_);
v___x_2222_ = lean_string_utf8_get(v_inputString_2199_, v_i_2221_);
v___x_2223_ = 45;
v___x_2224_ = lean_uint32_dec_eq(v___x_2222_, v___x_2223_);
if (v___x_2224_ == 0)
{
uint32_t v___x_2225_; uint8_t v___x_2226_; 
v___x_2225_ = 43;
v___x_2226_ = lean_uint32_dec_eq(v___x_2222_, v___x_2225_);
if (v___x_2226_ == 0)
{
v___y_2207_ = v_i_2221_;
goto v___jp_2206_;
}
else
{
v___y_2217_ = v_i_2221_;
v___y_2218_ = v_inputString_2199_;
goto v___jp_2216_;
}
}
else
{
v___y_2217_ = v_i_2221_;
v___y_2218_ = v_inputString_2199_;
goto v___jp_2216_;
}
}
v___jp_2227_:
{
lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2228_ = l_Lean_Parser_ParserState_setPos(v_s_2194_, v_startPos_2192_);
v___x_2229_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__3));
v___x_2230_ = lean_box(0);
v___x_2231_ = l_Lean_Parser_ParserState_mkUnexpectedError(v___x_2228_, v___x_2229_, v___x_2230_, v___x_2201_);
return v___x_2231_;
}
v___jp_2233_:
{
uint32_t v___x_2234_; uint8_t v___x_2235_; 
v___x_2234_ = 95;
v___x_2235_ = lean_uint32_dec_eq(v_curr_2232_, v___x_2234_);
if (v___x_2235_ == 0)
{
uint8_t v___x_2236_; 
v___x_2236_ = l_Lean_isLetterLike(v_curr_2232_);
if (v___x_2236_ == 0)
{
uint32_t v___x_2237_; uint8_t v___x_2238_; 
v___x_2237_ = l_Lean_idBeginEscape;
v___x_2238_ = lean_uint32_dec_eq(v_curr_2232_, v___x_2237_);
if (v___x_2238_ == 0)
{
lean_dec(v_startPos_2192_);
return v_s_2194_;
}
else
{
goto v___jp_2227_;
}
}
else
{
goto v___jp_2227_;
}
}
else
{
goto v___jp_2227_;
}
}
v___jp_2239_:
{
uint32_t v___x_2240_; uint8_t v___x_2241_; 
v___x_2240_ = 97;
v___x_2241_ = lean_uint32_dec_le(v___x_2240_, v_curr_2232_);
if (v___x_2241_ == 0)
{
goto v___jp_2233_;
}
else
{
uint32_t v___x_2242_; uint8_t v___x_2243_; 
v___x_2242_ = 122;
v___x_2243_ = lean_uint32_dec_le(v_curr_2232_, v___x_2242_);
if (v___x_2243_ == 0)
{
goto v___jp_2233_;
}
else
{
goto v___jp_2227_;
}
}
}
}
else
{
lean_dec(v_startPos_2192_);
return v_s_2194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___boxed(lean_object* v_startPos_2252_, lean_object* v_c_2253_, lean_object* v_s_2254_, lean_object* v_hasBareDot_2255_){
_start:
{
uint8_t v_hasBareDot_boxed_2256_; lean_object* v_res_2257_; 
v_hasBareDot_boxed_2256_ = lean_unbox(v_hasBareDot_2255_);
v_res_2257_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(v_startPos_2252_, v_c_2253_, v_s_2254_, v_hasBareDot_boxed_2256_);
lean_dec_ref(v_c_2253_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(lean_object* v_c_2258_, lean_object* v_s_2259_){
_start:
{
lean_object* v_toInputContext_2260_; lean_object* v_pos_2261_; lean_object* v_inputString_2262_; uint32_t v_curr_2263_; uint32_t v___x_2264_; uint8_t v___x_2265_; 
v_toInputContext_2260_ = lean_ctor_get(v_c_2258_, 0);
v_pos_2261_ = lean_ctor_get(v_s_2259_, 2);
v_inputString_2262_ = lean_ctor_get(v_toInputContext_2260_, 0);
v_curr_2263_ = lean_string_utf8_get(v_inputString_2262_, v_pos_2261_);
v___x_2264_ = 46;
v___x_2265_ = lean_uint32_dec_eq(v_curr_2263_, v___x_2264_);
if (v___x_2265_ == 0)
{
lean_object* v___x_2266_; lean_object* v___x_2267_; 
v___x_2266_ = lean_box(v___x_2265_);
v___x_2267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2267_, 0, v_s_2259_);
lean_ctor_set(v___x_2267_, 1, v___x_2266_);
return v___x_2267_;
}
else
{
lean_object* v_i_2268_; uint32_t v_curr_2273_; uint32_t v___x_2274_; uint8_t v___x_2275_; 
v_i_2268_ = lean_string_utf8_next(v_inputString_2262_, v_pos_2261_);
v_curr_2273_ = lean_string_utf8_get(v_inputString_2262_, v_i_2268_);
v___x_2274_ = 48;
v___x_2275_ = lean_uint32_dec_le(v___x_2274_, v_curr_2273_);
if (v___x_2275_ == 0)
{
goto v___jp_2269_;
}
else
{
uint32_t v___x_2276_; uint8_t v___x_2277_; 
v___x_2276_ = 57;
v___x_2277_ = lean_uint32_dec_le(v_curr_2273_, v___x_2276_);
if (v___x_2277_ == 0)
{
goto v___jp_2269_;
}
else
{
lean_object* v___f_2278_; lean_object* v___x_2279_; uint8_t v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
v___f_2278_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2279_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2280_ = 0;
v___x_2281_ = l_Lean_Parser_ParserState_setPos(v_s_2259_, v_i_2268_);
v___x_2282_ = l_Lean_Parser_takeDigitsFn(v___f_2278_, v___x_2279_, v___x_2280_, v_c_2258_, v___x_2281_);
v___x_2283_ = lean_box(v___x_2280_);
v___x_2284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2282_);
lean_ctor_set(v___x_2284_, 1, v___x_2283_);
return v___x_2284_;
}
}
v___jp_2269_:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2270_ = l_Lean_Parser_ParserState_setPos(v_s_2259_, v_i_2268_);
v___x_2271_ = lean_box(v___x_2265_);
v___x_2272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2272_, 0, v___x_2270_);
lean_ctor_set(v___x_2272_, 1, v___x_2271_);
return v___x_2272_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot___boxed(lean_object* v_c_2285_, lean_object* v_s_2286_){
_start:
{
lean_object* v_res_2287_; 
v_res_2287_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(v_c_2285_, v_s_2286_);
lean_dec_ref(v_c_2285_);
return v_res_2287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(lean_object* v_startPos_2291_, uint8_t v_includeWhitespace_2292_, lean_object* v_c_2293_, lean_object* v_s_2294_){
_start:
{
lean_object* v___x_2295_; lean_object* v_fst_2296_; lean_object* v_snd_2297_; uint8_t v___x_2298_; lean_object* v_s_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2295_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(v_c_2293_, v_s_2294_);
v_fst_2296_ = lean_ctor_get(v___x_2295_, 0);
lean_inc(v_fst_2296_);
v_snd_2297_ = lean_ctor_get(v___x_2295_, 1);
lean_inc(v_snd_2297_);
lean_dec_ref(v___x_2295_);
v___x_2298_ = lean_unbox(v_snd_2297_);
lean_dec(v_snd_2297_);
lean_inc(v_startPos_2291_);
v_s_2299_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(v_startPos_2291_, v_c_2293_, v_fst_2296_, v___x_2298_);
v___x_2300_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1));
v___x_2301_ = l_Lean_Parser_mkNodeToken(v___x_2300_, v_startPos_2291_, v_includeWhitespace_2292_, v_c_2293_, v_s_2299_);
return v___x_2301_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___boxed(lean_object* v_startPos_2302_, lean_object* v_includeWhitespace_2303_, lean_object* v_c_2304_, lean_object* v_s_2305_){
_start:
{
uint8_t v_includeWhitespace_boxed_2306_; lean_object* v_res_2307_; 
v_includeWhitespace_boxed_2306_ = lean_unbox(v_includeWhitespace_2303_);
v_res_2307_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2302_, v_includeWhitespace_boxed_2306_, v_c_2304_, v_s_2305_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_decimalNumberFn(lean_object* v_startPos_2311_, uint8_t v_includeWhitespace_2312_, lean_object* v_c_2313_, lean_object* v_s_2314_){
_start:
{
lean_object* v___f_2315_; lean_object* v___x_2316_; uint8_t v___x_2317_; lean_object* v_s_2318_; lean_object* v_pos_2319_; lean_object* v_toInputContext_2320_; uint8_t v___x_2321_; 
v___f_2315_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2316_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2317_ = 0;
v_s_2318_ = l_Lean_Parser_takeDigitsFn(v___f_2315_, v___x_2316_, v___x_2317_, v_c_2313_, v_s_2314_);
v_pos_2319_ = lean_ctor_get(v_s_2318_, 2);
v_toInputContext_2320_ = lean_ctor_get(v_c_2313_, 0);
v___x_2321_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2320_, v_pos_2319_);
if (v___x_2321_ == 0)
{
lean_object* v_inputString_2322_; uint32_t v_curr_2323_; lean_object* v_j_2336_; uint8_t v___x_2337_; 
v_inputString_2322_ = lean_ctor_get(v_toInputContext_2320_, 0);
v_curr_2323_ = lean_string_utf8_get_fast(v_inputString_2322_, v_pos_2319_);
v_j_2336_ = lean_string_utf8_next(v_inputString_2322_, v_pos_2319_);
v___x_2337_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2320_, v_j_2336_);
if (v___x_2337_ == 0)
{
uint32_t v___x_2338_; uint8_t v___x_2339_; 
v___x_2338_ = 46;
v___x_2339_ = lean_uint32_dec_eq(v_curr_2323_, v___x_2338_);
if (v___x_2339_ == 0)
{
lean_dec(v_j_2336_);
goto v___jp_2324_;
}
else
{
uint32_t v___x_2340_; uint8_t v___x_2341_; 
v___x_2340_ = lean_string_utf8_get_fast(v_inputString_2322_, v_j_2336_);
lean_dec(v_j_2336_);
v___x_2341_ = lean_uint32_dec_eq(v___x_2340_, v___x_2338_);
if (v___x_2341_ == 0)
{
goto v___jp_2324_;
}
else
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2342_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2343_ = l_Lean_Parser_mkNodeToken(v___x_2342_, v_startPos_2311_, v_includeWhitespace_2312_, v_c_2313_, v_s_2318_);
return v___x_2343_;
}
}
}
else
{
lean_dec(v_j_2336_);
goto v___jp_2324_;
}
v___jp_2324_:
{
uint32_t v___x_2325_; uint8_t v___x_2326_; 
v___x_2325_ = 46;
v___x_2326_ = lean_uint32_dec_eq(v_curr_2323_, v___x_2325_);
if (v___x_2326_ == 0)
{
uint32_t v___x_2327_; uint8_t v___x_2328_; 
v___x_2327_ = 101;
v___x_2328_ = lean_uint32_dec_eq(v_curr_2323_, v___x_2327_);
if (v___x_2328_ == 0)
{
uint32_t v___x_2329_; uint8_t v___x_2330_; 
v___x_2329_ = 69;
v___x_2330_ = lean_uint32_dec_eq(v_curr_2323_, v___x_2329_);
if (v___x_2330_ == 0)
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2331_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2332_ = l_Lean_Parser_mkNodeToken(v___x_2331_, v_startPos_2311_, v_includeWhitespace_2312_, v_c_2313_, v_s_2318_);
return v___x_2332_;
}
else
{
lean_object* v___x_2333_; 
v___x_2333_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2311_, v_includeWhitespace_2312_, v_c_2313_, v_s_2318_);
return v___x_2333_;
}
}
else
{
lean_object* v___x_2334_; 
v___x_2334_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2311_, v_includeWhitespace_2312_, v_c_2313_, v_s_2318_);
return v___x_2334_;
}
}
else
{
lean_object* v___x_2335_; 
v___x_2335_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2311_, v_includeWhitespace_2312_, v_c_2313_, v_s_2318_);
return v___x_2335_;
}
}
}
else
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
v___x_2344_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2345_ = l_Lean_Parser_mkNodeToken(v___x_2344_, v_startPos_2311_, v___x_2321_, v_c_2313_, v_s_2318_);
return v___x_2345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_decimalNumberFn___boxed(lean_object* v_startPos_2346_, lean_object* v_includeWhitespace_2347_, lean_object* v_c_2348_, lean_object* v_s_2349_){
_start:
{
uint8_t v_includeWhitespace_boxed_2350_; lean_object* v_res_2351_; 
v_includeWhitespace_boxed_2350_ = lean_unbox(v_includeWhitespace_2347_);
v_res_2351_ = l_Lean_Parser_decimalNumberFn(v_startPos_2346_, v_includeWhitespace_boxed_2350_, v_c_2348_, v_s_2349_);
return v_res_2351_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_binNumberFn___lam__0(uint32_t v_c_2352_){
_start:
{
uint32_t v___x_2353_; uint8_t v___x_2354_; 
v___x_2353_ = 48;
v___x_2354_ = lean_uint32_dec_eq(v_c_2352_, v___x_2353_);
if (v___x_2354_ == 0)
{
uint32_t v___x_2355_; uint8_t v___x_2356_; 
v___x_2355_ = 49;
v___x_2356_ = lean_uint32_dec_eq(v_c_2352_, v___x_2355_);
return v___x_2356_;
}
else
{
return v___x_2354_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn___lam__0___boxed(lean_object* v_c_2357_){
_start:
{
uint32_t v_c_boxed_2358_; uint8_t v_res_2359_; lean_object* v_r_2360_; 
v_c_boxed_2358_ = lean_unbox_uint32(v_c_2357_);
lean_dec(v_c_2357_);
v_res_2359_ = l_Lean_Parser_binNumberFn___lam__0(v_c_boxed_2358_);
v_r_2360_ = lean_box(v_res_2359_);
return v_r_2360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn(lean_object* v_startPos_2363_, uint8_t v_includeWhitespace_2364_, lean_object* v_c_2365_, lean_object* v_s_2366_){
_start:
{
lean_object* v___f_2367_; lean_object* v___x_2368_; uint8_t v___x_2369_; lean_object* v_s_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; 
v___f_2367_ = ((lean_object*)(l_Lean_Parser_binNumberFn___closed__0));
v___x_2368_ = ((lean_object*)(l_Lean_Parser_binNumberFn___closed__1));
v___x_2369_ = 1;
v_s_2370_ = l_Lean_Parser_takeDigitsFn(v___f_2367_, v___x_2368_, v___x_2369_, v_c_2365_, v_s_2366_);
v___x_2371_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2372_ = l_Lean_Parser_mkNodeToken(v___x_2371_, v_startPos_2363_, v_includeWhitespace_2364_, v_c_2365_, v_s_2370_);
return v___x_2372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn___boxed(lean_object* v_startPos_2373_, lean_object* v_includeWhitespace_2374_, lean_object* v_c_2375_, lean_object* v_s_2376_){
_start:
{
uint8_t v_includeWhitespace_boxed_2377_; lean_object* v_res_2378_; 
v_includeWhitespace_boxed_2377_ = lean_unbox(v_includeWhitespace_2374_);
v_res_2378_ = l_Lean_Parser_binNumberFn(v_startPos_2373_, v_includeWhitespace_boxed_2377_, v_c_2375_, v_s_2376_);
return v_res_2378_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_octalNumberFn___lam__0(uint32_t v_c_2379_){
_start:
{
uint32_t v___x_2380_; uint8_t v___x_2381_; 
v___x_2380_ = 48;
v___x_2381_ = lean_uint32_dec_le(v___x_2380_, v_c_2379_);
if (v___x_2381_ == 0)
{
return v___x_2381_;
}
else
{
uint32_t v___x_2382_; uint8_t v___x_2383_; 
v___x_2382_ = 55;
v___x_2383_ = lean_uint32_dec_le(v_c_2379_, v___x_2382_);
return v___x_2383_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn___lam__0___boxed(lean_object* v_c_2384_){
_start:
{
uint32_t v_c_boxed_2385_; uint8_t v_res_2386_; lean_object* v_r_2387_; 
v_c_boxed_2385_ = lean_unbox_uint32(v_c_2384_);
lean_dec(v_c_2384_);
v_res_2386_ = l_Lean_Parser_octalNumberFn___lam__0(v_c_boxed_2385_);
v_r_2387_ = lean_box(v_res_2386_);
return v_r_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn(lean_object* v_startPos_2390_, uint8_t v_includeWhitespace_2391_, lean_object* v_c_2392_, lean_object* v_s_2393_){
_start:
{
lean_object* v___f_2394_; lean_object* v___x_2395_; uint8_t v___x_2396_; lean_object* v_s_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___f_2394_ = ((lean_object*)(l_Lean_Parser_octalNumberFn___closed__0));
v___x_2395_ = ((lean_object*)(l_Lean_Parser_octalNumberFn___closed__1));
v___x_2396_ = 1;
v_s_2397_ = l_Lean_Parser_takeDigitsFn(v___f_2394_, v___x_2395_, v___x_2396_, v_c_2392_, v_s_2393_);
v___x_2398_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2399_ = l_Lean_Parser_mkNodeToken(v___x_2398_, v_startPos_2390_, v_includeWhitespace_2391_, v_c_2392_, v_s_2397_);
return v___x_2399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn___boxed(lean_object* v_startPos_2400_, lean_object* v_includeWhitespace_2401_, lean_object* v_c_2402_, lean_object* v_s_2403_){
_start:
{
uint8_t v_includeWhitespace_boxed_2404_; lean_object* v_res_2405_; 
v_includeWhitespace_boxed_2404_ = lean_unbox(v_includeWhitespace_2401_);
v_res_2405_ = l_Lean_Parser_octalNumberFn(v_startPos_2400_, v_includeWhitespace_boxed_2404_, v_c_2402_, v_s_2403_);
return v_res_2405_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit(uint32_t v_c_2406_){
_start:
{
uint32_t v___x_2417_; uint8_t v___x_2418_; 
v___x_2417_ = 48;
v___x_2418_ = lean_uint32_dec_le(v___x_2417_, v_c_2406_);
if (v___x_2418_ == 0)
{
goto v___jp_2412_;
}
else
{
uint32_t v___x_2419_; uint8_t v___x_2420_; 
v___x_2419_ = 57;
v___x_2420_ = lean_uint32_dec_le(v_c_2406_, v___x_2419_);
if (v___x_2420_ == 0)
{
goto v___jp_2412_;
}
else
{
return v___x_2420_;
}
}
v___jp_2407_:
{
uint32_t v___x_2408_; uint8_t v___x_2409_; 
v___x_2408_ = 65;
v___x_2409_ = lean_uint32_dec_le(v___x_2408_, v_c_2406_);
if (v___x_2409_ == 0)
{
return v___x_2409_;
}
else
{
uint32_t v___x_2410_; uint8_t v___x_2411_; 
v___x_2410_ = 70;
v___x_2411_ = lean_uint32_dec_le(v_c_2406_, v___x_2410_);
return v___x_2411_;
}
}
v___jp_2412_:
{
uint32_t v___x_2413_; uint8_t v___x_2414_; 
v___x_2413_ = 97;
v___x_2414_ = lean_uint32_dec_le(v___x_2413_, v_c_2406_);
if (v___x_2414_ == 0)
{
goto v___jp_2407_;
}
else
{
uint32_t v___x_2415_; uint8_t v___x_2416_; 
v___x_2415_ = 102;
v___x_2416_ = lean_uint32_dec_le(v_c_2406_, v___x_2415_);
if (v___x_2416_ == 0)
{
goto v___jp_2407_;
}
else
{
return v___x_2416_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit___boxed(lean_object* v_c_2421_){
_start:
{
uint32_t v_c_boxed_2422_; uint8_t v_res_2423_; lean_object* v_r_2424_; 
v_c_boxed_2422_ = lean_unbox_uint32(v_c_2421_);
lean_dec(v_c_2421_);
v_res_2423_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit(v_c_boxed_2422_);
v_r_2424_ = lean_box(v_res_2423_);
return v_r_2424_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_hexNumberFn___lam__0(uint32_t v___y_2425_){
_start:
{
uint32_t v___x_2436_; uint8_t v___x_2437_; 
v___x_2436_ = 48;
v___x_2437_ = lean_uint32_dec_le(v___x_2436_, v___y_2425_);
if (v___x_2437_ == 0)
{
goto v___jp_2431_;
}
else
{
uint32_t v___x_2438_; uint8_t v___x_2439_; 
v___x_2438_ = 57;
v___x_2439_ = lean_uint32_dec_le(v___y_2425_, v___x_2438_);
if (v___x_2439_ == 0)
{
goto v___jp_2431_;
}
else
{
return v___x_2439_;
}
}
v___jp_2426_:
{
uint32_t v___x_2427_; uint8_t v___x_2428_; 
v___x_2427_ = 65;
v___x_2428_ = lean_uint32_dec_le(v___x_2427_, v___y_2425_);
if (v___x_2428_ == 0)
{
return v___x_2428_;
}
else
{
uint32_t v___x_2429_; uint8_t v___x_2430_; 
v___x_2429_ = 70;
v___x_2430_ = lean_uint32_dec_le(v___y_2425_, v___x_2429_);
return v___x_2430_;
}
}
v___jp_2431_:
{
uint32_t v___x_2432_; uint8_t v___x_2433_; 
v___x_2432_ = 97;
v___x_2433_ = lean_uint32_dec_le(v___x_2432_, v___y_2425_);
if (v___x_2433_ == 0)
{
goto v___jp_2426_;
}
else
{
uint32_t v___x_2434_; uint8_t v___x_2435_; 
v___x_2434_ = 102;
v___x_2435_ = lean_uint32_dec_le(v___y_2425_, v___x_2434_);
if (v___x_2435_ == 0)
{
goto v___jp_2426_;
}
else
{
return v___x_2435_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn___lam__0___boxed(lean_object* v___y_2440_){
_start:
{
uint32_t v___y_110__boxed_2441_; uint8_t v_res_2442_; lean_object* v_r_2443_; 
v___y_110__boxed_2441_ = lean_unbox_uint32(v___y_2440_);
lean_dec(v___y_2440_);
v_res_2442_ = l_Lean_Parser_hexNumberFn___lam__0(v___y_110__boxed_2441_);
v_r_2443_ = lean_box(v_res_2442_);
return v_r_2443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn(lean_object* v_startPos_2446_, uint8_t v_includeWhitespace_2447_, lean_object* v_kind_2448_, lean_object* v_c_2449_, lean_object* v_s_2450_){
_start:
{
lean_object* v___f_2451_; lean_object* v___x_2452_; uint8_t v___x_2453_; lean_object* v_s_2454_; lean_object* v___x_2455_; 
v___f_2451_ = ((lean_object*)(l_Lean_Parser_hexNumberFn___closed__0));
v___x_2452_ = ((lean_object*)(l_Lean_Parser_hexNumberFn___closed__1));
v___x_2453_ = 1;
v_s_2454_ = l_Lean_Parser_takeDigitsFn(v___f_2451_, v___x_2452_, v___x_2453_, v_c_2449_, v_s_2450_);
v___x_2455_ = l_Lean_Parser_mkNodeToken(v_kind_2448_, v_startPos_2446_, v_includeWhitespace_2447_, v_c_2449_, v_s_2454_);
return v___x_2455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn___boxed(lean_object* v_startPos_2456_, lean_object* v_includeWhitespace_2457_, lean_object* v_kind_2458_, lean_object* v_c_2459_, lean_object* v_s_2460_){
_start:
{
uint8_t v_includeWhitespace_boxed_2461_; lean_object* v_res_2462_; 
v_includeWhitespace_boxed_2461_ = lean_unbox(v_includeWhitespace_2457_);
v_res_2462_ = l_Lean_Parser_hexNumberFn(v_startPos_2456_, v_includeWhitespace_boxed_2461_, v_kind_2458_, v_c_2459_, v_s_2460_);
return v_res_2462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numberFnAux(uint8_t v_includeWhitespace_2464_, lean_object* v_c_2465_, lean_object* v_s_2466_){
_start:
{
lean_object* v_pos_2470_; lean_object* v_toInputContext_2471_; uint8_t v___x_2472_; 
v_pos_2470_ = lean_ctor_get(v_s_2466_, 2);
v_toInputContext_2471_ = lean_ctor_get(v_c_2465_, 0);
v___x_2472_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2471_, v_pos_2470_);
if (v___x_2472_ == 0)
{
lean_object* v_inputString_2473_; uint32_t v_curr_2474_; uint32_t v___x_2475_; uint8_t v___x_2476_; 
v_inputString_2473_ = lean_ctor_get(v_toInputContext_2471_, 0);
v_curr_2474_ = lean_string_utf8_get_fast(v_inputString_2473_, v_pos_2470_);
v___x_2475_ = 48;
v___x_2476_ = lean_uint32_dec_eq(v_curr_2474_, v___x_2475_);
if (v___x_2476_ == 0)
{
uint8_t v___x_2477_; 
v___x_2477_ = lean_uint32_dec_le(v___x_2475_, v_curr_2474_);
if (v___x_2477_ == 0)
{
lean_dec_ref(v_c_2465_);
goto v___jp_2467_;
}
else
{
uint32_t v___x_2478_; uint8_t v___x_2479_; 
v___x_2478_ = 57;
v___x_2479_ = lean_uint32_dec_le(v_curr_2474_, v___x_2478_);
if (v___x_2479_ == 0)
{
lean_dec_ref(v_c_2465_);
goto v___jp_2467_;
}
else
{
lean_object* v___x_2480_; lean_object* v___x_2481_; 
lean_inc(v_pos_2470_);
v___x_2480_ = l_Lean_Parser_ParserState_next(v_s_2466_, v_c_2465_, v_pos_2470_);
v___x_2481_ = l_Lean_Parser_decimalNumberFn(v_pos_2470_, v_includeWhitespace_2464_, v_c_2465_, v___x_2480_);
return v___x_2481_;
}
}
}
else
{
lean_object* v_i_2482_; uint32_t v_curr_2493_; uint32_t v___x_2494_; uint8_t v___x_2495_; 
lean_inc(v_pos_2470_);
v_i_2482_ = lean_string_utf8_next_fast(v_inputString_2473_, v_pos_2470_);
v_curr_2493_ = lean_string_utf8_get(v_inputString_2473_, v_i_2482_);
v___x_2494_ = 98;
v___x_2495_ = lean_uint32_dec_eq(v_curr_2493_, v___x_2494_);
if (v___x_2495_ == 0)
{
uint32_t v___x_2496_; uint8_t v___x_2497_; 
v___x_2496_ = 66;
v___x_2497_ = lean_uint32_dec_eq(v_curr_2493_, v___x_2496_);
if (v___x_2497_ == 0)
{
uint32_t v___x_2498_; uint8_t v___x_2499_; 
v___x_2498_ = 111;
v___x_2499_ = lean_uint32_dec_eq(v_curr_2493_, v___x_2498_);
if (v___x_2499_ == 0)
{
uint32_t v___x_2500_; uint8_t v___x_2501_; 
v___x_2500_ = 79;
v___x_2501_ = lean_uint32_dec_eq(v_curr_2493_, v___x_2500_);
if (v___x_2501_ == 0)
{
uint32_t v___x_2502_; uint8_t v___x_2503_; 
v___x_2502_ = 120;
v___x_2503_ = lean_uint32_dec_eq(v_curr_2493_, v___x_2502_);
if (v___x_2503_ == 0)
{
uint32_t v___x_2504_; uint8_t v___x_2505_; 
v___x_2504_ = 88;
v___x_2505_ = lean_uint32_dec_eq(v_curr_2493_, v___x_2504_);
if (v___x_2505_ == 0)
{
lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2506_ = l_Lean_Parser_ParserState_setPos(v_s_2466_, v_i_2482_);
v___x_2507_ = l_Lean_Parser_decimalNumberFn(v_pos_2470_, v_includeWhitespace_2464_, v_c_2465_, v___x_2506_);
return v___x_2507_;
}
else
{
goto v___jp_2483_;
}
}
else
{
goto v___jp_2483_;
}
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
goto v___jp_2490_;
}
}
else
{
goto v___jp_2490_;
}
v___jp_2483_:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2484_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2485_ = l_Lean_Parser_ParserState_next(v_s_2466_, v_c_2465_, v_i_2482_);
v___x_2486_ = l_Lean_Parser_hexNumberFn(v_pos_2470_, v_includeWhitespace_2464_, v___x_2484_, v_c_2465_, v___x_2485_);
return v___x_2486_;
}
v___jp_2487_:
{
lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2488_ = l_Lean_Parser_ParserState_next(v_s_2466_, v_c_2465_, v_i_2482_);
v___x_2489_ = l_Lean_Parser_octalNumberFn(v_pos_2470_, v_includeWhitespace_2464_, v_c_2465_, v___x_2488_);
return v___x_2489_;
}
v___jp_2490_:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2491_ = l_Lean_Parser_ParserState_next(v_s_2466_, v_c_2465_, v_i_2482_);
v___x_2492_ = l_Lean_Parser_binNumberFn(v_pos_2470_, v_includeWhitespace_2464_, v_c_2465_, v___x_2491_);
return v___x_2492_;
}
}
}
else
{
lean_object* v___x_2508_; lean_object* v___x_2509_; 
lean_dec_ref(v_c_2465_);
v___x_2508_ = lean_box(0);
v___x_2509_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2466_, v___x_2508_);
return v___x_2509_;
}
v___jp_2467_:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; 
v___x_2468_ = ((lean_object*)(l_Lean_Parser_numberFnAux___closed__0));
v___x_2469_ = l_Lean_Parser_ParserState_mkError(v_s_2466_, v___x_2468_);
return v___x_2469_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numberFnAux___boxed(lean_object* v_includeWhitespace_2510_, lean_object* v_c_2511_, lean_object* v_s_2512_){
_start:
{
uint8_t v_includeWhitespace_boxed_2513_; lean_object* v_res_2514_; 
v_includeWhitespace_boxed_2513_ = lean_unbox(v_includeWhitespace_2510_);
v_res_2514_ = l_Lean_Parser_numberFnAux(v_includeWhitespace_boxed_2513_, v_c_2511_, v_s_2512_);
return v_res_2514_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isIdCont(lean_object* v_c_2515_, lean_object* v_s_2516_){
_start:
{
lean_object* v_toInputContext_2517_; lean_object* v_pos_2518_; lean_object* v_inputString_2519_; uint32_t v_curr_2520_; uint32_t v___x_2521_; uint8_t v___x_2522_; 
v_toInputContext_2517_ = lean_ctor_get(v_c_2515_, 0);
v_pos_2518_ = lean_ctor_get(v_s_2516_, 2);
v_inputString_2519_ = lean_ctor_get(v_toInputContext_2517_, 0);
v_curr_2520_ = lean_string_utf8_get(v_inputString_2519_, v_pos_2518_);
v___x_2521_ = 46;
v___x_2522_ = lean_uint32_dec_eq(v_curr_2520_, v___x_2521_);
if (v___x_2522_ == 0)
{
return v___x_2522_;
}
else
{
lean_object* v_i_2523_; uint8_t v___x_2524_; 
v_i_2523_ = lean_string_utf8_next(v_inputString_2519_, v_pos_2518_);
v___x_2524_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2517_, v_i_2523_);
if (v___x_2524_ == 0)
{
uint32_t v_curr_2525_; uint32_t v___x_2537_; uint8_t v___x_2538_; 
v_curr_2525_ = lean_string_utf8_get(v_inputString_2519_, v_i_2523_);
lean_dec(v_i_2523_);
v___x_2537_ = 65;
v___x_2538_ = lean_uint32_dec_le(v___x_2537_, v_curr_2525_);
if (v___x_2538_ == 0)
{
goto v___jp_2532_;
}
else
{
uint32_t v___x_2539_; uint8_t v___x_2540_; 
v___x_2539_ = 90;
v___x_2540_ = lean_uint32_dec_le(v_curr_2525_, v___x_2539_);
if (v___x_2540_ == 0)
{
goto v___jp_2532_;
}
else
{
return v___x_2522_;
}
}
v___jp_2526_:
{
uint32_t v___x_2527_; uint8_t v___x_2528_; 
v___x_2527_ = 95;
v___x_2528_ = lean_uint32_dec_eq(v_curr_2525_, v___x_2527_);
if (v___x_2528_ == 0)
{
uint8_t v___x_2529_; 
v___x_2529_ = l_Lean_isLetterLike(v_curr_2525_);
if (v___x_2529_ == 0)
{
uint32_t v___x_2530_; uint8_t v___x_2531_; 
v___x_2530_ = l_Lean_idBeginEscape;
v___x_2531_ = lean_uint32_dec_eq(v_curr_2525_, v___x_2530_);
return v___x_2531_;
}
else
{
return v___x_2522_;
}
}
else
{
return v___x_2522_;
}
}
v___jp_2532_:
{
uint32_t v___x_2533_; uint8_t v___x_2534_; 
v___x_2533_ = 97;
v___x_2534_ = lean_uint32_dec_le(v___x_2533_, v_curr_2525_);
if (v___x_2534_ == 0)
{
goto v___jp_2526_;
}
else
{
uint32_t v___x_2535_; uint8_t v___x_2536_; 
v___x_2535_ = 122;
v___x_2536_ = lean_uint32_dec_le(v_curr_2525_, v___x_2535_);
if (v___x_2536_ == 0)
{
goto v___jp_2526_;
}
else
{
return v___x_2522_;
}
}
}
}
else
{
uint8_t v___x_2541_; 
lean_dec(v_i_2523_);
v___x_2541_ = 0;
return v___x_2541_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isIdCont___boxed(lean_object* v_c_2542_, lean_object* v_s_2543_){
_start:
{
uint8_t v_res_2544_; lean_object* v_r_2545_; 
v_res_2544_ = l_Lean_Parser_isIdCont(v_c_2542_, v_s_2543_);
lean_dec_ref(v_s_2543_);
lean_dec_ref(v_c_2542_);
v_r_2545_ = lean_box(v_res_2544_);
return v_r_2545_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(lean_object* v_idStartPos_2546_, lean_object* v_idStopPos_2547_, lean_object* v_tk_2548_){
_start:
{
if (!lean_is_scalar(v_tk_2548_))
{
lean_object* v_val_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; uint8_t v___x_2553_; 
v_val_2550_ = lean_ctor_get(v_tk_2548_, 0);
v___x_2551_ = lean_nat_sub(v_idStopPos_2547_, v_idStartPos_2546_);
v___x_2552_ = lean_string_utf8_byte_size(v_val_2550_);
v___x_2553_ = lean_nat_dec_le(v___x_2551_, v___x_2552_);
lean_dec(v___x_2551_);
return v___x_2553_;
}
else
{
uint8_t v___x_2549_; 
v___x_2549_ = 0;
return v___x_2549_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isToken___boxed(lean_object* v_idStartPos_2554_, lean_object* v_idStopPos_2555_, lean_object* v_tk_2556_){
_start:
{
uint8_t v_res_2557_; lean_object* v_r_2558_; 
v_res_2557_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(v_idStartPos_2554_, v_idStopPos_2555_, v_tk_2556_);
lean_dec(v_tk_2556_);
lean_dec(v_idStopPos_2555_);
lean_dec(v_idStartPos_2554_);
v_r_2558_ = lean_box(v_res_2557_);
return v_r_2558_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(lean_object* v_a_2559_, lean_object* v_as_2560_, size_t v_i_2561_, size_t v_stop_2562_){
_start:
{
uint8_t v___x_2563_; 
v___x_2563_ = lean_usize_dec_eq(v_i_2561_, v_stop_2562_);
if (v___x_2563_ == 0)
{
lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___x_2564_ = lean_array_uget_borrowed(v_as_2560_, v_i_2561_);
v___x_2565_ = lean_string_dec_eq(v_a_2559_, v___x_2564_);
if (v___x_2565_ == 0)
{
size_t v___x_2566_; size_t v___x_2567_; 
v___x_2566_ = ((size_t)1ULL);
v___x_2567_ = lean_usize_add(v_i_2561_, v___x_2566_);
v_i_2561_ = v___x_2567_;
goto _start;
}
else
{
return v___x_2565_;
}
}
else
{
uint8_t v___x_2569_; 
v___x_2569_ = 0;
return v___x_2569_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0___boxed(lean_object* v_a_2570_, lean_object* v_as_2571_, lean_object* v_i_2572_, lean_object* v_stop_2573_){
_start:
{
size_t v_i_boxed_2574_; size_t v_stop_boxed_2575_; uint8_t v_res_2576_; lean_object* v_r_2577_; 
v_i_boxed_2574_ = lean_unbox_usize(v_i_2572_);
lean_dec(v_i_2572_);
v_stop_boxed_2575_ = lean_unbox_usize(v_stop_2573_);
lean_dec(v_stop_2573_);
v_res_2576_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(v_a_2570_, v_as_2571_, v_i_boxed_2574_, v_stop_boxed_2575_);
lean_dec_ref(v_as_2571_);
lean_dec_ref(v_a_2570_);
v_r_2577_ = lean_box(v_res_2576_);
return v_r_2577_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(lean_object* v_as_2578_, lean_object* v_a_2579_){
_start:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; uint8_t v___x_2582_; 
v___x_2580_ = lean_unsigned_to_nat(0u);
v___x_2581_ = lean_array_get_size(v_as_2578_);
v___x_2582_ = lean_nat_dec_lt(v___x_2580_, v___x_2581_);
if (v___x_2582_ == 0)
{
return v___x_2582_;
}
else
{
size_t v___x_2583_; size_t v___x_2584_; uint8_t v___x_2585_; 
v___x_2583_ = ((size_t)0ULL);
v___x_2584_ = lean_usize_of_nat(v___x_2581_);
v___x_2585_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(v_a_2579_, v_as_2578_, v___x_2583_, v___x_2584_);
return v___x_2585_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0___boxed(lean_object* v_as_2586_, lean_object* v_a_2587_){
_start:
{
uint8_t v_res_2588_; lean_object* v_r_2589_; 
v_res_2588_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_as_2586_, v_a_2587_);
lean_dec_ref(v_a_2587_);
lean_dec_ref(v_as_2586_);
v_r_2589_ = lean_box(v_res_2588_);
return v_r_2589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkTokenAndFixPos(lean_object* v_startPos_2592_, lean_object* v_tk_2593_, lean_object* v_c_2594_, lean_object* v_s_2595_){
_start:
{
if (!lean_is_scalar(v_tk_2593_))
{
lean_object* v_toCacheableParserContext_2599_; lean_object* v_val_2600_; lean_object* v_toInputContext_2601_; lean_object* v_forbiddenTks_2602_; uint8_t v___x_2603_; 
v_toCacheableParserContext_2599_ = lean_ctor_get(v_c_2594_, 2);
v_val_2600_ = lean_ctor_get(v_tk_2593_, 0);
v_toInputContext_2601_ = lean_ctor_get(v_c_2594_, 0);
lean_inc_ref(v_toInputContext_2601_);
v_forbiddenTks_2602_ = lean_ctor_get(v_toCacheableParserContext_2599_, 3);
v___x_2603_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_2602_, v_val_2600_);
if (v___x_2603_ == 0)
{
lean_object* v_leading_2604_; lean_object* v___x_2605_; lean_object* v_stopPos_2606_; lean_object* v_s_2607_; lean_object* v_s_2608_; lean_object* v___y_2610_; lean_object* v_pos_2614_; lean_object* v_inputString_2615_; lean_object* v_endPos_2616_; uint8_t v___x_2617_; 
lean_inc(v_startPos_2592_);
v_leading_2604_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_2594_, v_startPos_2592_);
v___x_2605_ = lean_string_utf8_byte_size(v_val_2600_);
v_stopPos_2606_ = lean_nat_add(v_startPos_2592_, v___x_2605_);
lean_inc(v_stopPos_2606_);
v_s_2607_ = l_Lean_Parser_ParserState_setPos(v_s_2595_, v_stopPos_2606_);
v_s_2608_ = l_Lean_Parser_whitespace(v_c_2594_, v_s_2607_);
v_pos_2614_ = lean_ctor_get(v_s_2608_, 2);
v_inputString_2615_ = lean_ctor_get(v_toInputContext_2601_, 0);
lean_inc_ref(v_inputString_2615_);
v_endPos_2616_ = lean_ctor_get(v_toInputContext_2601_, 3);
lean_inc(v_endPos_2616_);
lean_dec_ref(v_toInputContext_2601_);
v___x_2617_ = lean_nat_dec_le(v_pos_2614_, v_endPos_2616_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; 
lean_inc(v_stopPos_2606_);
v___x_2618_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2618_, 0, v_inputString_2615_);
lean_ctor_set(v___x_2618_, 1, v_stopPos_2606_);
lean_ctor_set(v___x_2618_, 2, v_endPos_2616_);
v___y_2610_ = v___x_2618_;
goto v___jp_2609_;
}
else
{
lean_object* v___x_2619_; 
lean_dec(v_endPos_2616_);
lean_inc(v_pos_2614_);
lean_inc(v_stopPos_2606_);
v___x_2619_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2619_, 0, v_inputString_2615_);
lean_ctor_set(v___x_2619_, 1, v_stopPos_2606_);
lean_ctor_set(v___x_2619_, 2, v_pos_2614_);
v___y_2610_ = v___x_2619_;
goto v___jp_2609_;
}
v___jp_2609_:
{
lean_object* v___x_2611_; lean_object* v_atom_2612_; lean_object* v___x_2613_; 
v___x_2611_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2611_, 0, v_leading_2604_);
lean_ctor_set(v___x_2611_, 1, v_startPos_2592_);
lean_ctor_set(v___x_2611_, 2, v___y_2610_);
lean_ctor_set(v___x_2611_, 3, v_stopPos_2606_);
lean_inc(v_val_2600_);
v_atom_2612_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_2612_, 0, v___x_2611_);
lean_ctor_set(v_atom_2612_, 1, v_val_2600_);
v___x_2613_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2608_, v_atom_2612_);
return v___x_2613_;
}
}
else
{
lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
lean_dec_ref(v_toInputContext_2601_);
lean_dec_ref(v_c_2594_);
v___x_2620_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__1));
v___x_2621_ = lean_box(0);
v___x_2622_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_2595_, v___x_2620_, v_startPos_2592_, v___x_2621_);
return v___x_2622_;
}
}
else
{
lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; 
lean_dec_ref(v_c_2594_);
v___x_2596_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__0));
v___x_2597_ = lean_box(0);
v___x_2598_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_2595_, v___x_2596_, v_startPos_2592_, v___x_2597_);
return v___x_2598_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkTokenAndFixPos___boxed(lean_object* v_startPos_2623_, lean_object* v_tk_2624_, lean_object* v_c_2625_, lean_object* v_s_2626_){
_start:
{
lean_object* v_res_2627_; 
v_res_2627_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2623_, v_tk_2624_, v_c_2625_, v_s_2626_);
lean_dec(v_tk_2624_);
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdResult(lean_object* v_startPos_2628_, lean_object* v_tk_2629_, lean_object* v_val_2630_, uint8_t v_includeWhitespace_2631_, lean_object* v_c_2632_, lean_object* v_s_2633_){
_start:
{
lean_object* v_pos_2634_; lean_object* v___y_2636_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; uint8_t v___x_2644_; 
v_pos_2634_ = lean_ctor_get(v_s_2633_, 2);
v___x_2644_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(v_startPos_2628_, v_pos_2634_, v_tk_2629_);
if (v___x_2644_ == 0)
{
lean_object* v_toInputContext_2645_; lean_object* v_inputString_2646_; lean_object* v_endPos_2647_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v_pos_2651_; lean_object* v___y_2657_; uint8_t v___x_2660_; 
lean_inc(v_pos_2634_);
v_toInputContext_2645_ = lean_ctor_get(v_c_2632_, 0);
v_inputString_2646_ = lean_ctor_get(v_toInputContext_2645_, 0);
lean_inc_ref(v_inputString_2646_);
v_endPos_2647_ = lean_ctor_get(v_toInputContext_2645_, 3);
lean_inc(v_endPos_2647_);
v___x_2660_ = lean_nat_dec_le(v_pos_2634_, v_endPos_2647_);
if (v___x_2660_ == 0)
{
lean_object* v___x_2661_; 
lean_inc(v_endPos_2647_);
lean_inc(v_startPos_2628_);
lean_inc_ref(v_inputString_2646_);
v___x_2661_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2661_, 0, v_inputString_2646_);
lean_ctor_set(v___x_2661_, 1, v_startPos_2628_);
lean_ctor_set(v___x_2661_, 2, v_endPos_2647_);
v___y_2657_ = v___x_2661_;
goto v___jp_2656_;
}
else
{
lean_object* v___x_2662_; 
lean_inc(v_pos_2634_);
lean_inc(v_startPos_2628_);
lean_inc_ref(v_inputString_2646_);
v___x_2662_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2662_, 0, v_inputString_2646_);
lean_ctor_set(v___x_2662_, 1, v_startPos_2628_);
lean_ctor_set(v___x_2662_, 2, v_pos_2634_);
v___y_2657_ = v___x_2662_;
goto v___jp_2656_;
}
v___jp_2648_:
{
lean_object* v_leading_2652_; uint8_t v___x_2653_; 
lean_inc(v_startPos_2628_);
v_leading_2652_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_2632_, v_startPos_2628_);
lean_dec_ref(v_c_2632_);
v___x_2653_ = lean_nat_dec_le(v_pos_2651_, v_endPos_2647_);
if (v___x_2653_ == 0)
{
lean_object* v___x_2654_; 
lean_dec(v_pos_2651_);
lean_inc(v_pos_2634_);
v___x_2654_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2654_, 0, v_inputString_2646_);
lean_ctor_set(v___x_2654_, 1, v_pos_2634_);
lean_ctor_set(v___x_2654_, 2, v_endPos_2647_);
v___y_2636_ = v_leading_2652_;
v___y_2637_ = v___y_2649_;
v___y_2638_ = v___y_2650_;
v___y_2639_ = v___x_2654_;
goto v___jp_2635_;
}
else
{
lean_object* v___x_2655_; 
lean_dec(v_endPos_2647_);
lean_inc(v_pos_2634_);
v___x_2655_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2655_, 0, v_inputString_2646_);
lean_ctor_set(v___x_2655_, 1, v_pos_2634_);
lean_ctor_set(v___x_2655_, 2, v_pos_2651_);
v___y_2636_ = v_leading_2652_;
v___y_2637_ = v___y_2649_;
v___y_2638_ = v___y_2650_;
v___y_2639_ = v___x_2655_;
goto v___jp_2635_;
}
}
v___jp_2656_:
{
if (v_includeWhitespace_2631_ == 0)
{
lean_inc(v_pos_2634_);
v___y_2649_ = v___y_2657_;
v___y_2650_ = v_s_2633_;
v_pos_2651_ = v_pos_2634_;
goto v___jp_2648_;
}
else
{
lean_object* v___x_2658_; lean_object* v_pos_2659_; 
lean_inc_ref(v_c_2632_);
v___x_2658_ = l_Lean_Parser_whitespace(v_c_2632_, v_s_2633_);
v_pos_2659_ = lean_ctor_get(v___x_2658_, 2);
lean_inc(v_pos_2659_);
v___y_2649_ = v___y_2657_;
v___y_2650_ = v___x_2658_;
v_pos_2651_ = v_pos_2659_;
goto v___jp_2648_;
}
}
}
else
{
lean_object* v___x_2663_; 
lean_dec(v_val_2630_);
v___x_2663_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2628_, v_tk_2629_, v_c_2632_, v_s_2633_);
return v___x_2663_;
}
v___jp_2635_:
{
lean_object* v_info_2640_; lean_object* v___x_2641_; lean_object* v_atom_2642_; lean_object* v___x_2643_; 
v_info_2640_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_2640_, 0, v___y_2636_);
lean_ctor_set(v_info_2640_, 1, v_startPos_2628_);
lean_ctor_set(v_info_2640_, 2, v___y_2639_);
lean_ctor_set(v_info_2640_, 3, v_pos_2634_);
v___x_2641_ = lean_box(0);
v_atom_2642_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_atom_2642_, 0, v_info_2640_);
lean_ctor_set(v_atom_2642_, 1, v___y_2637_);
lean_ctor_set(v_atom_2642_, 2, v_val_2630_);
lean_ctor_set(v_atom_2642_, 3, v___x_2641_);
v___x_2643_ = l_Lean_Parser_ParserState_pushSyntax(v___y_2638_, v_atom_2642_);
return v___x_2643_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdResult___boxed(lean_object* v_startPos_2664_, lean_object* v_tk_2665_, lean_object* v_val_2666_, lean_object* v_includeWhitespace_2667_, lean_object* v_c_2668_, lean_object* v_s_2669_){
_start:
{
uint8_t v_includeWhitespace_boxed_2670_; lean_object* v_res_2671_; 
v_includeWhitespace_boxed_2670_ = lean_unbox(v_includeWhitespace_2667_);
v_res_2671_ = l_Lean_Parser_mkIdResult(v_startPos_2664_, v_tk_2665_, v_val_2666_, v_includeWhitespace_boxed_2670_, v_c_2668_, v_s_2669_);
lean_dec(v_tk_2665_);
return v_res_2671_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0(uint32_t v___y_2672_){
_start:
{
uint32_t v___x_2694_; uint8_t v___x_2695_; 
v___x_2694_ = 65;
v___x_2695_ = lean_uint32_dec_le(v___x_2694_, v___y_2672_);
if (v___x_2695_ == 0)
{
goto v___jp_2689_;
}
else
{
uint32_t v___x_2696_; uint8_t v___x_2697_; 
v___x_2696_ = 90;
v___x_2697_ = lean_uint32_dec_le(v___y_2672_, v___x_2696_);
if (v___x_2697_ == 0)
{
goto v___jp_2689_;
}
else
{
return v___x_2697_;
}
}
v___jp_2673_:
{
uint32_t v___x_2674_; uint8_t v___x_2675_; 
v___x_2674_ = 95;
v___x_2675_ = lean_uint32_dec_eq(v___y_2672_, v___x_2674_);
if (v___x_2675_ == 0)
{
uint32_t v___x_2676_; uint8_t v___x_2677_; 
v___x_2676_ = 39;
v___x_2677_ = lean_uint32_dec_eq(v___y_2672_, v___x_2676_);
if (v___x_2677_ == 0)
{
uint32_t v___x_2678_; uint8_t v___x_2679_; 
v___x_2678_ = 33;
v___x_2679_ = lean_uint32_dec_eq(v___y_2672_, v___x_2678_);
if (v___x_2679_ == 0)
{
uint32_t v___x_2680_; uint8_t v___x_2681_; 
v___x_2680_ = 63;
v___x_2681_ = lean_uint32_dec_eq(v___y_2672_, v___x_2680_);
if (v___x_2681_ == 0)
{
uint8_t v___x_2682_; 
v___x_2682_ = l_Lean_isLetterLike(v___y_2672_);
if (v___x_2682_ == 0)
{
uint8_t v___x_2683_; 
v___x_2683_ = l_Lean_isSubScriptAlnum(v___y_2672_);
return v___x_2683_;
}
else
{
return v___x_2682_;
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
else
{
return v___x_2677_;
}
}
else
{
return v___x_2675_;
}
}
v___jp_2684_:
{
uint32_t v___x_2685_; uint8_t v___x_2686_; 
v___x_2685_ = 48;
v___x_2686_ = lean_uint32_dec_le(v___x_2685_, v___y_2672_);
if (v___x_2686_ == 0)
{
goto v___jp_2673_;
}
else
{
uint32_t v___x_2687_; uint8_t v___x_2688_; 
v___x_2687_ = 57;
v___x_2688_ = lean_uint32_dec_le(v___y_2672_, v___x_2687_);
if (v___x_2688_ == 0)
{
goto v___jp_2673_;
}
else
{
return v___x_2688_;
}
}
}
v___jp_2689_:
{
uint32_t v___x_2690_; uint8_t v___x_2691_; 
v___x_2690_ = 97;
v___x_2691_ = lean_uint32_dec_le(v___x_2690_, v___y_2672_);
if (v___x_2691_ == 0)
{
goto v___jp_2684_;
}
else
{
uint32_t v___x_2692_; uint8_t v___x_2693_; 
v___x_2692_ = 122;
v___x_2693_ = lean_uint32_dec_le(v___y_2672_, v___x_2692_);
if (v___x_2693_ == 0)
{
goto v___jp_2684_;
}
else
{
return v___x_2693_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0___boxed(lean_object* v___y_2698_){
_start:
{
uint32_t v___y_274__boxed_2699_; uint8_t v_res_2700_; lean_object* v_r_2701_; 
v___y_274__boxed_2699_ = lean_unbox_uint32(v___y_2698_);
lean_dec(v___y_2698_);
v_res_2700_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0(v___y_274__boxed_2699_);
v_r_2701_ = lean_box(v_res_2700_);
return v_r_2701_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1(uint32_t v___y_2702_){
_start:
{
uint32_t v___x_2703_; uint8_t v___x_2704_; 
v___x_2703_ = l_Lean_idEndEscape;
v___x_2704_ = lean_uint32_dec_eq(v___y_2702_, v___x_2703_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1___boxed(lean_object* v___y_2705_){
_start:
{
uint32_t v___y_327__boxed_2706_; uint8_t v_res_2707_; lean_object* v_r_2708_; 
v___y_327__boxed_2706_ = lean_unbox_uint32(v___y_2705_);
lean_dec(v___y_2705_);
v_res_2707_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1(v___y_327__boxed_2706_);
v_r_2708_ = lean_box(v_res_2707_);
return v_r_2708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(lean_object* v_startPos_2712_, lean_object* v_tk_2713_, uint8_t v_includeWhitespace_2714_, lean_object* v_r_2715_, lean_object* v_c_2716_, lean_object* v_s_2717_){
_start:
{
lean_object* v_pos_2718_; lean_object* v_toInputContext_2719_; uint8_t v___x_2720_; 
v_pos_2718_ = lean_ctor_get(v_s_2717_, 2);
v_toInputContext_2719_ = lean_ctor_get(v_c_2716_, 0);
v___x_2720_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2719_, v_pos_2718_);
if (v___x_2720_ == 0)
{
lean_object* v_inputString_2721_; uint32_t v_curr_2722_; uint32_t v___x_2723_; uint8_t v___x_2724_; 
v_inputString_2721_ = lean_ctor_get(v_toInputContext_2719_, 0);
v_curr_2722_ = lean_string_utf8_get_fast(v_inputString_2721_, v_pos_2718_);
v___x_2723_ = l_Lean_idBeginEscape;
v___x_2724_ = lean_uint32_dec_eq(v_curr_2722_, v___x_2723_);
if (v___x_2724_ == 0)
{
lean_object* v___f_2725_; uint32_t v___x_2746_; uint8_t v___x_2747_; 
v___f_2725_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__0));
v___x_2746_ = 65;
v___x_2747_ = lean_uint32_dec_le(v___x_2746_, v_curr_2722_);
if (v___x_2747_ == 0)
{
goto v___jp_2741_;
}
else
{
uint32_t v___x_2748_; uint8_t v___x_2749_; 
v___x_2748_ = 90;
v___x_2749_ = lean_uint32_dec_le(v_curr_2722_, v___x_2748_);
if (v___x_2749_ == 0)
{
goto v___jp_2741_;
}
else
{
lean_inc(v_pos_2718_);
goto v___jp_2726_;
}
}
v___jp_2726_:
{
lean_object* v___x_2727_; lean_object* v_s_2728_; lean_object* v_pos_2729_; lean_object* v___x_2730_; lean_object* v_r_2731_; uint8_t v___x_2732_; 
v___x_2727_ = l_Lean_Parser_ParserState_next(v_s_2717_, v_c_2716_, v_pos_2718_);
v_s_2728_ = l_Lean_Parser_takeWhileFn(v___f_2725_, v_c_2716_, v___x_2727_);
v_pos_2729_ = lean_ctor_get(v_s_2728_, 2);
v___x_2730_ = lean_string_utf8_extract(v_inputString_2721_, v_pos_2718_, v_pos_2729_);
lean_dec(v_pos_2718_);
v_r_2731_ = l_Lean_Name_str___override(v_r_2715_, v___x_2730_);
v___x_2732_ = l_Lean_Parser_isIdCont(v_c_2716_, v_s_2728_);
if (v___x_2732_ == 0)
{
lean_object* v___x_2733_; 
v___x_2733_ = l_Lean_Parser_mkIdResult(v_startPos_2712_, v_tk_2713_, v_r_2731_, v_includeWhitespace_2714_, v_c_2716_, v_s_2728_);
return v___x_2733_;
}
else
{
lean_object* v_s_2734_; 
lean_inc(v_pos_2729_);
v_s_2734_ = l_Lean_Parser_ParserState_next(v_s_2728_, v_c_2716_, v_pos_2729_);
lean_dec(v_pos_2729_);
v_r_2715_ = v_r_2731_;
v_s_2717_ = v_s_2734_;
goto _start;
}
}
v___jp_2736_:
{
uint32_t v___x_2737_; uint8_t v___x_2738_; 
v___x_2737_ = 95;
v___x_2738_ = lean_uint32_dec_eq(v_curr_2722_, v___x_2737_);
if (v___x_2738_ == 0)
{
uint8_t v___x_2739_; 
v___x_2739_ = l_Lean_isLetterLike(v_curr_2722_);
if (v___x_2739_ == 0)
{
lean_object* v___x_2740_; 
lean_dec(v_r_2715_);
v___x_2740_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2712_, v_tk_2713_, v_c_2716_, v_s_2717_);
return v___x_2740_;
}
else
{
lean_inc(v_pos_2718_);
goto v___jp_2726_;
}
}
else
{
lean_inc(v_pos_2718_);
goto v___jp_2726_;
}
}
v___jp_2741_:
{
uint32_t v___x_2742_; uint8_t v___x_2743_; 
v___x_2742_ = 97;
v___x_2743_ = lean_uint32_dec_le(v___x_2742_, v_curr_2722_);
if (v___x_2743_ == 0)
{
goto v___jp_2736_;
}
else
{
uint32_t v___x_2744_; uint8_t v___x_2745_; 
v___x_2744_ = 122;
v___x_2745_ = lean_uint32_dec_le(v_curr_2722_, v___x_2744_);
if (v___x_2745_ == 0)
{
goto v___jp_2736_;
}
else
{
lean_inc(v_pos_2718_);
goto v___jp_2726_;
}
}
}
}
else
{
lean_object* v___f_2750_; lean_object* v_startPart_2751_; lean_object* v___x_2752_; lean_object* v_s_2753_; lean_object* v_pos_2754_; uint8_t v___x_2755_; 
v___f_2750_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__1));
v_startPart_2751_ = lean_string_utf8_next_fast(v_inputString_2721_, v_pos_2718_);
v___x_2752_ = l_Lean_Parser_ParserState_setPos(v_s_2717_, v_startPart_2751_);
v_s_2753_ = l_Lean_Parser_takeUntilFn(v___f_2750_, v_c_2716_, v___x_2752_);
v_pos_2754_ = lean_ctor_get(v_s_2753_, 2);
v___x_2755_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2719_, v_pos_2754_);
if (v___x_2755_ == 0)
{
lean_object* v_s_2756_; lean_object* v___x_2757_; lean_object* v_r_2758_; uint8_t v___x_2759_; 
lean_inc(v_pos_2754_);
v_s_2756_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2753_, v_c_2716_, v_pos_2754_);
v___x_2757_ = lean_string_utf8_extract(v_inputString_2721_, v_startPart_2751_, v_pos_2754_);
lean_dec(v_pos_2754_);
v_r_2758_ = l_Lean_Name_str___override(v_r_2715_, v___x_2757_);
v___x_2759_ = l_Lean_Parser_isIdCont(v_c_2716_, v_s_2756_);
if (v___x_2759_ == 0)
{
lean_object* v___x_2760_; 
v___x_2760_ = l_Lean_Parser_mkIdResult(v_startPos_2712_, v_tk_2713_, v_r_2758_, v_includeWhitespace_2714_, v_c_2716_, v_s_2756_);
return v___x_2760_;
}
else
{
lean_object* v_pos_2761_; lean_object* v_s_2762_; 
v_pos_2761_ = lean_ctor_get(v_s_2756_, 2);
lean_inc(v_pos_2761_);
v_s_2762_ = l_Lean_Parser_ParserState_next(v_s_2756_, v_c_2716_, v_pos_2761_);
lean_dec(v_pos_2761_);
v_r_2715_ = v_r_2758_;
v_s_2717_ = v_s_2762_;
goto _start;
}
}
else
{
lean_object* v___x_2764_; lean_object* v___x_2765_; 
lean_dec_ref(v_c_2716_);
lean_dec(v_r_2715_);
lean_dec(v_startPos_2712_);
v___x_2764_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__2));
v___x_2765_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2753_, v___x_2764_, v_startPart_2751_);
return v___x_2765_;
}
}
}
else
{
lean_object* v___x_2766_; lean_object* v___x_2767_; 
lean_dec_ref(v_c_2716_);
lean_dec(v_r_2715_);
lean_dec(v_startPos_2712_);
v___x_2766_ = lean_box(0);
v___x_2767_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2717_, v___x_2766_);
return v___x_2767_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___boxed(lean_object* v_startPos_2768_, lean_object* v_tk_2769_, lean_object* v_includeWhitespace_2770_, lean_object* v_r_2771_, lean_object* v_c_2772_, lean_object* v_s_2773_){
_start:
{
uint8_t v_includeWhitespace_boxed_2774_; lean_object* v_res_2775_; 
v_includeWhitespace_boxed_2774_ = lean_unbox(v_includeWhitespace_2770_);
v_res_2775_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2768_, v_tk_2769_, v_includeWhitespace_boxed_2774_, v_r_2771_, v_c_2772_, v_s_2773_);
lean_dec(v_tk_2769_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFnAux(lean_object* v_startPos_2776_, lean_object* v_tk_2777_, lean_object* v_r_2778_, uint8_t v_includeWhitespace_2779_, lean_object* v_c_2780_, lean_object* v_s_2781_){
_start:
{
lean_object* v___x_2782_; 
v___x_2782_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2776_, v_tk_2777_, v_includeWhitespace_2779_, v_r_2778_, v_c_2780_, v_s_2781_);
return v___x_2782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFnAux___boxed(lean_object* v_startPos_2783_, lean_object* v_tk_2784_, lean_object* v_r_2785_, lean_object* v_includeWhitespace_2786_, lean_object* v_c_2787_, lean_object* v_s_2788_){
_start:
{
uint8_t v_includeWhitespace_boxed_2789_; lean_object* v_res_2790_; 
v_includeWhitespace_boxed_2789_ = lean_unbox(v_includeWhitespace_2786_);
v_res_2790_ = l_Lean_Parser_identFnAux(v_startPos_2783_, v_tk_2784_, v_r_2785_, v_includeWhitespace_boxed_2789_, v_c_2787_, v_s_2788_);
lean_dec(v_tk_2784_);
return v_res_2790_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(uint32_t v_c_2791_){
_start:
{
uint32_t v___x_2803_; uint8_t v___x_2804_; 
v___x_2803_ = 65;
v___x_2804_ = lean_uint32_dec_le(v___x_2803_, v_c_2791_);
if (v___x_2804_ == 0)
{
goto v___jp_2798_;
}
else
{
uint32_t v___x_2805_; uint8_t v___x_2806_; 
v___x_2805_ = 90;
v___x_2806_ = lean_uint32_dec_le(v_c_2791_, v___x_2805_);
if (v___x_2806_ == 0)
{
goto v___jp_2798_;
}
else
{
return v___x_2806_;
}
}
v___jp_2792_:
{
uint32_t v___x_2793_; uint8_t v___x_2794_; 
v___x_2793_ = 95;
v___x_2794_ = lean_uint32_dec_eq(v_c_2791_, v___x_2793_);
if (v___x_2794_ == 0)
{
uint8_t v___x_2795_; 
v___x_2795_ = l_Lean_isLetterLike(v_c_2791_);
if (v___x_2795_ == 0)
{
uint32_t v___x_2796_; uint8_t v___x_2797_; 
v___x_2796_ = l_Lean_idBeginEscape;
v___x_2797_ = lean_uint32_dec_eq(v_c_2791_, v___x_2796_);
return v___x_2797_;
}
else
{
return v___x_2795_;
}
}
else
{
return v___x_2794_;
}
}
v___jp_2798_:
{
uint32_t v___x_2799_; uint8_t v___x_2800_; 
v___x_2799_ = 97;
v___x_2800_ = lean_uint32_dec_le(v___x_2799_, v_c_2791_);
if (v___x_2800_ == 0)
{
goto v___jp_2792_;
}
else
{
uint32_t v___x_2801_; uint8_t v___x_2802_; 
v___x_2801_ = 122;
v___x_2802_ = lean_uint32_dec_le(v_c_2791_, v___x_2801_);
if (v___x_2802_ == 0)
{
goto v___jp_2792_;
}
else
{
return v___x_2802_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape___boxed(lean_object* v_c_2807_){
_start:
{
uint32_t v_c_boxed_2808_; uint8_t v_res_2809_; lean_object* v_r_2810_; 
v_c_boxed_2808_ = lean_unbox_uint32(v_c_2807_);
lean_dec(v_c_2807_);
v_res_2809_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(v_c_boxed_2808_);
v_r_2810_ = lean_box(v_res_2809_);
return v_r_2810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux(lean_object* v_startPos_2812_, lean_object* v_c_2813_, lean_object* v_s_2814_){
_start:
{
lean_object* v___x_2815_; lean_object* v___x_2816_; uint8_t v___x_2817_; lean_object* v___x_2818_; lean_object* v_s_2819_; lean_object* v_stxStack_2820_; lean_object* v_errorMsg_2821_; uint8_t v___x_2822_; 
v___x_2815_ = lean_box(0);
v___x_2816_ = lean_box(0);
v___x_2817_ = 1;
v___x_2818_ = l_Lean_Parser_ParserState_next(v_s_2814_, v_c_2813_, v_startPos_2812_);
v_s_2819_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2812_, v___x_2815_, v___x_2817_, v___x_2816_, v_c_2813_, v___x_2818_);
v_stxStack_2820_ = lean_ctor_get(v_s_2819_, 0);
v_errorMsg_2821_ = lean_ctor_get(v_s_2819_, 4);
v___x_2822_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_2821_, v___x_2815_);
if (v___x_2822_ == 0)
{
return v_s_2819_;
}
else
{
lean_object* v_stx_2823_; 
v_stx_2823_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2820_);
if (lean_obj_tag(v_stx_2823_) == 3)
{
lean_object* v_rawVal_2824_; lean_object* v_info_2825_; lean_object* v_str_2826_; lean_object* v_startPos_2827_; lean_object* v_stopPos_2828_; lean_object* v_s_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; 
v_rawVal_2824_ = lean_ctor_get(v_stx_2823_, 1);
lean_inc_ref(v_rawVal_2824_);
v_info_2825_ = lean_ctor_get(v_stx_2823_, 0);
lean_inc(v_info_2825_);
lean_dec_ref_known(v_stx_2823_, 4);
v_str_2826_ = lean_ctor_get(v_rawVal_2824_, 0);
lean_inc_ref(v_str_2826_);
v_startPos_2827_ = lean_ctor_get(v_rawVal_2824_, 1);
lean_inc(v_startPos_2827_);
v_stopPos_2828_ = lean_ctor_get(v_rawVal_2824_, 2);
lean_inc(v_stopPos_2828_);
lean_dec_ref(v_rawVal_2824_);
v_s_2829_ = l_Lean_Parser_ParserState_popSyntax(v_s_2819_);
v___x_2830_ = lean_string_utf8_extract(v_str_2826_, v_startPos_2827_, v_stopPos_2828_);
lean_dec(v_stopPos_2828_);
lean_dec(v_startPos_2827_);
lean_dec_ref(v_str_2826_);
v___x_2831_ = l_Lean_Syntax_mkNameLit(v___x_2830_, v_info_2825_);
v___x_2832_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2829_, v___x_2831_);
return v___x_2832_;
}
else
{
lean_object* v___x_2833_; lean_object* v___x_2834_; 
lean_dec(v_stx_2823_);
v___x_2833_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux___closed__0));
v___x_2834_ = l_Lean_Parser_ParserState_mkError(v_s_2819_, v___x_2833_);
return v___x_2834_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_tokenFnAux(lean_object* v_c_2835_, lean_object* v_s_2836_){
_start:
{
lean_object* v_toInputContext_2837_; lean_object* v_pos_2838_; lean_object* v_tokens_2839_; lean_object* v_inputString_2840_; lean_object* v_endPos_2841_; uint32_t v_curr_2842_; uint32_t v___x_2843_; uint8_t v___x_2844_; uint8_t v___x_2845_; 
v_toInputContext_2837_ = lean_ctor_get(v_c_2835_, 0);
v_pos_2838_ = lean_ctor_get(v_s_2836_, 2);
v_tokens_2839_ = lean_ctor_get(v_c_2835_, 3);
v_inputString_2840_ = lean_ctor_get(v_toInputContext_2837_, 0);
v_endPos_2841_ = lean_ctor_get(v_toInputContext_2837_, 3);
v_curr_2842_ = lean_string_utf8_get(v_inputString_2840_, v_pos_2838_);
v___x_2843_ = 34;
v___x_2844_ = lean_uint32_dec_eq(v_curr_2842_, v___x_2843_);
v___x_2845_ = 1;
if (v___x_2844_ == 0)
{
uint32_t v___x_2878_; uint8_t v___x_2879_; 
v___x_2878_ = 39;
v___x_2879_ = lean_uint32_dec_eq(v_curr_2842_, v___x_2878_);
if (v___x_2879_ == 0)
{
goto v___jp_2872_;
}
else
{
lean_object* v___x_2880_; uint32_t v___x_2881_; uint8_t v___x_2882_; 
v___x_2880_ = lean_string_utf8_next(v_inputString_2840_, v_pos_2838_);
v___x_2881_ = lean_string_utf8_get(v_inputString_2840_, v___x_2880_);
lean_dec(v___x_2880_);
v___x_2882_ = lean_uint32_dec_eq(v___x_2881_, v___x_2878_);
if (v___x_2882_ == 0)
{
lean_object* v___x_2883_; lean_object* v___x_2884_; 
lean_inc(v_pos_2838_);
v___x_2883_ = l_Lean_Parser_ParserState_next(v_s_2836_, v_c_2835_, v_pos_2838_);
v___x_2884_ = l_Lean_Parser_charLitFnAux(v_pos_2838_, v_c_2835_, v___x_2883_);
return v___x_2884_;
}
else
{
goto v___jp_2872_;
}
}
}
else
{
lean_object* v___x_2885_; lean_object* v___x_2886_; 
lean_inc(v_pos_2838_);
v___x_2885_ = l_Lean_Parser_ParserState_next(v_s_2836_, v_c_2835_, v_pos_2838_);
v___x_2886_ = l_Lean_Parser_strLitFnAux(v_pos_2838_, v___x_2845_, v_c_2835_, v___x_2885_);
return v___x_2886_;
}
v___jp_2846_:
{
lean_object* v_tk_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; 
lean_inc(v_pos_2838_);
v_tk_2847_ = l_Lean_Data_Trie_matchPrefix___redArg(v_inputString_2840_, v_tokens_2839_, v_pos_2838_, v_endPos_2841_);
v___x_2848_ = lean_box(0);
v___x_2849_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_pos_2838_, v_tk_2847_, v___x_2845_, v___x_2848_, v_c_2835_, v_s_2836_);
lean_dec(v_tk_2847_);
return v___x_2849_;
}
v___jp_2850_:
{
uint32_t v___x_2851_; uint8_t v___x_2852_; 
v___x_2851_ = 98;
v___x_2852_ = lean_uint32_dec_eq(v_curr_2842_, v___x_2851_);
if (v___x_2852_ == 0)
{
goto v___jp_2846_;
}
else
{
lean_object* v___x_2853_; uint32_t v___x_2854_; uint8_t v___x_2855_; 
v___x_2853_ = lean_string_utf8_next(v_inputString_2840_, v_pos_2838_);
v___x_2854_ = lean_string_utf8_get(v_inputString_2840_, v___x_2853_);
v___x_2855_ = lean_uint32_dec_eq(v___x_2854_, v___x_2843_);
if (v___x_2855_ == 0)
{
lean_dec(v___x_2853_);
goto v___jp_2846_;
}
else
{
lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2856_ = l_Lean_Parser_ParserState_next(v_s_2836_, v_c_2835_, v___x_2853_);
lean_dec(v___x_2853_);
v___x_2857_ = l_Lean_Parser_byteStrLitFnAux(v_pos_2838_, v_c_2835_, v___x_2856_);
return v___x_2857_;
}
}
}
v___jp_2858_:
{
uint32_t v___x_2859_; uint8_t v___x_2860_; 
v___x_2859_ = 114;
v___x_2860_ = lean_uint32_dec_eq(v_curr_2842_, v___x_2859_);
if (v___x_2860_ == 0)
{
goto v___jp_2850_;
}
else
{
lean_object* v___x_2861_; uint8_t v___x_2862_; 
v___x_2861_ = lean_string_utf8_next(v_inputString_2840_, v_pos_2838_);
v___x_2862_ = l_Lean_Parser_isRawStrLitStart(v_c_2835_, v___x_2861_);
if (v___x_2862_ == 0)
{
goto v___jp_2850_;
}
else
{
lean_object* v___x_2863_; lean_object* v___x_2864_; 
v___x_2863_ = l_Lean_Parser_ParserState_next(v_s_2836_, v_c_2835_, v_pos_2838_);
v___x_2864_ = l_Lean_Parser_rawStrLitFnAux(v_pos_2838_, v_c_2835_, v___x_2863_);
return v___x_2864_;
}
}
}
v___jp_2865_:
{
uint32_t v___x_2866_; uint8_t v___x_2867_; 
v___x_2866_ = 96;
v___x_2867_ = lean_uint32_dec_eq(v_curr_2842_, v___x_2866_);
if (v___x_2867_ == 0)
{
goto v___jp_2858_;
}
else
{
lean_object* v___x_2868_; uint32_t v___x_2869_; uint8_t v___x_2870_; 
v___x_2868_ = lean_string_utf8_next(v_inputString_2840_, v_pos_2838_);
v___x_2869_ = lean_string_utf8_get(v_inputString_2840_, v___x_2868_);
lean_dec(v___x_2868_);
v___x_2870_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(v___x_2869_);
if (v___x_2870_ == 0)
{
goto v___jp_2858_;
}
else
{
lean_object* v___x_2871_; 
v___x_2871_ = l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux(v_pos_2838_, v_c_2835_, v_s_2836_);
return v___x_2871_;
}
}
}
v___jp_2872_:
{
uint32_t v___x_2873_; uint8_t v___x_2874_; 
v___x_2873_ = 48;
v___x_2874_ = lean_uint32_dec_le(v___x_2873_, v_curr_2842_);
if (v___x_2874_ == 0)
{
lean_inc(v_pos_2838_);
goto v___jp_2865_;
}
else
{
uint32_t v___x_2875_; uint8_t v___x_2876_; 
v___x_2875_ = 57;
v___x_2876_ = lean_uint32_dec_le(v_curr_2842_, v___x_2875_);
if (v___x_2876_ == 0)
{
lean_inc(v_pos_2838_);
goto v___jp_2865_;
}
else
{
lean_object* v___x_2877_; 
v___x_2877_ = l_Lean_Parser_numberFnAux(v___x_2845_, v_c_2835_, v_s_2836_);
return v___x_2877_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_updateTokenCache(lean_object* v_startPos_2887_, lean_object* v_s_2888_){
_start:
{
lean_object* v_cache_2889_; lean_object* v_errorMsg_2890_; 
v_cache_2889_ = lean_ctor_get(v_s_2888_, 3);
lean_inc_ref(v_cache_2889_);
v_errorMsg_2890_ = lean_ctor_get(v_s_2888_, 4);
if (lean_obj_tag(v_errorMsg_2890_) == 0)
{
lean_object* v_stxStack_2891_; lean_object* v_lhsPrec_2892_; lean_object* v_pos_2893_; lean_object* v_recoveredErrors_2894_; lean_object* v_parserCache_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2920_; 
v_stxStack_2891_ = lean_ctor_get(v_s_2888_, 0);
v_lhsPrec_2892_ = lean_ctor_get(v_s_2888_, 1);
v_pos_2893_ = lean_ctor_get(v_s_2888_, 2);
v_recoveredErrors_2894_ = lean_ctor_get(v_s_2888_, 5);
v_parserCache_2895_ = lean_ctor_get(v_cache_2889_, 1);
v_isSharedCheck_2920_ = !lean_is_exclusive(v_cache_2889_);
if (v_isSharedCheck_2920_ == 0)
{
lean_object* v_unused_2921_; 
v_unused_2921_ = lean_ctor_get(v_cache_2889_, 0);
lean_dec(v_unused_2921_);
v___x_2897_ = v_cache_2889_;
v_isShared_2898_ = v_isSharedCheck_2920_;
goto v_resetjp_2896_;
}
else
{
lean_inc(v_parserCache_2895_);
lean_dec(v_cache_2889_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2920_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; uint8_t v___x_2901_; 
v___x_2899_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_2891_);
v___x_2900_ = lean_unsigned_to_nat(0u);
v___x_2901_ = lean_nat_dec_eq(v___x_2899_, v___x_2900_);
lean_dec(v___x_2899_);
if (v___x_2901_ == 0)
{
lean_object* v___x_2903_; uint8_t v_isShared_2904_; uint8_t v_isSharedCheck_2913_; 
lean_inc_ref(v_recoveredErrors_2894_);
lean_inc(v_pos_2893_);
lean_inc(v_lhsPrec_2892_);
lean_inc(v_errorMsg_2890_);
lean_inc_ref(v_stxStack_2891_);
v_isSharedCheck_2913_ = !lean_is_exclusive(v_s_2888_);
if (v_isSharedCheck_2913_ == 0)
{
lean_object* v_unused_2914_; lean_object* v_unused_2915_; lean_object* v_unused_2916_; lean_object* v_unused_2917_; lean_object* v_unused_2918_; lean_object* v_unused_2919_; 
v_unused_2914_ = lean_ctor_get(v_s_2888_, 5);
lean_dec(v_unused_2914_);
v_unused_2915_ = lean_ctor_get(v_s_2888_, 4);
lean_dec(v_unused_2915_);
v_unused_2916_ = lean_ctor_get(v_s_2888_, 3);
lean_dec(v_unused_2916_);
v_unused_2917_ = lean_ctor_get(v_s_2888_, 2);
lean_dec(v_unused_2917_);
v_unused_2918_ = lean_ctor_get(v_s_2888_, 1);
lean_dec(v_unused_2918_);
v_unused_2919_ = lean_ctor_get(v_s_2888_, 0);
lean_dec(v_unused_2919_);
v___x_2903_ = v_s_2888_;
v_isShared_2904_ = v_isSharedCheck_2913_;
goto v_resetjp_2902_;
}
else
{
lean_dec(v_s_2888_);
v___x_2903_ = lean_box(0);
v_isShared_2904_ = v_isSharedCheck_2913_;
goto v_resetjp_2902_;
}
v_resetjp_2902_:
{
lean_object* v_tk_2905_; lean_object* v___x_2906_; lean_object* v___x_2908_; 
v_tk_2905_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2891_);
lean_inc(v_pos_2893_);
v___x_2906_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2906_, 0, v_startPos_2887_);
lean_ctor_set(v___x_2906_, 1, v_pos_2893_);
lean_ctor_set(v___x_2906_, 2, v_tk_2905_);
if (v_isShared_2898_ == 0)
{
lean_ctor_set(v___x_2897_, 0, v___x_2906_);
v___x_2908_ = v___x_2897_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v___x_2906_);
lean_ctor_set(v_reuseFailAlloc_2912_, 1, v_parserCache_2895_);
v___x_2908_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
lean_object* v___x_2910_; 
if (v_isShared_2904_ == 0)
{
lean_ctor_set(v___x_2903_, 3, v___x_2908_);
v___x_2910_ = v___x_2903_;
goto v_reusejp_2909_;
}
else
{
lean_object* v_reuseFailAlloc_2911_; 
v_reuseFailAlloc_2911_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2911_, 0, v_stxStack_2891_);
lean_ctor_set(v_reuseFailAlloc_2911_, 1, v_lhsPrec_2892_);
lean_ctor_set(v_reuseFailAlloc_2911_, 2, v_pos_2893_);
lean_ctor_set(v_reuseFailAlloc_2911_, 3, v___x_2908_);
lean_ctor_set(v_reuseFailAlloc_2911_, 4, v_errorMsg_2890_);
lean_ctor_set(v_reuseFailAlloc_2911_, 5, v_recoveredErrors_2894_);
v___x_2910_ = v_reuseFailAlloc_2911_;
goto v_reusejp_2909_;
}
v_reusejp_2909_:
{
return v___x_2910_;
}
}
}
}
else
{
lean_del_object(v___x_2897_);
lean_dec_ref(v_parserCache_2895_);
lean_dec(v_startPos_2887_);
return v_s_2888_;
}
}
}
else
{
lean_dec_ref(v_cache_2889_);
lean_dec(v_startPos_2887_);
return v_s_2888_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenFn(lean_object* v_expected_2922_, lean_object* v_c_2923_, lean_object* v_s_2924_){
_start:
{
lean_object* v_pos_2925_; lean_object* v_cache_2926_; lean_object* v_toInputContext_2927_; uint8_t v___x_2928_; 
v_pos_2925_ = lean_ctor_get(v_s_2924_, 2);
v_cache_2926_ = lean_ctor_get(v_s_2924_, 3);
v_toInputContext_2927_ = lean_ctor_get(v_c_2923_, 0);
v___x_2928_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2927_, v_pos_2925_);
if (v___x_2928_ == 0)
{
lean_object* v_tokenCache_2929_; lean_object* v_startPos_2930_; lean_object* v_stopPos_2931_; lean_object* v_token_2932_; uint8_t v_decide_2933_; 
lean_dec(v_expected_2922_);
v_tokenCache_2929_ = lean_ctor_get(v_cache_2926_, 0);
v_startPos_2930_ = lean_ctor_get(v_tokenCache_2929_, 0);
v_stopPos_2931_ = lean_ctor_get(v_tokenCache_2929_, 1);
v_token_2932_ = lean_ctor_get(v_tokenCache_2929_, 2);
v_decide_2933_ = lean_nat_dec_eq(v_startPos_2930_, v_pos_2925_);
if (v_decide_2933_ == 0)
{
lean_object* v_s_2934_; lean_object* v___x_2935_; 
lean_inc(v_pos_2925_);
v_s_2934_ = l___private_Lean_Parser_Basic_0__Lean_Parser_tokenFnAux(v_c_2923_, v_s_2924_);
v___x_2935_ = l___private_Lean_Parser_Basic_0__Lean_Parser_updateTokenCache(v_pos_2925_, v_s_2934_);
return v___x_2935_;
}
else
{
lean_object* v_s_2936_; lean_object* v___x_2937_; 
lean_inc(v_token_2932_);
lean_inc(v_stopPos_2931_);
lean_dec_ref(v_c_2923_);
v_s_2936_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2924_, v_token_2932_);
v___x_2937_ = l_Lean_Parser_ParserState_setPos(v_s_2936_, v_stopPos_2931_);
return v___x_2937_;
}
}
else
{
lean_object* v___x_2938_; 
lean_dec_ref(v_c_2923_);
v___x_2938_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2924_, v_expected_2922_);
return v___x_2938_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_peekTokenAux(lean_object* v_c_2939_, lean_object* v_s_2940_){
_start:
{
lean_object* v_pos_2941_; lean_object* v_iniSz_2942_; lean_object* v___x_2943_; lean_object* v_s_2944_; lean_object* v_errorMsg_2945_; 
v_pos_2941_ = lean_ctor_get(v_s_2940_, 2);
lean_inc(v_pos_2941_);
v_iniSz_2942_ = l_Lean_Parser_ParserState_stackSize(v_s_2940_);
v___x_2943_ = lean_box(0);
v_s_2944_ = l_Lean_Parser_tokenFn(v___x_2943_, v_c_2939_, v_s_2940_);
v_errorMsg_2945_ = lean_ctor_get(v_s_2944_, 4);
lean_inc(v_errorMsg_2945_);
if (lean_obj_tag(v_errorMsg_2945_) == 1)
{
lean_object* v___x_2947_; uint8_t v_isShared_2948_; uint8_t v_isSharedCheck_2954_; 
v_isSharedCheck_2954_ = !lean_is_exclusive(v_errorMsg_2945_);
if (v_isSharedCheck_2954_ == 0)
{
lean_object* v_unused_2955_; 
v_unused_2955_ = lean_ctor_get(v_errorMsg_2945_, 0);
lean_dec(v_unused_2955_);
v___x_2947_ = v_errorMsg_2945_;
v_isShared_2948_ = v_isSharedCheck_2954_;
goto v_resetjp_2946_;
}
else
{
lean_dec(v_errorMsg_2945_);
v___x_2947_ = lean_box(0);
v_isShared_2948_ = v_isSharedCheck_2954_;
goto v_resetjp_2946_;
}
v_resetjp_2946_:
{
lean_object* v___x_2949_; lean_object* v___x_2951_; 
lean_inc_ref(v_s_2944_);
v___x_2949_ = l_Lean_Parser_ParserState_restore(v_s_2944_, v_iniSz_2942_, v_pos_2941_);
lean_dec(v_iniSz_2942_);
if (v_isShared_2948_ == 0)
{
lean_ctor_set_tag(v___x_2947_, 0);
lean_ctor_set(v___x_2947_, 0, v_s_2944_);
v___x_2951_ = v___x_2947_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2953_; 
v_reuseFailAlloc_2953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2953_, 0, v_s_2944_);
v___x_2951_ = v_reuseFailAlloc_2953_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
lean_object* v___x_2952_; 
v___x_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___x_2949_);
lean_ctor_set(v___x_2952_, 1, v___x_2951_);
return v___x_2952_;
}
}
}
else
{
lean_object* v_stxStack_2956_; lean_object* v_stx_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
lean_dec(v_errorMsg_2945_);
v_stxStack_2956_ = lean_ctor_get(v_s_2944_, 0);
v_stx_2957_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2956_);
v___x_2958_ = l_Lean_Parser_ParserState_restore(v_s_2944_, v_iniSz_2942_, v_pos_2941_);
lean_dec(v_iniSz_2942_);
v___x_2959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2959_, 0, v_stx_2957_);
v___x_2960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set(v___x_2960_, 1, v___x_2959_);
return v___x_2960_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_peekToken(lean_object* v_c_2961_, lean_object* v_s_2962_){
_start:
{
lean_object* v_cache_2963_; lean_object* v_tokenCache_2964_; lean_object* v___x_2966_; uint8_t v_isShared_2967_; uint8_t v_isSharedCheck_2977_; 
v_cache_2963_ = lean_ctor_get(v_s_2962_, 3);
lean_inc_ref(v_cache_2963_);
v_tokenCache_2964_ = lean_ctor_get(v_cache_2963_, 0);
v_isSharedCheck_2977_ = !lean_is_exclusive(v_cache_2963_);
if (v_isSharedCheck_2977_ == 0)
{
lean_object* v_unused_2978_; 
v_unused_2978_ = lean_ctor_get(v_cache_2963_, 1);
lean_dec(v_unused_2978_);
v___x_2966_ = v_cache_2963_;
v_isShared_2967_ = v_isSharedCheck_2977_;
goto v_resetjp_2965_;
}
else
{
lean_inc(v_tokenCache_2964_);
lean_dec(v_cache_2963_);
v___x_2966_ = lean_box(0);
v_isShared_2967_ = v_isSharedCheck_2977_;
goto v_resetjp_2965_;
}
v_resetjp_2965_:
{
lean_object* v_pos_2968_; lean_object* v_startPos_2969_; lean_object* v_token_2970_; uint8_t v_decide_2971_; 
v_pos_2968_ = lean_ctor_get(v_s_2962_, 2);
v_startPos_2969_ = lean_ctor_get(v_tokenCache_2964_, 0);
lean_inc(v_startPos_2969_);
v_token_2970_ = lean_ctor_get(v_tokenCache_2964_, 2);
lean_inc(v_token_2970_);
lean_dec_ref(v_tokenCache_2964_);
v_decide_2971_ = lean_nat_dec_eq(v_startPos_2969_, v_pos_2968_);
lean_dec(v_startPos_2969_);
if (v_decide_2971_ == 0)
{
lean_object* v___x_2972_; 
lean_dec(v_token_2970_);
lean_del_object(v___x_2966_);
v___x_2972_ = l_Lean_Parser_peekTokenAux(v_c_2961_, v_s_2962_);
return v___x_2972_;
}
else
{
lean_object* v___x_2973_; lean_object* v___x_2975_; 
lean_dec_ref(v_c_2961_);
v___x_2973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2973_, 0, v_token_2970_);
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 1, v___x_2973_);
lean_ctor_set(v___x_2966_, 0, v_s_2962_);
v___x_2975_ = v___x_2966_;
goto v_reusejp_2974_;
}
else
{
lean_object* v_reuseFailAlloc_2976_; 
v_reuseFailAlloc_2976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2976_, 0, v_s_2962_);
lean_ctor_set(v_reuseFailAlloc_2976_, 1, v___x_2973_);
v___x_2975_ = v_reuseFailAlloc_2976_;
goto v_reusejp_2974_;
}
v_reusejp_2974_:
{
return v___x_2975_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawIdentFn(uint8_t v_includeWhitespace_2979_, lean_object* v_c_2980_, lean_object* v_s_2981_){
_start:
{
lean_object* v_pos_2982_; lean_object* v_toInputContext_2983_; uint8_t v___x_2984_; 
v_pos_2982_ = lean_ctor_get(v_s_2981_, 2);
v_toInputContext_2983_ = lean_ctor_get(v_c_2980_, 0);
v___x_2984_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2983_, v_pos_2982_);
if (v___x_2984_ == 0)
{
lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; 
lean_inc(v_pos_2982_);
v___x_2985_ = lean_box(0);
v___x_2986_ = lean_box(0);
v___x_2987_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_pos_2982_, v___x_2985_, v_includeWhitespace_2979_, v___x_2986_, v_c_2980_, v_s_2981_);
return v___x_2987_;
}
else
{
lean_object* v___x_2988_; lean_object* v___x_2989_; 
lean_dec_ref(v_c_2980_);
v___x_2988_ = lean_box(0);
v___x_2989_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2981_, v___x_2988_);
return v___x_2989_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawIdentFn___boxed(lean_object* v_includeWhitespace_2990_, lean_object* v_c_2991_, lean_object* v_s_2992_){
_start:
{
uint8_t v_includeWhitespace_boxed_2993_; lean_object* v_res_2994_; 
v_includeWhitespace_boxed_2993_ = lean_unbox(v_includeWhitespace_2990_);
v_res_2994_ = l_Lean_Parser_rawIdentFn(v_includeWhitespace_boxed_2993_, v_c_2991_, v_s_2992_);
return v_res_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfySymbolFn(lean_object* v_p_2995_, lean_object* v_expected_2996_, lean_object* v_c_2997_, lean_object* v_s_2998_){
_start:
{
lean_object* v_pos_2999_; lean_object* v_s_3000_; lean_object* v_stxStack_3001_; lean_object* v_errorMsg_3002_; lean_object* v___x_3003_; uint8_t v___x_3004_; 
v_pos_2999_ = lean_ctor_get(v_s_2998_, 2);
lean_inc(v_pos_2999_);
lean_inc(v_expected_2996_);
v_s_3000_ = l_Lean_Parser_tokenFn(v_expected_2996_, v_c_2997_, v_s_2998_);
v_stxStack_3001_ = lean_ctor_get(v_s_3000_, 0);
v_errorMsg_3002_ = lean_ctor_get(v_s_3000_, 4);
v___x_3003_ = lean_box(0);
v___x_3004_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3002_, v___x_3003_);
if (v___x_3004_ == 0)
{
lean_dec(v_pos_2999_);
lean_dec(v_expected_2996_);
lean_dec_ref(v_p_2995_);
return v_s_3000_;
}
else
{
lean_object* v___x_3005_; 
v___x_3005_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3001_);
if (lean_obj_tag(v___x_3005_) == 2)
{
lean_object* v_val_3006_; lean_object* v___x_3007_; uint8_t v___x_3008_; 
v_val_3006_ = lean_ctor_get(v___x_3005_, 1);
lean_inc_ref(v_val_3006_);
lean_dec_ref_known(v___x_3005_, 2);
v___x_3007_ = lean_apply_1(v_p_2995_, v_val_3006_);
v___x_3008_ = lean_unbox(v___x_3007_);
if (v___x_3008_ == 0)
{
lean_object* v___x_3009_; 
v___x_3009_ = l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(v_s_3000_, v_expected_2996_, v_pos_2999_);
return v___x_3009_;
}
else
{
lean_dec(v_pos_2999_);
lean_dec(v_expected_2996_);
return v_s_3000_;
}
}
else
{
lean_object* v___x_3010_; 
lean_dec(v___x_3005_);
lean_dec_ref(v_p_2995_);
v___x_3010_ = l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(v_s_3000_, v_expected_2996_, v_pos_2999_);
return v___x_3010_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_symbolFnAux___lam__0(lean_object* v_sym_3011_, lean_object* v_s_3012_){
_start:
{
uint8_t v___x_3013_; 
v___x_3013_ = lean_string_dec_eq(v_s_3012_, v_sym_3011_);
return v___x_3013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFnAux___lam__0___boxed(lean_object* v_sym_3014_, lean_object* v_s_3015_){
_start:
{
uint8_t v_res_3016_; lean_object* v_r_3017_; 
v_res_3016_ = l_Lean_Parser_symbolFnAux___lam__0(v_sym_3014_, v_s_3015_);
lean_dec_ref(v_s_3015_);
lean_dec_ref(v_sym_3014_);
v_r_3017_ = lean_box(v_res_3016_);
return v_r_3017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFnAux(lean_object* v_sym_3018_, lean_object* v_errorMsg_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_){
_start:
{
lean_object* v___f_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; 
v___f_3022_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolFnAux___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3022_, 0, v_sym_3018_);
v___x_3023_ = lean_box(0);
v___x_3024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3024_, 0, v_errorMsg_3019_);
lean_ctor_set(v___x_3024_, 1, v___x_3023_);
v___x_3025_ = l_Lean_Parser_satisfySymbolFn(v___f_3022_, v___x_3024_, v_a_3020_, v_a_3021_);
return v___x_3025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolInfo___lam__0(lean_object* v_sym_3026_, lean_object* v_tks_3027_){
_start:
{
lean_object* v___x_3028_; 
v___x_3028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3028_, 0, v_sym_3026_);
lean_ctor_set(v___x_3028_, 1, v_tks_3027_);
return v___x_3028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolInfo(lean_object* v_sym_3029_){
_start:
{
lean_object* v___f_3030_; lean_object* v___f_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; 
lean_inc_ref(v_sym_3029_);
v___f_3030_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolInfo___lam__0), 2, 1);
lean_closure_set(v___f_3030_, 0, v_sym_3029_);
v___f_3031_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3032_ = lean_box(0);
v___x_3033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3033_, 0, v_sym_3029_);
lean_ctor_set(v___x_3033_, 1, v___x_3032_);
v___x_3034_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3034_, 0, v___x_3033_);
v___x_3035_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3035_, 0, v___f_3030_);
lean_ctor_set(v___x_3035_, 1, v___f_3031_);
lean_ctor_set(v___x_3035_, 2, v___x_3034_);
return v___x_3035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFn(lean_object* v_sym_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_){
_start:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3039_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3040_ = lean_string_append(v___x_3039_, v_sym_3036_);
v___x_3041_ = lean_string_append(v___x_3040_, v___x_3039_);
v___x_3042_ = l_Lean_Parser_symbolFnAux(v_sym_3036_, v___x_3041_, v_a_3037_, v_a_3038_);
return v___x_3042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolNoAntiquot(lean_object* v_sym_3043_){
_start:
{
lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v_str_3048_; lean_object* v_startInclusive_3049_; lean_object* v_endExclusive_3050_; lean_object* v_sym_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; 
v___x_3044_ = lean_unsigned_to_nat(0u);
v___x_3045_ = lean_string_utf8_byte_size(v_sym_3043_);
v___x_3046_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3046_, 0, v_sym_3043_);
lean_ctor_set(v___x_3046_, 1, v___x_3044_);
lean_ctor_set(v___x_3046_, 2, v___x_3045_);
v___x_3047_ = l_String_Slice_trimAscii(v___x_3046_);
v_str_3048_ = lean_ctor_get(v___x_3047_, 0);
lean_inc_ref(v_str_3048_);
v_startInclusive_3049_ = lean_ctor_get(v___x_3047_, 1);
lean_inc(v_startInclusive_3049_);
v_endExclusive_3050_ = lean_ctor_get(v___x_3047_, 2);
lean_inc(v_endExclusive_3050_);
lean_dec_ref(v___x_3047_);
v_sym_3051_ = lean_string_utf8_extract_fast(v_str_3048_, v_startInclusive_3049_, v_endExclusive_3050_);
lean_dec(v_endExclusive_3050_);
lean_dec(v_startInclusive_3049_);
lean_dec_ref(v_str_3048_);
lean_inc_ref(v_sym_3051_);
v___x_3052_ = l_Lean_Parser_symbolInfo(v_sym_3051_);
v___x_3053_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolFn), 3, 1);
lean_closure_set(v___x_3053_, 0, v_sym_3051_);
v___x_3054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3054_, 0, v___x_3052_);
lean_ctor_set(v___x_3054_, 1, v___x_3053_);
return v___x_3054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolFnAux(lean_object* v_sym_3055_, lean_object* v_errorMsg_3056_, lean_object* v_c_3057_, lean_object* v_s_3058_){
_start:
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v_s_3061_; lean_object* v_stxStack_3065_; lean_object* v_errorMsg_3066_; lean_object* v___x_3067_; uint8_t v___x_3068_; 
v___x_3059_ = lean_box(0);
lean_inc_ref(v_errorMsg_3056_);
v___x_3060_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3060_, 0, v_errorMsg_3056_);
lean_ctor_set(v___x_3060_, 1, v___x_3059_);
v_s_3061_ = l_Lean_Parser_tokenFn(v___x_3060_, v_c_3057_, v_s_3058_);
v_stxStack_3065_ = lean_ctor_get(v_s_3061_, 0);
v_errorMsg_3066_ = lean_ctor_get(v_s_3061_, 4);
v___x_3067_ = lean_box(0);
v___x_3068_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3066_, v___x_3067_);
if (v___x_3068_ == 0)
{
lean_dec_ref(v_errorMsg_3056_);
lean_dec_ref(v_sym_3055_);
return v_s_3061_;
}
else
{
lean_object* v___x_3069_; 
v___x_3069_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3065_);
switch(lean_obj_tag(v___x_3069_))
{
case 2:
{
lean_object* v_val_3070_; uint8_t v___x_3071_; 
v_val_3070_ = lean_ctor_get(v___x_3069_, 1);
lean_inc_ref(v_val_3070_);
lean_dec_ref_known(v___x_3069_, 2);
v___x_3071_ = lean_string_dec_eq(v_sym_3055_, v_val_3070_);
lean_dec_ref(v_val_3070_);
lean_dec_ref(v_sym_3055_);
if (v___x_3071_ == 0)
{
goto v___jp_3062_;
}
else
{
lean_dec_ref(v_errorMsg_3056_);
return v_s_3061_;
}
}
case 3:
{
lean_object* v_rawVal_3072_; lean_object* v_info_3073_; lean_object* v_str_3074_; lean_object* v_startPos_3075_; lean_object* v_stopPos_3076_; lean_object* v___x_3077_; uint8_t v___x_3078_; 
v_rawVal_3072_ = lean_ctor_get(v___x_3069_, 1);
lean_inc_ref(v_rawVal_3072_);
v_info_3073_ = lean_ctor_get(v___x_3069_, 0);
lean_inc(v_info_3073_);
lean_dec_ref_known(v___x_3069_, 4);
v_str_3074_ = lean_ctor_get(v_rawVal_3072_, 0);
lean_inc_ref(v_str_3074_);
v_startPos_3075_ = lean_ctor_get(v_rawVal_3072_, 1);
lean_inc(v_startPos_3075_);
v_stopPos_3076_ = lean_ctor_get(v_rawVal_3072_, 2);
lean_inc(v_stopPos_3076_);
lean_dec_ref(v_rawVal_3072_);
v___x_3077_ = lean_string_utf8_extract(v_str_3074_, v_startPos_3075_, v_stopPos_3076_);
lean_dec(v_stopPos_3076_);
lean_dec(v_startPos_3075_);
lean_dec_ref(v_str_3074_);
v___x_3078_ = lean_string_dec_eq(v_sym_3055_, v___x_3077_);
lean_dec_ref(v___x_3077_);
if (v___x_3078_ == 0)
{
lean_dec(v_info_3073_);
lean_dec_ref(v_sym_3055_);
goto v___jp_3062_;
}
else
{
lean_object* v_s_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
lean_dec_ref(v_errorMsg_3056_);
v_s_3079_ = l_Lean_Parser_ParserState_popSyntax(v_s_3061_);
v___x_3080_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3080_, 0, v_info_3073_);
lean_ctor_set(v___x_3080_, 1, v_sym_3055_);
v___x_3081_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3079_, v___x_3080_);
return v___x_3081_;
}
}
default: 
{
lean_dec(v___x_3069_);
lean_dec_ref(v_sym_3055_);
goto v___jp_3062_;
}
}
}
v___jp_3062_:
{
lean_object* v___x_3063_; lean_object* v___x_3064_; 
v___x_3063_ = lean_unsigned_to_nat(0u);
v___x_3064_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3061_, v_errorMsg_3056_, v___x_3063_);
return v___x_3064_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolFn(lean_object* v_sym_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_){
_start:
{
lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3085_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3086_ = lean_string_append(v___x_3085_, v_sym_3082_);
v___x_3087_ = lean_string_append(v___x_3086_, v___x_3085_);
v___x_3088_ = l_Lean_Parser_nonReservedSymbolFnAux(v_sym_3082_, v___x_3087_, v_a_3083_, v_a_3084_);
return v___x_3088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolInfo(lean_object* v_sym_3093_, uint8_t v_includeIdent_3094_){
_start:
{
lean_object* v___f_3095_; lean_object* v___f_3096_; 
v___f_3095_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__0));
v___f_3096_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
if (v_includeIdent_3094_ == 0)
{
lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3097_ = lean_box(0);
v___x_3098_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3098_, 0, v_sym_3093_);
lean_ctor_set(v___x_3098_, 1, v___x_3097_);
v___x_3099_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3099_, 0, v___x_3098_);
v___x_3100_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3100_, 0, v___f_3095_);
lean_ctor_set(v___x_3100_, 1, v___f_3096_);
lean_ctor_set(v___x_3100_, 2, v___x_3099_);
return v___x_3100_;
}
else
{
lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3101_ = ((lean_object*)(l_Lean_Parser_nonReservedSymbolInfo___closed__1));
v___x_3102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3102_, 0, v_sym_3093_);
lean_ctor_set(v___x_3102_, 1, v___x_3101_);
v___x_3103_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3103_, 0, v___x_3102_);
v___x_3104_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3104_, 0, v___f_3095_);
lean_ctor_set(v___x_3104_, 1, v___f_3096_);
lean_ctor_set(v___x_3104_, 2, v___x_3103_);
return v___x_3104_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolInfo___boxed(lean_object* v_sym_3105_, lean_object* v_includeIdent_3106_){
_start:
{
uint8_t v_includeIdent_boxed_3107_; lean_object* v_res_3108_; 
v_includeIdent_boxed_3107_ = lean_unbox(v_includeIdent_3106_);
v_res_3108_ = l_Lean_Parser_nonReservedSymbolInfo(v_sym_3105_, v_includeIdent_boxed_3107_);
return v_res_3108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolNoAntiquot(lean_object* v_sym_3109_, uint8_t v_includeIdent_3110_){
_start:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v_str_3115_; lean_object* v_startInclusive_3116_; lean_object* v_endExclusive_3117_; lean_object* v_sym_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; 
v___x_3111_ = lean_unsigned_to_nat(0u);
v___x_3112_ = lean_string_utf8_byte_size(v_sym_3109_);
v___x_3113_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3113_, 0, v_sym_3109_);
lean_ctor_set(v___x_3113_, 1, v___x_3111_);
lean_ctor_set(v___x_3113_, 2, v___x_3112_);
v___x_3114_ = l_String_Slice_trimAscii(v___x_3113_);
v_str_3115_ = lean_ctor_get(v___x_3114_, 0);
lean_inc_ref(v_str_3115_);
v_startInclusive_3116_ = lean_ctor_get(v___x_3114_, 1);
lean_inc(v_startInclusive_3116_);
v_endExclusive_3117_ = lean_ctor_get(v___x_3114_, 2);
lean_inc(v_endExclusive_3117_);
lean_dec_ref(v___x_3114_);
v_sym_3118_ = lean_string_utf8_extract_fast(v_str_3115_, v_startInclusive_3116_, v_endExclusive_3117_);
lean_dec(v_endExclusive_3117_);
lean_dec(v_startInclusive_3116_);
lean_dec_ref(v_str_3115_);
lean_inc_ref(v_sym_3118_);
v___x_3119_ = l_Lean_Parser_nonReservedSymbolInfo(v_sym_3118_, v_includeIdent_3110_);
v___x_3120_ = lean_alloc_closure((void*)(l_Lean_Parser_nonReservedSymbolFn), 3, 1);
lean_closure_set(v___x_3120_, 0, v_sym_3118_);
v___x_3121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3121_, 0, v___x_3119_);
lean_ctor_set(v___x_3121_, 1, v___x_3120_);
return v___x_3121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolNoAntiquot___boxed(lean_object* v_sym_3122_, lean_object* v_includeIdent_3123_){
_start:
{
uint8_t v_includeIdent_boxed_3124_; lean_object* v_res_3125_; 
v_includeIdent_boxed_3124_ = lean_unbox(v_includeIdent_3123_);
v_res_3125_ = l_Lean_Parser_nonReservedSymbolNoAntiquot(v_sym_3122_, v_includeIdent_boxed_3124_);
return v_res_3125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(lean_object* v_sym_3126_, lean_object* v_errorMsg_3127_, lean_object* v_j_3128_, lean_object* v_c_3129_, lean_object* v_s_3130_){
_start:
{
uint8_t v___x_3131_; 
v___x_3131_ = lean_string_utf8_at_end(v_sym_3126_, v_j_3128_);
if (v___x_3131_ == 0)
{
lean_object* v_pos_3132_; lean_object* v_toInputContext_3133_; uint8_t v___x_3134_; 
v_pos_3132_ = lean_ctor_get(v_s_3130_, 2);
v_toInputContext_3133_ = lean_ctor_get(v_c_3129_, 0);
v___x_3134_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_3133_, v_pos_3132_);
if (v___x_3134_ == 0)
{
lean_object* v_inputString_3135_; uint32_t v___x_3136_; uint32_t v___x_3137_; uint8_t v___x_3138_; 
v_inputString_3135_ = lean_ctor_get(v_toInputContext_3133_, 0);
v___x_3136_ = lean_string_utf8_get_fast(v_sym_3126_, v_j_3128_);
v___x_3137_ = lean_string_utf8_get_fast(v_inputString_3135_, v_pos_3132_);
v___x_3138_ = lean_uint32_dec_eq(v___x_3136_, v___x_3137_);
if (v___x_3138_ == 0)
{
lean_object* v___x_3139_; 
lean_dec(v_j_3128_);
v___x_3139_ = l_Lean_Parser_ParserState_mkError(v_s_3130_, v_errorMsg_3127_);
return v___x_3139_;
}
else
{
lean_object* v___x_3140_; lean_object* v___x_3141_; 
lean_inc(v_pos_3132_);
v___x_3140_ = lean_string_utf8_next_fast(v_sym_3126_, v_j_3128_);
lean_dec(v_j_3128_);
v___x_3141_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_3130_, v_c_3129_, v_pos_3132_);
lean_dec(v_pos_3132_);
v_j_3128_ = v___x_3140_;
v_s_3130_ = v___x_3141_;
goto _start;
}
}
else
{
lean_object* v___x_3143_; 
lean_dec(v_j_3128_);
v___x_3143_ = l_Lean_Parser_ParserState_mkError(v_s_3130_, v_errorMsg_3127_);
return v___x_3143_;
}
}
else
{
lean_dec(v_j_3128_);
lean_dec_ref(v_errorMsg_3127_);
return v_s_3130_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse___boxed(lean_object* v_sym_3144_, lean_object* v_errorMsg_3145_, lean_object* v_j_3146_, lean_object* v_c_3147_, lean_object* v_s_3148_){
_start:
{
lean_object* v_res_3149_; 
v_res_3149_ = l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(v_sym_3144_, v_errorMsg_3145_, v_j_3146_, v_c_3147_, v_s_3148_);
lean_dec_ref(v_c_3147_);
lean_dec_ref(v_sym_3144_);
return v_res_3149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strAux(lean_object* v_sym_3150_, lean_object* v_errorMsg_3151_, lean_object* v_j_3152_, lean_object* v_c_3153_, lean_object* v_s_3154_){
_start:
{
lean_object* v___x_3155_; 
v___x_3155_ = l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(v_sym_3150_, v_errorMsg_3151_, v_j_3152_, v_c_3153_, v_s_3154_);
return v___x_3155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strAux___boxed(lean_object* v_sym_3156_, lean_object* v_errorMsg_3157_, lean_object* v_j_3158_, lean_object* v_c_3159_, lean_object* v_s_3160_){
_start:
{
lean_object* v_res_3161_; 
v_res_3161_ = l_Lean_Parser_strAux(v_sym_3156_, v_errorMsg_3157_, v_j_3158_, v_c_3159_, v_s_3160_);
lean_dec_ref(v_c_3159_);
lean_dec_ref(v_sym_3156_);
return v_res_3161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(lean_object* v_as_3162_, lean_object* v_i_3163_){
_start:
{
lean_object* v_zero_3164_; uint8_t v_isZero_3165_; 
v_zero_3164_ = lean_unsigned_to_nat(0u);
v_isZero_3165_ = lean_nat_dec_eq(v_i_3163_, v_zero_3164_);
if (v_isZero_3165_ == 1)
{
lean_object* v___x_3166_; 
lean_dec(v_i_3163_);
v___x_3166_ = lean_box(0);
return v___x_3166_;
}
else
{
lean_object* v_one_3167_; lean_object* v_n_3168_; lean_object* v___x_3169_; uint8_t v___x_3170_; 
v_one_3167_ = lean_unsigned_to_nat(1u);
v_n_3168_ = lean_nat_sub(v_i_3163_, v_one_3167_);
lean_dec(v_i_3163_);
v___x_3169_ = l_Subarray_get___redArg(v_as_3162_, v_n_3168_);
v___x_3170_ = l_Lean_Syntax_isNone(v___x_3169_);
if (v___x_3170_ == 0)
{
lean_object* v___x_3171_; 
lean_dec(v_n_3168_);
v___x_3171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3171_, 0, v___x_3169_);
return v___x_3171_;
}
else
{
lean_dec(v___x_3169_);
v_i_3163_ = v_n_3168_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg___boxed(lean_object* v_as_3173_, lean_object* v_i_3174_){
_start:
{
lean_object* v_res_3175_; 
v_res_3175_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v_as_3173_, v_i_3174_);
lean_dec_ref(v_as_3173_);
return v_res_3175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(lean_object* v_stack_3176_){
_start:
{
lean_object* v___x_3177_; lean_object* v_start_3178_; lean_object* v_stop_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3177_ = l_Lean_Parser_SyntaxStack_toSubarray(v_stack_3176_);
v_start_3178_ = lean_ctor_get(v___x_3177_, 1);
v_stop_3179_ = lean_ctor_get(v___x_3177_, 2);
v___x_3180_ = lean_nat_sub(v_stop_3179_, v_start_3178_);
v___x_3181_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v___x_3177_, v___x_3180_);
lean_dec_ref(v___x_3177_);
if (!lean_is_scalar(v___x_3181_))
{
lean_object* v_val_3183_; 
v_val_3183_ = lean_ctor_get(v___x_3181_, 0);
lean_inc(v_val_3183_);
lean_dec_ref_known(v___x_3181_, 1);
return v_val_3183_;
}
else
{
lean_object* v___x_3182_; 
v___x_3182_ = lean_box(0);
return v___x_3182_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0(lean_object* v_as_3184_, lean_object* v_i_3185_, lean_object* v_a_3186_){
_start:
{
lean_object* v___x_3187_; 
v___x_3187_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v_as_3184_, v_i_3185_);
return v___x_3187_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___boxed(lean_object* v_as_3188_, lean_object* v_i_3189_, lean_object* v_a_3190_){
_start:
{
lean_object* v_res_3191_; 
v_res_3191_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0(v_as_3188_, v_i_3189_, v_a_3190_);
lean_dec_ref(v_as_3188_);
return v_res_3191_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailWs(lean_object* v_prev_3192_){
_start:
{
lean_object* v___x_3193_; 
v___x_3193_ = l_Lean_Syntax_getTailInfo(v_prev_3192_);
if (lean_obj_tag(v___x_3193_) == 0)
{
lean_object* v_trailing_3194_; lean_object* v_startPos_3195_; lean_object* v_stopPos_3196_; uint8_t v___x_3197_; 
v_trailing_3194_ = lean_ctor_get(v___x_3193_, 2);
lean_inc_ref(v_trailing_3194_);
lean_dec_ref_known(v___x_3193_, 4);
v_startPos_3195_ = lean_ctor_get(v_trailing_3194_, 1);
lean_inc(v_startPos_3195_);
v_stopPos_3196_ = lean_ctor_get(v_trailing_3194_, 2);
lean_inc(v_stopPos_3196_);
lean_dec_ref(v_trailing_3194_);
v___x_3197_ = lean_nat_dec_lt(v_startPos_3195_, v_stopPos_3196_);
lean_dec(v_stopPos_3196_);
lean_dec(v_startPos_3195_);
return v___x_3197_;
}
else
{
uint8_t v___x_3198_; 
lean_dec(v___x_3193_);
v___x_3198_ = 0;
return v___x_3198_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailWs___boxed(lean_object* v_prev_3199_){
_start:
{
uint8_t v_res_3200_; lean_object* v_r_3201_; 
v_res_3200_ = l_Lean_Parser_checkTailWs(v_prev_3199_);
lean_dec(v_prev_3199_);
v_r_3201_ = lean_box(v_res_3200_);
return v_r_3201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn___redArg(lean_object* v_errorMsg_3202_, lean_object* v_s_3203_){
_start:
{
lean_object* v_stxStack_3204_; lean_object* v_prev_3205_; uint8_t v___x_3206_; 
v_stxStack_3204_ = lean_ctor_get(v_s_3203_, 0);
lean_inc_ref(v_stxStack_3204_);
v_prev_3205_ = l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(v_stxStack_3204_);
v___x_3206_ = l_Lean_Parser_checkTailWs(v_prev_3205_);
lean_dec(v_prev_3205_);
if (v___x_3206_ == 0)
{
lean_object* v___x_3207_; 
v___x_3207_ = l_Lean_Parser_ParserState_mkError(v_s_3203_, v_errorMsg_3202_);
return v___x_3207_;
}
else
{
lean_dec_ref(v_errorMsg_3202_);
return v_s_3203_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn(lean_object* v_errorMsg_3208_, lean_object* v_x_3209_, lean_object* v_s_3210_){
_start:
{
lean_object* v___x_3211_; 
v___x_3211_ = l_Lean_Parser_checkWsBeforeFn___redArg(v_errorMsg_3208_, v_s_3210_);
return v___x_3211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn___boxed(lean_object* v_errorMsg_3212_, lean_object* v_x_3213_, lean_object* v_s_3214_){
_start:
{
lean_object* v_res_3215_; 
v_res_3215_ = l_Lean_Parser_checkWsBeforeFn(v_errorMsg_3212_, v_x_3213_, v_s_3214_);
lean_dec_ref(v_x_3213_);
return v_res_3215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBefore(lean_object* v_errorMsg_3216_){
_start:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; 
v___x_3217_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3218_ = lean_alloc_closure((void*)(l_Lean_Parser_checkWsBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3218_, 0, v_errorMsg_3216_);
v___x_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3219_, 0, v___x_3217_);
lean_ctor_set(v___x_3219_, 1, v___x_3218_);
return v___x_3219_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1(){
_start:
{
lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; 
v___x_3227_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1));
v___x_3228_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__2));
v___x_3229_ = l_Lean_addBuiltinDocString(v___x_3227_, v___x_3228_);
return v___x_3229_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___boxed(lean_object* v_a_3230_){
_start:
{
lean_object* v_res_3231_; 
v_res_3231_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1();
return v_res_3231_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_checkTailLinebreak_spec__0(lean_object* v_msg_3232_){
_start:
{
lean_object* v___x_3233_; lean_object* v___x_3234_; 
v___x_3233_ = l_String_instInhabitedSlice;
v___x_3234_ = lean_panic_fn_borrowed(v___x_3233_, v_msg_3232_);
return v___x_3234_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(lean_object* v_s_3235_, lean_object* v_a_3236_, uint8_t v_b_3237_){
_start:
{
lean_object* v_str_3238_; lean_object* v_startInclusive_3239_; lean_object* v_endExclusive_3240_; lean_object* v___x_3241_; uint8_t v_decide_3242_; 
v_str_3238_ = lean_ctor_get(v_s_3235_, 0);
v_startInclusive_3239_ = lean_ctor_get(v_s_3235_, 1);
v_endExclusive_3240_ = lean_ctor_get(v_s_3235_, 2);
v___x_3241_ = lean_nat_sub(v_endExclusive_3240_, v_startInclusive_3239_);
v_decide_3242_ = lean_nat_dec_eq(v_a_3236_, v___x_3241_);
lean_dec(v___x_3241_);
if (v_decide_3242_ == 0)
{
uint32_t v___x_3243_; lean_object* v___x_3244_; uint32_t v___x_3245_; uint8_t v___x_3246_; 
v___x_3243_ = 10;
v___x_3244_ = lean_nat_add(v_startInclusive_3239_, v_a_3236_);
lean_dec(v_a_3236_);
v___x_3245_ = lean_string_utf8_get_fast(v_str_3238_, v___x_3244_);
v___x_3246_ = lean_uint32_dec_eq(v___x_3245_, v___x_3243_);
if (v___x_3246_ == 0)
{
lean_object* v___x_3247_; lean_object* v___x_3248_; 
v___x_3247_ = lean_string_utf8_next_fast(v_str_3238_, v___x_3244_);
lean_dec(v___x_3244_);
v___x_3248_ = lean_nat_sub(v___x_3247_, v_startInclusive_3239_);
v_a_3236_ = v___x_3248_;
v_b_3237_ = v___x_3246_;
goto _start;
}
else
{
lean_dec(v___x_3244_);
return v___x_3246_;
}
}
else
{
lean_dec(v_a_3236_);
return v_b_3237_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg___boxed(lean_object* v_s_3250_, lean_object* v_a_3251_, lean_object* v_b_3252_){
_start:
{
uint8_t v_b_boxed_3253_; uint8_t v_res_3254_; lean_object* v_r_3255_; 
v_b_boxed_3253_ = lean_unbox(v_b_3252_);
v_res_3254_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3250_, v_a_3251_, v_b_boxed_3253_);
lean_dec_ref(v_s_3250_);
v_r_3255_ = lean_box(v_res_3254_);
return v_r_3255_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(lean_object* v_s_3256_){
_start:
{
lean_object* v_searcher_3257_; uint8_t v___x_3258_; uint8_t v___x_3259_; 
v_searcher_3257_ = lean_unsigned_to_nat(0u);
v___x_3258_ = 0;
v___x_3259_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3256_, v_searcher_3257_, v___x_3258_);
return v___x_3259_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1___boxed(lean_object* v_s_3260_){
_start:
{
uint8_t v_res_3261_; lean_object* v_r_3262_; 
v_res_3261_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v_s_3260_);
lean_dec_ref(v_s_3260_);
v_r_3262_ = lean_box(v_res_3261_);
return v_r_3262_;
}
}
static lean_object* _init_l_Lean_Parser_checkTailLinebreak___closed__3(void){
_start:
{
lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; 
v___x_3266_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__2));
v___x_3267_ = lean_unsigned_to_nat(14u);
v___x_3268_ = lean_unsigned_to_nat(22u);
v___x_3269_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__1));
v___x_3270_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__0));
v___x_3271_ = l_mkPanicMessageWithDecl(v___x_3270_, v___x_3269_, v___x_3268_, v___x_3267_, v___x_3266_);
return v___x_3271_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailLinebreak(lean_object* v_prev_3272_){
_start:
{
lean_object* v___x_3277_; 
v___x_3277_ = l_Lean_Syntax_getTailInfo(v_prev_3272_);
if (lean_obj_tag(v___x_3277_) == 0)
{
lean_object* v_trailing_3278_; lean_object* v_str_3279_; lean_object* v_startPos_3280_; lean_object* v_stopPos_3281_; lean_object* v___x_3283_; uint8_t v_isShared_3284_; uint8_t v_isSharedCheck_3292_; 
v_trailing_3278_ = lean_ctor_get(v___x_3277_, 2);
lean_inc_ref(v_trailing_3278_);
lean_dec_ref_known(v___x_3277_, 4);
v_str_3279_ = lean_ctor_get(v_trailing_3278_, 0);
v_startPos_3280_ = lean_ctor_get(v_trailing_3278_, 1);
v_stopPos_3281_ = lean_ctor_get(v_trailing_3278_, 2);
v_isSharedCheck_3292_ = !lean_is_exclusive(v_trailing_3278_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_3283_ = v_trailing_3278_;
v_isShared_3284_ = v_isSharedCheck_3292_;
goto v_resetjp_3282_;
}
else
{
lean_inc(v_stopPos_3281_);
lean_inc(v_startPos_3280_);
lean_inc(v_str_3279_);
lean_dec(v_trailing_3278_);
v___x_3283_ = lean_box(0);
v_isShared_3284_ = v_isSharedCheck_3292_;
goto v_resetjp_3282_;
}
v_resetjp_3282_:
{
uint8_t v___x_3285_; 
v___x_3285_ = lean_string_is_valid_pos(v_str_3279_, v_startPos_3280_);
if (v___x_3285_ == 0)
{
lean_del_object(v___x_3283_);
lean_dec(v_stopPos_3281_);
lean_dec(v_startPos_3280_);
lean_dec_ref(v_str_3279_);
goto v___jp_3273_;
}
else
{
uint8_t v___x_3286_; 
v___x_3286_ = lean_string_is_valid_pos(v_str_3279_, v_stopPos_3281_);
if (v___x_3286_ == 0)
{
lean_del_object(v___x_3283_);
lean_dec(v_stopPos_3281_);
lean_dec(v_startPos_3280_);
lean_dec_ref(v_str_3279_);
goto v___jp_3273_;
}
else
{
uint8_t v___x_3287_; 
v___x_3287_ = lean_nat_dec_le(v_startPos_3280_, v_stopPos_3281_);
if (v___x_3287_ == 0)
{
lean_del_object(v___x_3283_);
lean_dec(v_stopPos_3281_);
lean_dec(v_startPos_3280_);
lean_dec_ref(v_str_3279_);
goto v___jp_3273_;
}
else
{
lean_object* v___x_3289_; 
if (v_isShared_3284_ == 0)
{
v___x_3289_ = v___x_3283_;
goto v_reusejp_3288_;
}
else
{
lean_object* v_reuseFailAlloc_3291_; 
v_reuseFailAlloc_3291_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3291_, 0, v_str_3279_);
lean_ctor_set(v_reuseFailAlloc_3291_, 1, v_startPos_3280_);
lean_ctor_set(v_reuseFailAlloc_3291_, 2, v_stopPos_3281_);
v___x_3289_ = v_reuseFailAlloc_3291_;
goto v_reusejp_3288_;
}
v_reusejp_3288_:
{
uint8_t v___x_3290_; 
v___x_3290_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v___x_3289_);
lean_dec_ref(v___x_3289_);
return v___x_3290_;
}
}
}
}
}
}
else
{
uint8_t v___x_3293_; 
lean_dec(v___x_3277_);
v___x_3293_ = 0;
return v___x_3293_;
}
v___jp_3273_:
{
lean_object* v___x_3274_; lean_object* v___x_3275_; uint8_t v___x_3276_; 
v___x_3274_ = lean_obj_once(&l_Lean_Parser_checkTailLinebreak___closed__3, &l_Lean_Parser_checkTailLinebreak___closed__3_once, _init_l_Lean_Parser_checkTailLinebreak___closed__3);
v___x_3275_ = l_panic___at___00Lean_Parser_checkTailLinebreak_spec__0(v___x_3274_);
v___x_3276_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v___x_3275_);
lean_dec_ref(v___x_3275_);
return v___x_3276_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailLinebreak___boxed(lean_object* v_prev_3294_){
_start:
{
uint8_t v_res_3295_; lean_object* v_r_3296_; 
v_res_3295_ = l_Lean_Parser_checkTailLinebreak(v_prev_3294_);
lean_dec(v_prev_3294_);
v_r_3296_ = lean_box(v_res_3295_);
return v_r_3296_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1(lean_object* v_s_3297_, lean_object* v_inst_3298_, lean_object* v_R_3299_, lean_object* v_a_3300_, uint8_t v_b_3301_, lean_object* v_c_3302_){
_start:
{
uint8_t v___x_3303_; 
v___x_3303_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3297_, v_a_3300_, v_b_3301_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___boxed(lean_object* v_s_3304_, lean_object* v_inst_3305_, lean_object* v_R_3306_, lean_object* v_a_3307_, lean_object* v_b_3308_, lean_object* v_c_3309_){
_start:
{
uint8_t v_b_boxed_3310_; uint8_t v_res_3311_; lean_object* v_r_3312_; 
v_b_boxed_3310_ = lean_unbox(v_b_3308_);
v_res_3311_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1(v_s_3304_, v_inst_3305_, v_R_3306_, v_a_3307_, v_b_boxed_3310_, v_c_3309_);
lean_dec_ref(v_s_3304_);
v_r_3312_ = lean_box(v_res_3311_);
return v_r_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn___redArg(lean_object* v_errorMsg_3313_, lean_object* v_s_3314_){
_start:
{
lean_object* v_stxStack_3315_; lean_object* v_prev_3316_; uint8_t v___x_3317_; 
v_stxStack_3315_ = lean_ctor_get(v_s_3314_, 0);
v_prev_3316_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3315_);
v___x_3317_ = l_Lean_Parser_checkTailLinebreak(v_prev_3316_);
lean_dec(v_prev_3316_);
if (v___x_3317_ == 0)
{
lean_object* v___x_3318_; 
v___x_3318_ = l_Lean_Parser_ParserState_mkError(v_s_3314_, v_errorMsg_3313_);
return v___x_3318_;
}
else
{
lean_dec_ref(v_errorMsg_3313_);
return v_s_3314_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn(lean_object* v_errorMsg_3319_, lean_object* v_x_3320_, lean_object* v_s_3321_){
_start:
{
lean_object* v___x_3322_; 
v___x_3322_ = l_Lean_Parser_checkLinebreakBeforeFn___redArg(v_errorMsg_3319_, v_s_3321_);
return v___x_3322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn___boxed(lean_object* v_errorMsg_3323_, lean_object* v_x_3324_, lean_object* v_s_3325_){
_start:
{
lean_object* v_res_3326_; 
v_res_3326_ = l_Lean_Parser_checkLinebreakBeforeFn(v_errorMsg_3323_, v_x_3324_, v_s_3325_);
lean_dec_ref(v_x_3324_);
return v_res_3326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBefore(lean_object* v_errorMsg_3327_){
_start:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; 
v___x_3328_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3329_ = lean_alloc_closure((void*)(l_Lean_Parser_checkLinebreakBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3329_, 0, v_errorMsg_3327_);
v___x_3330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3330_, 0, v___x_3328_);
lean_ctor_set(v___x_3330_, 1, v___x_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1(){
_start:
{
lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; 
v___x_3338_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1));
v___x_3339_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__2));
v___x_3340_ = l_Lean_addBuiltinDocString(v___x_3338_, v___x_3339_);
return v___x_3340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___boxed(lean_object* v_a_3341_){
_start:
{
lean_object* v_res_3342_; 
v_res_3342_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1();
return v_res_3342_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailNoWs(lean_object* v_prev_3343_){
_start:
{
lean_object* v___x_3344_; 
v___x_3344_ = l_Lean_Syntax_getTailInfo(v_prev_3343_);
if (lean_obj_tag(v___x_3344_) == 0)
{
lean_object* v_trailing_3345_; lean_object* v_startPos_3346_; lean_object* v_stopPos_3347_; uint8_t v_decide_3348_; 
v_trailing_3345_ = lean_ctor_get(v___x_3344_, 2);
lean_inc_ref(v_trailing_3345_);
lean_dec_ref_known(v___x_3344_, 4);
v_startPos_3346_ = lean_ctor_get(v_trailing_3345_, 1);
lean_inc(v_startPos_3346_);
v_stopPos_3347_ = lean_ctor_get(v_trailing_3345_, 2);
lean_inc(v_stopPos_3347_);
lean_dec_ref(v_trailing_3345_);
v_decide_3348_ = lean_nat_dec_eq(v_stopPos_3347_, v_startPos_3346_);
lean_dec(v_startPos_3346_);
lean_dec(v_stopPos_3347_);
return v_decide_3348_;
}
else
{
uint8_t v___x_3349_; 
lean_dec(v___x_3344_);
v___x_3349_ = 0;
return v___x_3349_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailNoWs___boxed(lean_object* v_prev_3350_){
_start:
{
uint8_t v_res_3351_; lean_object* v_r_3352_; 
v_res_3351_ = l_Lean_Parser_checkTailNoWs(v_prev_3350_);
lean_dec(v_prev_3350_);
v_r_3352_ = lean_box(v_res_3351_);
return v_r_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn___redArg(lean_object* v_errorMsg_3353_, lean_object* v_s_3354_){
_start:
{
lean_object* v_stxStack_3355_; lean_object* v_prev_3356_; uint8_t v___x_3357_; 
v_stxStack_3355_ = lean_ctor_get(v_s_3354_, 0);
lean_inc_ref(v_stxStack_3355_);
v_prev_3356_ = l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(v_stxStack_3355_);
v___x_3357_ = l_Lean_Parser_checkTailNoWs(v_prev_3356_);
lean_dec(v_prev_3356_);
if (v___x_3357_ == 0)
{
lean_object* v___x_3358_; 
v___x_3358_ = l_Lean_Parser_ParserState_mkError(v_s_3354_, v_errorMsg_3353_);
return v___x_3358_;
}
else
{
lean_dec_ref(v_errorMsg_3353_);
return v_s_3354_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn(lean_object* v_errorMsg_3359_, lean_object* v_x_3360_, lean_object* v_s_3361_){
_start:
{
lean_object* v___x_3362_; 
v___x_3362_ = l_Lean_Parser_checkNoWsBeforeFn___redArg(v_errorMsg_3359_, v_s_3361_);
return v___x_3362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn___boxed(lean_object* v_errorMsg_3363_, lean_object* v_x_3364_, lean_object* v_s_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l_Lean_Parser_checkNoWsBeforeFn(v_errorMsg_3363_, v_x_3364_, v_s_3365_);
lean_dec_ref(v_x_3364_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBefore(lean_object* v_errorMsg_3367_){
_start:
{
lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3368_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3369_ = lean_alloc_closure((void*)(l_Lean_Parser_checkNoWsBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3369_, 0, v_errorMsg_3367_);
v___x_3370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3370_, 0, v___x_3368_);
lean_ctor_set(v___x_3370_, 1, v___x_3369_);
return v___x_3370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1(){
_start:
{
lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3378_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1));
v___x_3379_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__2));
v___x_3380_ = l_Lean_addBuiltinDocString(v___x_3378_, v___x_3379_);
return v___x_3380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___boxed(lean_object* v_a_3381_){
_start:
{
lean_object* v_res_3382_; 
v_res_3382_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1();
return v_res_3382_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_unicodeSymbolFnAux___lam__0(lean_object* v_sym_3383_, lean_object* v_asciiSym_3384_, lean_object* v_s_3385_){
_start:
{
uint8_t v___x_3386_; 
v___x_3386_ = lean_string_dec_eq(v_s_3385_, v_sym_3383_);
if (v___x_3386_ == 0)
{
uint8_t v___x_3387_; 
v___x_3387_ = lean_string_dec_eq(v_s_3385_, v_asciiSym_3384_);
return v___x_3387_;
}
else
{
return v___x_3386_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFnAux___lam__0___boxed(lean_object* v_sym_3388_, lean_object* v_asciiSym_3389_, lean_object* v_s_3390_){
_start:
{
uint8_t v_res_3391_; lean_object* v_r_3392_; 
v_res_3391_ = l_Lean_Parser_unicodeSymbolFnAux___lam__0(v_sym_3388_, v_asciiSym_3389_, v_s_3390_);
lean_dec_ref(v_s_3390_);
lean_dec_ref(v_asciiSym_3389_);
lean_dec_ref(v_sym_3388_);
v_r_3392_ = lean_box(v_res_3391_);
return v_r_3392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFnAux(lean_object* v_sym_3393_, lean_object* v_asciiSym_3394_, lean_object* v_expected_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_){
_start:
{
lean_object* v___f_3398_; lean_object* v___x_3399_; 
v___f_3398_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolFnAux___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3398_, 0, v_sym_3393_);
lean_closure_set(v___f_3398_, 1, v_asciiSym_3394_);
v___x_3399_ = l_Lean_Parser_satisfySymbolFn(v___f_3398_, v_expected_3395_, v_a_3396_, v_a_3397_);
return v___x_3399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolInfo___lam__0(lean_object* v_asciiSym_3400_, lean_object* v_sym_3401_, lean_object* v_tks_3402_){
_start:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; 
v___x_3403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3403_, 0, v_asciiSym_3400_);
lean_ctor_set(v___x_3403_, 1, v_tks_3402_);
v___x_3404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3404_, 0, v_sym_3401_);
lean_ctor_set(v___x_3404_, 1, v___x_3403_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolInfo(lean_object* v_sym_3405_, lean_object* v_asciiSym_3406_){
_start:
{
lean_object* v___f_3407_; lean_object* v___f_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; 
lean_inc_ref(v_sym_3405_);
lean_inc_ref(v_asciiSym_3406_);
v___f_3407_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolInfo___lam__0), 3, 2);
lean_closure_set(v___f_3407_, 0, v_asciiSym_3406_);
lean_closure_set(v___f_3407_, 1, v_sym_3405_);
v___f_3408_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3409_ = lean_box(0);
v___x_3410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3410_, 0, v_asciiSym_3406_);
lean_ctor_set(v___x_3410_, 1, v___x_3409_);
v___x_3411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3411_, 0, v_sym_3405_);
lean_ctor_set(v___x_3411_, 1, v___x_3410_);
v___x_3412_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3412_, 0, v___x_3411_);
v___x_3413_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3413_, 0, v___f_3407_);
lean_ctor_set(v___x_3413_, 1, v___f_3408_);
lean_ctor_set(v___x_3413_, 2, v___x_3412_);
return v___x_3413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFn(lean_object* v_sym_3415_, lean_object* v_asciiSym_3416_, lean_object* v_a_3417_, lean_object* v_a_3418_){
_start:
{
lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; 
v___x_3419_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3420_ = lean_string_append(v___x_3419_, v_sym_3415_);
v___x_3421_ = ((lean_object*)(l_Lean_Parser_unicodeSymbolFn___closed__0));
v___x_3422_ = lean_string_append(v___x_3420_, v___x_3421_);
v___x_3423_ = lean_string_append(v___x_3422_, v_asciiSym_3416_);
v___x_3424_ = lean_string_append(v___x_3423_, v___x_3419_);
v___x_3425_ = lean_box(0);
v___x_3426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3426_, 0, v___x_3424_);
lean_ctor_set(v___x_3426_, 1, v___x_3425_);
v___x_3427_ = l_Lean_Parser_unicodeSymbolFnAux(v_sym_3415_, v_asciiSym_3416_, v___x_3426_, v_a_3417_, v_a_3418_);
return v___x_3427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(lean_object* v_sym_3428_, lean_object* v_asciiSym_3429_){
_start:
{
lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v_str_3434_; lean_object* v_startInclusive_3435_; lean_object* v_endExclusive_3436_; lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3453_; 
v___x_3430_ = lean_unsigned_to_nat(0u);
v___x_3431_ = lean_string_utf8_byte_size(v_sym_3428_);
v___x_3432_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3432_, 0, v_sym_3428_);
lean_ctor_set(v___x_3432_, 1, v___x_3430_);
lean_ctor_set(v___x_3432_, 2, v___x_3431_);
v___x_3433_ = l_String_Slice_trimAscii(v___x_3432_);
v_str_3434_ = lean_ctor_get(v___x_3433_, 0);
v_startInclusive_3435_ = lean_ctor_get(v___x_3433_, 1);
v_endExclusive_3436_ = lean_ctor_get(v___x_3433_, 2);
v_isSharedCheck_3453_ = !lean_is_exclusive(v___x_3433_);
if (v_isSharedCheck_3453_ == 0)
{
v___x_3438_ = v___x_3433_;
v_isShared_3439_ = v_isSharedCheck_3453_;
goto v_resetjp_3437_;
}
else
{
lean_inc(v_endExclusive_3436_);
lean_inc(v_startInclusive_3435_);
lean_inc(v_str_3434_);
lean_dec(v___x_3433_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3453_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
lean_object* v___x_3440_; lean_object* v___x_3442_; 
v___x_3440_ = lean_string_utf8_byte_size(v_asciiSym_3429_);
if (v_isShared_3439_ == 0)
{
lean_ctor_set(v___x_3438_, 2, v___x_3440_);
lean_ctor_set(v___x_3438_, 1, v___x_3430_);
lean_ctor_set(v___x_3438_, 0, v_asciiSym_3429_);
v___x_3442_ = v___x_3438_;
goto v_reusejp_3441_;
}
else
{
lean_object* v_reuseFailAlloc_3452_; 
v_reuseFailAlloc_3452_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3452_, 0, v_asciiSym_3429_);
lean_ctor_set(v_reuseFailAlloc_3452_, 1, v___x_3430_);
lean_ctor_set(v_reuseFailAlloc_3452_, 2, v___x_3440_);
v___x_3442_ = v_reuseFailAlloc_3452_;
goto v_reusejp_3441_;
}
v_reusejp_3441_:
{
lean_object* v___x_3443_; lean_object* v_str_3444_; lean_object* v_startInclusive_3445_; lean_object* v_endExclusive_3446_; lean_object* v_sym_3447_; lean_object* v_asciiSym_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; 
v___x_3443_ = l_String_Slice_trimAscii(v___x_3442_);
v_str_3444_ = lean_ctor_get(v___x_3443_, 0);
lean_inc_ref(v_str_3444_);
v_startInclusive_3445_ = lean_ctor_get(v___x_3443_, 1);
lean_inc(v_startInclusive_3445_);
v_endExclusive_3446_ = lean_ctor_get(v___x_3443_, 2);
lean_inc(v_endExclusive_3446_);
lean_dec_ref(v___x_3443_);
v_sym_3447_ = lean_string_utf8_extract_fast(v_str_3434_, v_startInclusive_3435_, v_endExclusive_3436_);
lean_dec(v_endExclusive_3436_);
lean_dec(v_startInclusive_3435_);
lean_dec_ref(v_str_3434_);
v_asciiSym_3448_ = lean_string_utf8_extract_fast(v_str_3444_, v_startInclusive_3445_, v_endExclusive_3446_);
lean_dec(v_endExclusive_3446_);
lean_dec(v_startInclusive_3445_);
lean_dec_ref(v_str_3444_);
lean_inc_ref(v_asciiSym_3448_);
lean_inc_ref(v_sym_3447_);
v___x_3449_ = l_Lean_Parser_unicodeSymbolInfo(v_sym_3447_, v_asciiSym_3448_);
v___x_3450_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolFn), 4, 2);
lean_closure_set(v___x_3450_, 0, v_sym_3447_);
lean_closure_set(v___x_3450_, 1, v_asciiSym_3448_);
v___x_3451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3451_, 0, v___x_3449_);
lean_ctor_set(v___x_3451_, 1, v___x_3450_);
return v___x_3451_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot(lean_object* v_sym_3454_, lean_object* v_asciiSym_3455_, uint8_t v_preserveForPP_3456_){
_start:
{
lean_object* v___x_3457_; 
v___x_3457_ = l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(v_sym_3454_, v_asciiSym_3455_);
return v___x_3457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot___boxed(lean_object* v_sym_3458_, lean_object* v_asciiSym_3459_, lean_object* v_preserveForPP_3460_){
_start:
{
uint8_t v_preserveForPP_boxed_3461_; lean_object* v_res_3462_; 
v_preserveForPP_boxed_3461_ = lean_unbox(v_preserveForPP_3460_);
v_res_3462_ = l_Lean_Parser_unicodeSymbolNoAntiquot(v_sym_3458_, v_asciiSym_3459_, v_preserveForPP_boxed_3461_);
return v_res_3462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAtomicInfo(lean_object* v_k_3463_){
_start:
{
lean_object* v___f_3464_; lean_object* v___f_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; 
v___f_3464_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__0));
v___f_3465_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3466_ = lean_box(0);
v___x_3467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3467_, 0, v_k_3463_);
lean_ctor_set(v___x_3467_, 1, v___x_3466_);
v___x_3468_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3468_, 0, v___x_3467_);
v___x_3469_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3469_, 0, v___f_3464_);
lean_ctor_set(v___x_3469_, 1, v___f_3465_);
lean_ctor_set(v___x_3469_, 2, v___x_3468_);
return v___x_3469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_expectTokenFn(lean_object* v_k_3470_, lean_object* v_desc_3471_, lean_object* v_c_3472_, lean_object* v_s_3473_){
_start:
{
lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v_s_3476_; lean_object* v_stxStack_3477_; lean_object* v_errorMsg_3478_; lean_object* v___x_3479_; uint8_t v___x_3480_; 
v___x_3474_ = lean_box(0);
lean_inc_ref(v_desc_3471_);
v___x_3475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3475_, 0, v_desc_3471_);
lean_ctor_set(v___x_3475_, 1, v___x_3474_);
v_s_3476_ = l_Lean_Parser_tokenFn(v___x_3475_, v_c_3472_, v_s_3473_);
v_stxStack_3477_ = lean_ctor_get(v_s_3476_, 0);
v_errorMsg_3478_ = lean_ctor_get(v_s_3476_, 4);
v___x_3479_ = lean_box(0);
v___x_3480_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3478_, v___x_3479_);
if (v___x_3480_ == 0)
{
lean_dec_ref(v_desc_3471_);
return v_s_3476_;
}
else
{
lean_object* v___x_3481_; uint8_t v___x_3482_; 
v___x_3481_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3477_);
v___x_3482_ = l_Lean_Syntax_isOfKind(v___x_3481_, v_k_3470_);
if (v___x_3482_ == 0)
{
lean_object* v___x_3483_; lean_object* v___x_3484_; 
v___x_3483_ = lean_unsigned_to_nat(0u);
v___x_3484_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3476_, v_desc_3471_, v___x_3483_);
return v___x_3484_;
}
else
{
lean_dec_ref(v_desc_3471_);
return v_s_3476_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_expectTokenFn___boxed(lean_object* v_k_3485_, lean_object* v_desc_3486_, lean_object* v_c_3487_, lean_object* v_s_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l_Lean_Parser_expectTokenFn(v_k_3485_, v_desc_3486_, v_c_3487_, v_s_3488_);
lean_dec(v_k_3485_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numLitFn(lean_object* v_a_3490_, lean_object* v_a_3491_){
_start:
{
lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; 
v___x_3492_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_3493_ = ((lean_object*)(l_Lean_Parser_numberFnAux___closed__0));
v___x_3494_ = l_Lean_Parser_expectTokenFn(v___x_3492_, v___x_3493_, v_a_3490_, v_a_3491_);
return v___x_3494_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3495_; lean_object* v___x_3496_; 
v___x_3495_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__0));
v___x_3496_ = l_Lean_Parser_mkAtomicInfo(v___x_3495_);
return v___x_3496_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; 
v___x_3497_ = lean_alloc_closure((void*)(l_Lean_Parser_numLitFn), 2, 0);
v___x_3498_ = lean_obj_once(&l_Lean_Parser_numLitNoAntiquot___closed__0, &l_Lean_Parser_numLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_numLitNoAntiquot___closed__0);
v___x_3499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3499_, 0, v___x_3498_);
lean_ctor_set(v___x_3499_, 1, v___x_3497_);
return v___x_3499_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot(void){
_start:
{
lean_object* v___x_3500_; 
v___x_3500_ = lean_obj_once(&l_Lean_Parser_numLitNoAntiquot___closed__1, &l_Lean_Parser_numLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_numLitNoAntiquot___closed__1);
return v___x_3500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexnumFn(lean_object* v_ctx_3504_, lean_object* v_s_3505_){
_start:
{
lean_object* v_pos_3506_; uint8_t v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; 
v_pos_3506_ = lean_ctor_get(v_s_3505_, 2);
lean_inc(v_pos_3506_);
v___x_3507_ = 1;
v___x_3508_ = ((lean_object*)(l_Lean_Parser_hexnumFn___closed__1));
v___x_3509_ = l_Lean_Parser_hexNumberFn(v_pos_3506_, v___x_3507_, v___x_3508_, v_ctx_3504_, v_s_3505_);
return v___x_3509_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3510_; lean_object* v___x_3511_; 
v___x_3510_ = ((lean_object*)(l_Lean_Parser_hexnumFn___closed__0));
v___x_3511_ = l_Lean_Parser_mkAtomicInfo(v___x_3510_);
return v___x_3511_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; 
v___x_3512_ = lean_alloc_closure((void*)(l_Lean_Parser_hexnumFn), 2, 0);
v___x_3513_ = lean_obj_once(&l_Lean_Parser_hexnumNoAntiquot___closed__0, &l_Lean_Parser_hexnumNoAntiquot___closed__0_once, _init_l_Lean_Parser_hexnumNoAntiquot___closed__0);
v___x_3514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3514_, 0, v___x_3513_);
lean_ctor_set(v___x_3514_, 1, v___x_3512_);
return v___x_3514_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot(void){
_start:
{
lean_object* v___x_3515_; 
v___x_3515_ = lean_obj_once(&l_Lean_Parser_hexnumNoAntiquot___closed__1, &l_Lean_Parser_hexnumNoAntiquot___closed__1_once, _init_l_Lean_Parser_hexnumNoAntiquot___closed__1);
return v___x_3515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_scientificLitFn(lean_object* v_a_3517_, lean_object* v_a_3518_){
_start:
{
lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; 
v___x_3519_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1));
v___x_3520_ = ((lean_object*)(l_Lean_Parser_scientificLitFn___closed__0));
v___x_3521_ = l_Lean_Parser_expectTokenFn(v___x_3519_, v___x_3520_, v_a_3517_, v_a_3518_);
return v___x_3521_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3522_; lean_object* v___x_3523_; 
v___x_3522_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__0));
v___x_3523_ = l_Lean_Parser_mkAtomicInfo(v___x_3522_);
return v___x_3523_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; 
v___x_3524_ = lean_alloc_closure((void*)(l_Lean_Parser_scientificLitFn), 2, 0);
v___x_3525_ = lean_obj_once(&l_Lean_Parser_scientificLitNoAntiquot___closed__0, &l_Lean_Parser_scientificLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_scientificLitNoAntiquot___closed__0);
v___x_3526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3526_, 0, v___x_3525_);
lean_ctor_set(v___x_3526_, 1, v___x_3524_);
return v___x_3526_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot(void){
_start:
{
lean_object* v___x_3527_; 
v___x_3527_ = lean_obj_once(&l_Lean_Parser_scientificLitNoAntiquot___closed__1, &l_Lean_Parser_scientificLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_scientificLitNoAntiquot___closed__1);
return v___x_3527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFn(lean_object* v_a_3529_, lean_object* v_a_3530_){
_start:
{
lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3531_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_3532_ = ((lean_object*)(l_Lean_Parser_strLitFn___closed__0));
v___x_3533_ = l_Lean_Parser_expectTokenFn(v___x_3531_, v___x_3532_, v_a_3529_, v_a_3530_);
return v___x_3533_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; 
v___x_3534_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__0));
v___x_3535_ = l_Lean_Parser_mkAtomicInfo(v___x_3534_);
return v___x_3535_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; 
v___x_3536_ = lean_alloc_closure((void*)(l_Lean_Parser_strLitFn), 2, 0);
v___x_3537_ = lean_obj_once(&l_Lean_Parser_strLitNoAntiquot___closed__0, &l_Lean_Parser_strLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_strLitNoAntiquot___closed__0);
v___x_3538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3537_);
lean_ctor_set(v___x_3538_, 1, v___x_3536_);
return v___x_3538_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot(void){
_start:
{
lean_object* v___x_3539_; 
v___x_3539_ = lean_obj_once(&l_Lean_Parser_strLitNoAntiquot___closed__1, &l_Lean_Parser_strLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_strLitNoAntiquot___closed__1);
return v___x_3539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_charLitFn(lean_object* v_a_3541_, lean_object* v_a_3542_){
_start:
{
lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; 
v___x_3543_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__2));
v___x_3544_ = ((lean_object*)(l_Lean_Parser_charLitFn___closed__0));
v___x_3545_ = l_Lean_Parser_expectTokenFn(v___x_3543_, v___x_3544_, v_a_3541_, v_a_3542_);
return v___x_3545_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3546_; lean_object* v___x_3547_; 
v___x_3546_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__1));
v___x_3547_ = l_Lean_Parser_mkAtomicInfo(v___x_3546_);
return v___x_3547_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; 
v___x_3548_ = lean_alloc_closure((void*)(l_Lean_Parser_charLitFn), 2, 0);
v___x_3549_ = lean_obj_once(&l_Lean_Parser_charLitNoAntiquot___closed__0, &l_Lean_Parser_charLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_charLitNoAntiquot___closed__0);
v___x_3550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3550_, 0, v___x_3549_);
lean_ctor_set(v___x_3550_, 1, v___x_3548_);
return v___x_3550_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot(void){
_start:
{
lean_object* v___x_3551_; 
v___x_3551_ = lean_obj_once(&l_Lean_Parser_charLitNoAntiquot___closed__1, &l_Lean_Parser_charLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_charLitNoAntiquot___closed__1);
return v___x_3551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitFn(lean_object* v_a_3553_, lean_object* v_a_3554_){
_start:
{
lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; 
v___x_3555_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__3));
v___x_3556_ = ((lean_object*)(l_Lean_Parser_byteStrLitFn___closed__0));
v___x_3557_ = l_Lean_Parser_expectTokenFn(v___x_3555_, v___x_3556_, v_a_3553_, v_a_3554_);
return v___x_3557_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3558_; lean_object* v___x_3559_; 
v___x_3558_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__2));
v___x_3559_ = l_Lean_Parser_mkAtomicInfo(v___x_3558_);
return v___x_3559_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; 
v___x_3560_ = lean_alloc_closure((void*)(l_Lean_Parser_byteStrLitFn), 2, 0);
v___x_3561_ = lean_obj_once(&l_Lean_Parser_byteStrLitNoAntiquot___closed__0, &l_Lean_Parser_byteStrLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__0);
v___x_3562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3562_, 0, v___x_3561_);
lean_ctor_set(v___x_3562_, 1, v___x_3560_);
return v___x_3562_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot(void){
_start:
{
lean_object* v___x_3563_; 
v___x_3563_ = lean_obj_once(&l_Lean_Parser_byteStrLitNoAntiquot___closed__1, &l_Lean_Parser_byteStrLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__1);
return v___x_3563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nameLitFn(lean_object* v_a_3568_, lean_object* v_a_3569_){
_start:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3570_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__1));
v___x_3571_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__2));
v___x_3572_ = l_Lean_Parser_expectTokenFn(v___x_3570_, v___x_3571_, v_a_3568_, v_a_3569_);
return v___x_3572_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3573_; lean_object* v___x_3574_; 
v___x_3573_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__0));
v___x_3574_ = l_Lean_Parser_mkAtomicInfo(v___x_3573_);
return v___x_3574_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; 
v___x_3575_ = lean_alloc_closure((void*)(l_Lean_Parser_nameLitFn), 2, 0);
v___x_3576_ = lean_obj_once(&l_Lean_Parser_nameLitNoAntiquot___closed__0, &l_Lean_Parser_nameLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_nameLitNoAntiquot___closed__0);
v___x_3577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3577_, 0, v___x_3576_);
lean_ctor_set(v___x_3577_, 1, v___x_3575_);
return v___x_3577_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot(void){
_start:
{
lean_object* v___x_3578_; 
v___x_3578_ = lean_obj_once(&l_Lean_Parser_nameLitNoAntiquot___closed__1, &l_Lean_Parser_nameLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_nameLitNoAntiquot___closed__1);
return v___x_3578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFn(lean_object* v_c_3582_, lean_object* v_s_3583_){
_start:
{
lean_object* v_toCacheableParserContext_3584_; lean_object* v_forbiddenTks_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; uint8_t v___x_3588_; 
v_toCacheableParserContext_3584_ = lean_ctor_get(v_c_3582_, 2);
v_forbiddenTks_3585_ = lean_ctor_get(v_toCacheableParserContext_3584_, 3);
v___x_3586_ = lean_array_get_size(v_forbiddenTks_3585_);
v___x_3587_ = lean_unsigned_to_nat(0u);
v___x_3588_ = lean_nat_dec_eq(v___x_3586_, v___x_3587_);
if (v___x_3588_ == 0)
{
lean_object* v_pos_3589_; lean_object* v_iniSz_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v_s_3593_; lean_object* v_stxStack_3594_; lean_object* v_errorMsg_3595_; lean_object* v___x_3596_; uint8_t v___x_3597_; 
lean_inc_ref(v_forbiddenTks_3585_);
v_pos_3589_ = lean_ctor_get(v_s_3583_, 2);
lean_inc(v_pos_3589_);
v_iniSz_3590_ = l_Lean_Parser_ParserState_stackSize(v_s_3583_);
v___x_3591_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_3592_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v_s_3593_ = l_Lean_Parser_expectTokenFn(v___x_3591_, v___x_3592_, v_c_3582_, v_s_3583_);
v_stxStack_3594_ = lean_ctor_get(v_s_3593_, 0);
v_errorMsg_3595_ = lean_ctor_get(v_s_3593_, 4);
v___x_3596_ = lean_box(0);
v___x_3597_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3595_, v___x_3596_);
if (v___x_3597_ == 0)
{
lean_dec(v_iniSz_3590_);
lean_dec(v_pos_3589_);
lean_dec_ref(v_forbiddenTks_3585_);
return v_s_3593_;
}
else
{
lean_object* v___x_3598_; 
v___x_3598_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3594_);
if (lean_obj_tag(v___x_3598_) == 3)
{
lean_object* v_rawVal_3599_; lean_object* v_str_3600_; lean_object* v_startPos_3601_; lean_object* v_stopPos_3602_; lean_object* v___x_3603_; uint8_t v___x_3604_; 
v_rawVal_3599_ = lean_ctor_get(v___x_3598_, 1);
lean_inc_ref(v_rawVal_3599_);
lean_dec_ref_known(v___x_3598_, 4);
v_str_3600_ = lean_ctor_get(v_rawVal_3599_, 0);
lean_inc_ref(v_str_3600_);
v_startPos_3601_ = lean_ctor_get(v_rawVal_3599_, 1);
lean_inc(v_startPos_3601_);
v_stopPos_3602_ = lean_ctor_get(v_rawVal_3599_, 2);
lean_inc(v_stopPos_3602_);
lean_dec_ref(v_rawVal_3599_);
v___x_3603_ = lean_string_utf8_extract(v_str_3600_, v_startPos_3601_, v_stopPos_3602_);
lean_dec(v_stopPos_3602_);
lean_dec(v_startPos_3601_);
lean_dec_ref(v_str_3600_);
v___x_3604_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_3585_, v___x_3603_);
lean_dec_ref(v___x_3603_);
lean_dec_ref(v_forbiddenTks_3585_);
if (v___x_3604_ == 0)
{
lean_dec(v_iniSz_3590_);
lean_dec(v_pos_3589_);
return v_s_3593_;
}
else
{
lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
v___x_3605_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__1));
v___x_3606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3606_, 0, v_iniSz_3590_);
v___x_3607_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_3593_, v___x_3605_, v_pos_3589_, v___x_3606_);
lean_dec_ref_known(v___x_3606_, 1);
return v___x_3607_;
}
}
else
{
lean_dec(v___x_3598_);
lean_dec(v_iniSz_3590_);
lean_dec(v_pos_3589_);
lean_dec_ref(v_forbiddenTks_3585_);
return v_s_3593_;
}
}
}
else
{
lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; 
v___x_3608_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_3609_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v___x_3610_ = l_Lean_Parser_expectTokenFn(v___x_3608_, v___x_3609_, v_c_3582_, v_s_3583_);
return v___x_3610_;
}
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3611_; lean_object* v___x_3612_; 
v___x_3611_ = ((lean_object*)(l_Lean_Parser_nonReservedSymbolInfo___closed__0));
v___x_3612_ = l_Lean_Parser_mkAtomicInfo(v___x_3611_);
return v___x_3612_;
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; 
v___x_3613_ = lean_alloc_closure((void*)(l_Lean_Parser_identFn), 2, 0);
v___x_3614_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__0, &l_Lean_Parser_identNoAntiquot___closed__0_once, _init_l_Lean_Parser_identNoAntiquot___closed__0);
v___x_3615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3615_, 0, v___x_3614_);
lean_ctor_set(v___x_3615_, 1, v___x_3613_);
return v___x_3615_;
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot(void){
_start:
{
lean_object* v___x_3616_; 
v___x_3616_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__1, &l_Lean_Parser_identNoAntiquot___closed__1_once, _init_l_Lean_Parser_identNoAntiquot___closed__1);
return v___x_3616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identEqFn(lean_object* v_id_3628_, lean_object* v_c_3629_, lean_object* v_s_3630_){
_start:
{
lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v_s_3633_; lean_object* v_stxStack_3634_; lean_object* v_errorMsg_3635_; lean_object* v___x_3636_; uint8_t v___x_3637_; 
v___x_3631_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v___x_3632_ = ((lean_object*)(l_Lean_Parser_identEqFn___closed__0));
v_s_3633_ = l_Lean_Parser_tokenFn(v___x_3632_, v_c_3629_, v_s_3630_);
v_stxStack_3634_ = lean_ctor_get(v_s_3633_, 0);
v_errorMsg_3635_ = lean_ctor_get(v_s_3633_, 4);
v___x_3636_ = lean_box(0);
v___x_3637_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3635_, v___x_3636_);
if (v___x_3637_ == 0)
{
lean_dec(v_id_3628_);
return v_s_3633_;
}
else
{
lean_object* v___x_3638_; 
v___x_3638_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3634_);
if (lean_obj_tag(v___x_3638_) == 3)
{
lean_object* v_val_3639_; uint8_t v___x_3640_; 
v_val_3639_ = lean_ctor_get(v___x_3638_, 2);
lean_inc(v_val_3639_);
lean_dec_ref_known(v___x_3638_, 4);
v___x_3640_ = lean_name_eq(v_val_3639_, v_id_3628_);
lean_dec(v_val_3639_);
if (v___x_3640_ == 0)
{
lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3641_ = ((lean_object*)(l_Lean_Parser_identEqFn___closed__1));
v___x_3642_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_3628_, v___x_3637_);
v___x_3643_ = lean_string_append(v___x_3641_, v___x_3642_);
lean_dec_ref(v___x_3642_);
v___x_3644_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3645_ = lean_string_append(v___x_3643_, v___x_3644_);
v___x_3646_ = lean_unsigned_to_nat(0u);
v___x_3647_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3633_, v___x_3645_, v___x_3646_);
return v___x_3647_;
}
else
{
lean_dec(v_id_3628_);
return v_s_3633_;
}
}
else
{
lean_object* v___x_3648_; lean_object* v___x_3649_; 
lean_dec(v___x_3638_);
lean_dec(v_id_3628_);
v___x_3648_ = lean_unsigned_to_nat(0u);
v___x_3649_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3633_, v___x_3631_, v___x_3648_);
return v___x_3649_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identEq(lean_object* v_id_3650_){
_start:
{
lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
v___x_3651_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__0, &l_Lean_Parser_identNoAntiquot___closed__0_once, _init_l_Lean_Parser_identNoAntiquot___closed__0);
v___x_3652_ = lean_alloc_closure((void*)(l_Lean_Parser_identEqFn), 3, 1);
lean_closure_set(v___x_3652_, 0, v_id_3650_);
v___x_3653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3653_, 0, v___x_3651_);
lean_ctor_set(v___x_3653_, 1, v___x_3652_);
return v___x_3653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoFn(lean_object* v_c_3657_, lean_object* v_s_3658_){
_start:
{
lean_object* v_pos_3660_; lean_object* v_str_3661_; lean_object* v_trailing_3662_; lean_object* v_s_3663_; lean_object* v_stxStack_3675_; lean_object* v_pos_3676_; uint8_t v___x_3679_; 
v_stxStack_3675_ = lean_ctor_get(v_s_3658_, 0);
v_pos_3676_ = lean_ctor_get(v_s_3658_, 2);
v___x_3679_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_3675_);
if (v___x_3679_ == 0)
{
lean_object* v_prev_3680_; lean_object* v___x_3681_; 
v_prev_3680_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3675_);
v___x_3681_ = l_Lean_Syntax_getTailInfo(v_prev_3680_);
if (lean_obj_tag(v___x_3681_) == 0)
{
lean_object* v_leading_3682_; lean_object* v_pos_3683_; lean_object* v_trailing_3684_; lean_object* v_endPos_3685_; lean_object* v___x_3687_; uint8_t v_isShared_3688_; uint8_t v_isSharedCheck_3696_; 
v_leading_3682_ = lean_ctor_get(v___x_3681_, 0);
v_pos_3683_ = lean_ctor_get(v___x_3681_, 1);
v_trailing_3684_ = lean_ctor_get(v___x_3681_, 2);
v_endPos_3685_ = lean_ctor_get(v___x_3681_, 3);
v_isSharedCheck_3696_ = !lean_is_exclusive(v___x_3681_);
if (v_isSharedCheck_3696_ == 0)
{
v___x_3687_ = v___x_3681_;
v_isShared_3688_ = v_isSharedCheck_3696_;
goto v_resetjp_3686_;
}
else
{
lean_inc(v_endPos_3685_);
lean_inc(v_trailing_3684_);
lean_inc(v_pos_3683_);
lean_inc(v_leading_3682_);
lean_dec(v___x_3681_);
v___x_3687_ = lean_box(0);
v_isShared_3688_ = v_isSharedCheck_3696_;
goto v_resetjp_3686_;
}
v_resetjp_3686_:
{
lean_object* v_str_3689_; lean_object* v___x_3690_; lean_object* v___x_3692_; 
lean_inc_n(v_endPos_3685_, 2);
v_str_3689_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_3657_, v_endPos_3685_);
v___x_3690_ = l_Lean_Parser_ParserState_popSyntax(v_s_3658_);
lean_inc_ref(v_str_3689_);
if (v_isShared_3688_ == 0)
{
lean_ctor_set(v___x_3687_, 2, v_str_3689_);
v___x_3692_ = v___x_3687_;
goto v_reusejp_3691_;
}
else
{
lean_object* v_reuseFailAlloc_3695_; 
v_reuseFailAlloc_3695_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3695_, 0, v_leading_3682_);
lean_ctor_set(v_reuseFailAlloc_3695_, 1, v_pos_3683_);
lean_ctor_set(v_reuseFailAlloc_3695_, 2, v_str_3689_);
lean_ctor_set(v_reuseFailAlloc_3695_, 3, v_endPos_3685_);
v___x_3692_ = v_reuseFailAlloc_3695_;
goto v_reusejp_3691_;
}
v_reusejp_3691_:
{
lean_object* v___x_3693_; lean_object* v_s_3694_; 
v___x_3693_ = l_Lean_Syntax_setTailInfo(v_prev_3680_, v___x_3692_);
v_s_3694_ = l_Lean_Parser_ParserState_pushSyntax(v___x_3690_, v___x_3693_);
v_pos_3660_ = v_endPos_3685_;
v_str_3661_ = v_str_3689_;
v_trailing_3662_ = v_trailing_3684_;
v_s_3663_ = v_s_3694_;
goto v___jp_3659_;
}
}
}
else
{
lean_inc(v_pos_3676_);
lean_dec(v___x_3681_);
lean_dec(v_prev_3680_);
goto v___jp_3677_;
}
}
else
{
lean_inc(v_pos_3676_);
goto v___jp_3677_;
}
v___jp_3659_:
{
lean_object* v_info_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v_ident_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; 
lean_inc(v_pos_3660_);
lean_inc_ref(v_str_3661_);
v_info_3664_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_3664_, 0, v_str_3661_);
lean_ctor_set(v_info_3664_, 1, v_pos_3660_);
lean_ctor_set(v_info_3664_, 2, v_trailing_3662_);
lean_ctor_set(v_info_3664_, 3, v_pos_3660_);
v___x_3665_ = lean_box(0);
v___x_3666_ = lean_box(0);
v_ident_3667_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_ident_3667_, 0, v_info_3664_);
lean_ctor_set(v_ident_3667_, 1, v_str_3661_);
lean_ctor_set(v_ident_3667_, 2, v___x_3665_);
lean_ctor_set(v_ident_3667_, 3, v___x_3666_);
v___x_3668_ = ((lean_object*)(l_Lean_Parser_hygieneInfoFn___closed__1));
v___x_3669_ = lean_unsigned_to_nat(1u);
v___x_3670_ = lean_mk_empty_array_with_capacity(v___x_3669_);
v___x_3671_ = lean_array_push(v___x_3670_, v_ident_3667_);
v___x_3672_ = lean_box(2);
v___x_3673_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3673_, 0, v___x_3672_);
lean_ctor_set(v___x_3673_, 1, v___x_3668_);
lean_ctor_set(v___x_3673_, 2, v___x_3671_);
v___x_3674_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3663_, v___x_3673_);
return v___x_3674_;
}
v___jp_3677_:
{
lean_object* v_str_3678_; 
lean_inc(v_pos_3676_);
v_str_3678_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_3657_, v_pos_3676_);
lean_inc_ref(v_str_3678_);
v_pos_3660_ = v_pos_3676_;
v_str_3661_ = v_str_3678_;
v_trailing_3662_ = v_str_3678_;
v_s_3663_ = v_s_3658_;
goto v___jp_3659_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoFn___boxed(lean_object* v_c_3697_, lean_object* v_s_3698_){
_start:
{
lean_object* v_res_3699_; 
v_res_3699_ = l_Lean_Parser_hygieneInfoFn(v_c_3697_, v_s_3698_);
lean_dec_ref(v_c_3697_);
return v_res_3699_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; 
v___x_3700_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3701_ = ((lean_object*)(l_Lean_Parser_hygieneInfoFn___closed__1));
v___x_3702_ = l_Lean_Parser_nodeInfo(v___x_3701_, v___x_3700_);
return v___x_3702_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; 
v___x_3703_ = lean_alloc_closure((void*)(l_Lean_Parser_hygieneInfoFn___boxed), 2, 0);
v___x_3704_ = lean_obj_once(&l_Lean_Parser_hygieneInfoNoAntiquot___closed__0, &l_Lean_Parser_hygieneInfoNoAntiquot___closed__0_once, _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__0);
v___x_3705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3705_, 0, v___x_3704_);
lean_ctor_set(v___x_3705_, 1, v___x_3703_);
return v___x_3705_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot(void){
_start:
{
lean_object* v___x_3706_; 
v___x_3706_ = lean_obj_once(&l_Lean_Parser_hygieneInfoNoAntiquot___closed__1, &l_Lean_Parser_hygieneInfoNoAntiquot___closed__1_once, _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__1);
return v___x_3706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepTop(lean_object* v_s_3707_, lean_object* v_startStackSize_3708_){
_start:
{
lean_object* v_node_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; 
v_node_3709_ = l_Lean_Parser_SyntaxStack_back(v_s_3707_);
v___x_3710_ = l_Lean_Parser_SyntaxStack_shrink(v_s_3707_, v_startStackSize_3708_);
v___x_3711_ = l_Lean_Parser_SyntaxStack_push(v___x_3710_, v_node_3709_);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepTop___boxed(lean_object* v_s_3712_, lean_object* v_startStackSize_3713_){
_start:
{
lean_object* v_res_3714_; 
v_res_3714_ = l_Lean_Parser_ParserState_keepTop(v_s_3712_, v_startStackSize_3713_);
lean_dec(v_startStackSize_3713_);
return v_res_3714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepNewError(lean_object* v_s_3715_, lean_object* v_oldStackSize_3716_){
_start:
{
lean_object* v_stxStack_3717_; lean_object* v_lhsPrec_3718_; lean_object* v_pos_3719_; lean_object* v_cache_3720_; lean_object* v_errorMsg_3721_; lean_object* v_recoveredErrors_3722_; lean_object* v___x_3724_; uint8_t v_isShared_3725_; uint8_t v_isSharedCheck_3730_; 
v_stxStack_3717_ = lean_ctor_get(v_s_3715_, 0);
v_lhsPrec_3718_ = lean_ctor_get(v_s_3715_, 1);
v_pos_3719_ = lean_ctor_get(v_s_3715_, 2);
v_cache_3720_ = lean_ctor_get(v_s_3715_, 3);
v_errorMsg_3721_ = lean_ctor_get(v_s_3715_, 4);
v_recoveredErrors_3722_ = lean_ctor_get(v_s_3715_, 5);
v_isSharedCheck_3730_ = !lean_is_exclusive(v_s_3715_);
if (v_isSharedCheck_3730_ == 0)
{
v___x_3724_ = v_s_3715_;
v_isShared_3725_ = v_isSharedCheck_3730_;
goto v_resetjp_3723_;
}
else
{
lean_inc(v_recoveredErrors_3722_);
lean_inc(v_errorMsg_3721_);
lean_inc(v_cache_3720_);
lean_inc(v_pos_3719_);
lean_inc(v_lhsPrec_3718_);
lean_inc(v_stxStack_3717_);
lean_dec(v_s_3715_);
v___x_3724_ = lean_box(0);
v_isShared_3725_ = v_isSharedCheck_3730_;
goto v_resetjp_3723_;
}
v_resetjp_3723_:
{
lean_object* v___x_3726_; lean_object* v___x_3728_; 
v___x_3726_ = l_Lean_Parser_ParserState_keepTop(v_stxStack_3717_, v_oldStackSize_3716_);
if (v_isShared_3725_ == 0)
{
lean_ctor_set(v___x_3724_, 0, v___x_3726_);
v___x_3728_ = v___x_3724_;
goto v_reusejp_3727_;
}
else
{
lean_object* v_reuseFailAlloc_3729_; 
v_reuseFailAlloc_3729_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3729_, 0, v___x_3726_);
lean_ctor_set(v_reuseFailAlloc_3729_, 1, v_lhsPrec_3718_);
lean_ctor_set(v_reuseFailAlloc_3729_, 2, v_pos_3719_);
lean_ctor_set(v_reuseFailAlloc_3729_, 3, v_cache_3720_);
lean_ctor_set(v_reuseFailAlloc_3729_, 4, v_errorMsg_3721_);
lean_ctor_set(v_reuseFailAlloc_3729_, 5, v_recoveredErrors_3722_);
v___x_3728_ = v_reuseFailAlloc_3729_;
goto v_reusejp_3727_;
}
v_reusejp_3727_:
{
return v___x_3728_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepNewError___boxed(lean_object* v_s_3731_, lean_object* v_oldStackSize_3732_){
_start:
{
lean_object* v_res_3733_; 
v_res_3733_ = l_Lean_Parser_ParserState_keepNewError(v_s_3731_, v_oldStackSize_3732_);
lean_dec(v_oldStackSize_3732_);
return v_res_3733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepPrevError(lean_object* v_s_3734_, lean_object* v_oldStackSize_3735_, lean_object* v_oldStopPos_3736_, lean_object* v_oldError_3737_, lean_object* v_oldLhsPrec_3738_){
_start:
{
lean_object* v_stxStack_3739_; lean_object* v_cache_3740_; lean_object* v_recoveredErrors_3741_; lean_object* v___x_3743_; uint8_t v_isShared_3744_; uint8_t v_isSharedCheck_3749_; 
v_stxStack_3739_ = lean_ctor_get(v_s_3734_, 0);
v_cache_3740_ = lean_ctor_get(v_s_3734_, 3);
v_recoveredErrors_3741_ = lean_ctor_get(v_s_3734_, 5);
v_isSharedCheck_3749_ = !lean_is_exclusive(v_s_3734_);
if (v_isSharedCheck_3749_ == 0)
{
lean_object* v_unused_3750_; lean_object* v_unused_3751_; lean_object* v_unused_3752_; 
v_unused_3750_ = lean_ctor_get(v_s_3734_, 4);
lean_dec(v_unused_3750_);
v_unused_3751_ = lean_ctor_get(v_s_3734_, 2);
lean_dec(v_unused_3751_);
v_unused_3752_ = lean_ctor_get(v_s_3734_, 1);
lean_dec(v_unused_3752_);
v___x_3743_ = v_s_3734_;
v_isShared_3744_ = v_isSharedCheck_3749_;
goto v_resetjp_3742_;
}
else
{
lean_inc(v_recoveredErrors_3741_);
lean_inc(v_cache_3740_);
lean_inc(v_stxStack_3739_);
lean_dec(v_s_3734_);
v___x_3743_ = lean_box(0);
v_isShared_3744_ = v_isSharedCheck_3749_;
goto v_resetjp_3742_;
}
v_resetjp_3742_:
{
lean_object* v___x_3745_; lean_object* v___x_3747_; 
v___x_3745_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_3739_, v_oldStackSize_3735_);
if (v_isShared_3744_ == 0)
{
lean_ctor_set(v___x_3743_, 4, v_oldError_3737_);
lean_ctor_set(v___x_3743_, 2, v_oldStopPos_3736_);
lean_ctor_set(v___x_3743_, 1, v_oldLhsPrec_3738_);
lean_ctor_set(v___x_3743_, 0, v___x_3745_);
v___x_3747_ = v___x_3743_;
goto v_reusejp_3746_;
}
else
{
lean_object* v_reuseFailAlloc_3748_; 
v_reuseFailAlloc_3748_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3748_, 0, v___x_3745_);
lean_ctor_set(v_reuseFailAlloc_3748_, 1, v_oldLhsPrec_3738_);
lean_ctor_set(v_reuseFailAlloc_3748_, 2, v_oldStopPos_3736_);
lean_ctor_set(v_reuseFailAlloc_3748_, 3, v_cache_3740_);
lean_ctor_set(v_reuseFailAlloc_3748_, 4, v_oldError_3737_);
lean_ctor_set(v_reuseFailAlloc_3748_, 5, v_recoveredErrors_3741_);
v___x_3747_ = v_reuseFailAlloc_3748_;
goto v_reusejp_3746_;
}
v_reusejp_3746_:
{
return v___x_3747_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepPrevError___boxed(lean_object* v_s_3753_, lean_object* v_oldStackSize_3754_, lean_object* v_oldStopPos_3755_, lean_object* v_oldError_3756_, lean_object* v_oldLhsPrec_3757_){
_start:
{
lean_object* v_res_3758_; 
v_res_3758_ = l_Lean_Parser_ParserState_keepPrevError(v_s_3753_, v_oldStackSize_3754_, v_oldStopPos_3755_, v_oldError_3756_, v_oldLhsPrec_3757_);
lean_dec(v_oldStackSize_3754_);
return v_res_3758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mergeErrors(lean_object* v_s_3759_, lean_object* v_oldStackSize_3760_, lean_object* v_oldError_3761_){
_start:
{
lean_object* v_stxStack_3762_; lean_object* v_lhsPrec_3763_; lean_object* v_pos_3764_; lean_object* v_cache_3765_; lean_object* v_errorMsg_3766_; lean_object* v_recoveredErrors_3767_; lean_object* v___y_3769_; 
v_stxStack_3762_ = lean_ctor_get(v_s_3759_, 0);
v_lhsPrec_3763_ = lean_ctor_get(v_s_3759_, 1);
v_pos_3764_ = lean_ctor_get(v_s_3759_, 2);
v_cache_3765_ = lean_ctor_get(v_s_3759_, 3);
v_errorMsg_3766_ = lean_ctor_get(v_s_3759_, 4);
v_recoveredErrors_3767_ = lean_ctor_get(v_s_3759_, 5);
if (lean_obj_tag(v_errorMsg_3766_) == 1)
{
lean_object* v_val_3773_; uint8_t v___x_3774_; 
lean_inc_ref(v_errorMsg_3766_);
lean_inc_ref(v_recoveredErrors_3767_);
lean_inc_ref(v_cache_3765_);
lean_inc(v_pos_3764_);
lean_inc(v_lhsPrec_3763_);
lean_inc_ref(v_stxStack_3762_);
lean_dec_ref(v_s_3759_);
v_val_3773_ = lean_ctor_get(v_errorMsg_3766_, 0);
lean_inc(v_val_3773_);
lean_dec_ref_known(v_errorMsg_3766_, 1);
v___x_3774_ = l_Lean_Parser_instBEqError_beq(v_oldError_3761_, v_val_3773_);
if (v___x_3774_ == 0)
{
lean_object* v___x_3775_; 
v___x_3775_ = l_Lean_Parser_Error_merge(v_oldError_3761_, v_val_3773_);
v___y_3769_ = v___x_3775_;
goto v___jp_3768_;
}
else
{
lean_dec_ref(v_oldError_3761_);
v___y_3769_ = v_val_3773_;
goto v___jp_3768_;
}
}
else
{
lean_dec_ref(v_oldError_3761_);
return v_s_3759_;
}
v___jp_3768_:
{
lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; 
v___x_3770_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_3762_, v_oldStackSize_3760_);
v___x_3771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3771_, 0, v___y_3769_);
v___x_3772_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3772_, 0, v___x_3770_);
lean_ctor_set(v___x_3772_, 1, v_lhsPrec_3763_);
lean_ctor_set(v___x_3772_, 2, v_pos_3764_);
lean_ctor_set(v___x_3772_, 3, v_cache_3765_);
lean_ctor_set(v___x_3772_, 4, v___x_3771_);
lean_ctor_set(v___x_3772_, 5, v_recoveredErrors_3767_);
return v___x_3772_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mergeErrors___boxed(lean_object* v_s_3776_, lean_object* v_oldStackSize_3777_, lean_object* v_oldError_3778_){
_start:
{
lean_object* v_res_3779_; 
v_res_3779_ = l_Lean_Parser_ParserState_mergeErrors(v_s_3776_, v_oldStackSize_3777_, v_oldError_3778_);
lean_dec(v_oldStackSize_3777_);
return v_res_3779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepLatest(lean_object* v_s_3780_, lean_object* v_startStackSize_3781_){
_start:
{
lean_object* v_stxStack_3782_; lean_object* v_lhsPrec_3783_; lean_object* v_pos_3784_; lean_object* v_cache_3785_; lean_object* v_recoveredErrors_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3795_; 
v_stxStack_3782_ = lean_ctor_get(v_s_3780_, 0);
v_lhsPrec_3783_ = lean_ctor_get(v_s_3780_, 1);
v_pos_3784_ = lean_ctor_get(v_s_3780_, 2);
v_cache_3785_ = lean_ctor_get(v_s_3780_, 3);
v_recoveredErrors_3786_ = lean_ctor_get(v_s_3780_, 5);
v_isSharedCheck_3795_ = !lean_is_exclusive(v_s_3780_);
if (v_isSharedCheck_3795_ == 0)
{
lean_object* v_unused_3796_; 
v_unused_3796_ = lean_ctor_get(v_s_3780_, 4);
lean_dec(v_unused_3796_);
v___x_3788_ = v_s_3780_;
v_isShared_3789_ = v_isSharedCheck_3795_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_recoveredErrors_3786_);
lean_inc(v_cache_3785_);
lean_inc(v_pos_3784_);
lean_inc(v_lhsPrec_3783_);
lean_inc(v_stxStack_3782_);
lean_dec(v_s_3780_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3795_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3793_; 
v___x_3790_ = l_Lean_Parser_ParserState_keepTop(v_stxStack_3782_, v_startStackSize_3781_);
v___x_3791_ = lean_box(0);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 4, v___x_3791_);
lean_ctor_set(v___x_3788_, 0, v___x_3790_);
v___x_3793_ = v___x_3788_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v___x_3790_);
lean_ctor_set(v_reuseFailAlloc_3794_, 1, v_lhsPrec_3783_);
lean_ctor_set(v_reuseFailAlloc_3794_, 2, v_pos_3784_);
lean_ctor_set(v_reuseFailAlloc_3794_, 3, v_cache_3785_);
lean_ctor_set(v_reuseFailAlloc_3794_, 4, v___x_3791_);
lean_ctor_set(v_reuseFailAlloc_3794_, 5, v_recoveredErrors_3786_);
v___x_3793_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
return v___x_3793_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepLatest___boxed(lean_object* v_s_3797_, lean_object* v_startStackSize_3798_){
_start:
{
lean_object* v_res_3799_; 
v_res_3799_ = l_Lean_Parser_ParserState_keepLatest(v_s_3797_, v_startStackSize_3798_);
lean_dec(v_startStackSize_3798_);
return v_res_3799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_replaceLongest(lean_object* v_s_3800_, lean_object* v_startStackSize_3801_){
_start:
{
lean_object* v___x_3802_; 
v___x_3802_ = l_Lean_Parser_ParserState_keepLatest(v_s_3800_, v_startStackSize_3801_);
return v___x_3802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_replaceLongest___boxed(lean_object* v_s_3803_, lean_object* v_startStackSize_3804_){
_start:
{
lean_object* v_res_3805_; 
v_res_3805_ = l_Lean_Parser_ParserState_replaceLongest(v_s_3803_, v_startStackSize_3804_);
lean_dec(v_startStackSize_3804_);
return v_res_3805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_invalidLongestMatchParser(lean_object* v_s_3807_){
_start:
{
lean_object* v___x_3808_; lean_object* v___x_3809_; 
v___x_3808_ = ((lean_object*)(l_Lean_Parser_invalidLongestMatchParser___closed__0));
v___x_3809_ = l_Lean_Parser_ParserState_mkError(v_s_3807_, v___x_3808_);
return v___x_3809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_runLongestMatchParser(lean_object* v_left_x3f_3810_, lean_object* v_startLhsPrec_3811_, lean_object* v_p_3812_, lean_object* v_c_3813_, lean_object* v_s_3814_){
_start:
{
lean_object* v___y_3816_; lean_object* v_s_3817_; lean_object* v_stxStack_3830_; lean_object* v_pos_3831_; lean_object* v_cache_3832_; lean_object* v_errorMsg_3833_; lean_object* v_recoveredErrors_3834_; lean_object* v___x_3836_; uint8_t v_isShared_3837_; uint8_t v_isSharedCheck_3847_; 
v_stxStack_3830_ = lean_ctor_get(v_s_3814_, 0);
v_pos_3831_ = lean_ctor_get(v_s_3814_, 2);
v_cache_3832_ = lean_ctor_get(v_s_3814_, 3);
v_errorMsg_3833_ = lean_ctor_get(v_s_3814_, 4);
v_recoveredErrors_3834_ = lean_ctor_get(v_s_3814_, 5);
v_isSharedCheck_3847_ = !lean_is_exclusive(v_s_3814_);
if (v_isSharedCheck_3847_ == 0)
{
lean_object* v_unused_3848_; 
v_unused_3848_ = lean_ctor_get(v_s_3814_, 1);
lean_dec(v_unused_3848_);
v___x_3836_ = v_s_3814_;
v_isShared_3837_ = v_isSharedCheck_3847_;
goto v_resetjp_3835_;
}
else
{
lean_inc(v_recoveredErrors_3834_);
lean_inc(v_errorMsg_3833_);
lean_inc(v_cache_3832_);
lean_inc(v_pos_3831_);
lean_inc(v_stxStack_3830_);
lean_dec(v_s_3814_);
v___x_3836_ = lean_box(0);
v_isShared_3837_ = v_isSharedCheck_3847_;
goto v_resetjp_3835_;
}
v___jp_3815_:
{
lean_object* v_s_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; uint8_t v___x_3822_; 
v_s_3818_ = lean_apply_2(v_p_3812_, v_c_3813_, v_s_3817_);
v___x_3819_ = l_Lean_Parser_ParserState_stackSize(v_s_3818_);
v___x_3820_ = lean_unsigned_to_nat(1u);
v___x_3821_ = lean_nat_add(v___y_3816_, v___x_3820_);
v___x_3822_ = lean_nat_dec_eq(v___x_3819_, v___x_3821_);
lean_dec(v___x_3821_);
lean_dec(v___x_3819_);
if (v___x_3822_ == 0)
{
lean_object* v_errorMsg_3823_; lean_object* v___x_3824_; uint8_t v___x_3825_; 
v_errorMsg_3823_ = lean_ctor_get(v_s_3818_, 4);
lean_inc(v_errorMsg_3823_);
v___x_3824_ = lean_box(0);
v___x_3825_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3823_, v___x_3824_);
lean_dec(v_errorMsg_3823_);
if (v___x_3825_ == 0)
{
lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; 
v___x_3826_ = l_Lean_Parser_ParserState_shrinkStack(v_s_3818_, v___y_3816_);
lean_dec(v___y_3816_);
v___x_3827_ = lean_box(0);
v___x_3828_ = l_Lean_Parser_ParserState_pushSyntax(v___x_3826_, v___x_3827_);
return v___x_3828_;
}
else
{
lean_object* v___x_3829_; 
lean_dec(v___y_3816_);
v___x_3829_ = l_Lean_Parser_invalidLongestMatchParser(v_s_3818_);
return v___x_3829_;
}
}
else
{
lean_dec(v___y_3816_);
return v_s_3818_;
}
}
v_resetjp_3835_:
{
lean_object* v___y_3839_; 
if (!lean_is_scalar(v_left_x3f_3810_))
{
v___y_3839_ = v_startLhsPrec_3811_;
goto v___jp_3838_;
}
else
{
lean_object* v___x_3846_; 
lean_dec(v_startLhsPrec_3811_);
v___x_3846_ = l_Lean_Parser_maxPrec;
v___y_3839_ = v___x_3846_;
goto v___jp_3838_;
}
v___jp_3838_:
{
lean_object* v_s_3841_; 
if (v_isShared_3837_ == 0)
{
lean_ctor_set(v___x_3836_, 1, v___y_3839_);
v_s_3841_ = v___x_3836_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3845_; 
v_reuseFailAlloc_3845_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3845_, 0, v_stxStack_3830_);
lean_ctor_set(v_reuseFailAlloc_3845_, 1, v___y_3839_);
lean_ctor_set(v_reuseFailAlloc_3845_, 2, v_pos_3831_);
lean_ctor_set(v_reuseFailAlloc_3845_, 3, v_cache_3832_);
lean_ctor_set(v_reuseFailAlloc_3845_, 4, v_errorMsg_3833_);
lean_ctor_set(v_reuseFailAlloc_3845_, 5, v_recoveredErrors_3834_);
v_s_3841_ = v_reuseFailAlloc_3845_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
lean_object* v_startSize_3842_; 
v_startSize_3842_ = l_Lean_Parser_ParserState_stackSize(v_s_3841_);
if (lean_obj_tag(v_left_x3f_3810_) == 1)
{
lean_object* v_val_3843_; lean_object* v_s_3844_; 
v_val_3843_ = lean_ctor_get(v_left_x3f_3810_, 0);
lean_inc(v_val_3843_);
lean_dec_ref_known(v_left_x3f_3810_, 1);
v_s_3844_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3841_, v_val_3843_);
v___y_3816_ = v_startSize_3842_;
v_s_3817_ = v_s_3844_;
goto v___jp_3815_;
}
else
{
lean_dec(v_left_x3f_3810_);
v___y_3816_ = v_startSize_3842_;
v_s_3817_ = v_s_3841_;
goto v___jp_3815_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___lam__0(lean_object* v_s_3849_, lean_object* v_prio_3850_){
_start:
{
lean_object* v_pos_3851_; lean_object* v_errorMsg_3852_; lean_object* v___y_3854_; 
v_pos_3851_ = lean_ctor_get(v_s_3849_, 2);
v_errorMsg_3852_ = lean_ctor_get(v_s_3849_, 4);
if (!lean_is_scalar(v_errorMsg_3852_))
{
lean_object* v___x_3858_; 
v___x_3858_ = lean_unsigned_to_nat(0u);
v___y_3854_ = v___x_3858_;
goto v___jp_3853_;
}
else
{
lean_object* v___x_3857_; 
v___x_3857_ = lean_unsigned_to_nat(1u);
v___y_3854_ = v___x_3857_;
goto v___jp_3853_;
}
v___jp_3853_:
{
lean_object* v___x_3855_; lean_object* v___x_3856_; 
v___x_3855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3855_, 0, v___y_3854_);
lean_ctor_set(v___x_3855_, 1, v_prio_3850_);
lean_inc(v_pos_3851_);
v___x_3856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3856_, 0, v_pos_3851_);
lean_ctor_set(v___x_3856_, 1, v___x_3855_);
return v___x_3856_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___lam__0___boxed(lean_object* v_s_3859_, lean_object* v_prio_3860_){
_start:
{
lean_object* v_res_3861_; 
v_res_3861_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3859_, v_prio_3860_);
lean_dec_ref(v_s_3859_);
return v_res_3861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep(lean_object* v_left_x3f_3862_, lean_object* v_startSize_3863_, lean_object* v_startLhsPrec_3864_, lean_object* v_startPos_3865_, lean_object* v_prevPrio_3866_, lean_object* v_prio_3867_, lean_object* v_p_3868_, lean_object* v_c_3869_, lean_object* v_s_3870_){
_start:
{
lean_object* v_lhsPrec_3871_; lean_object* v_pos_3872_; lean_object* v_errorMsg_3873_; lean_object* v_previousScore_3874_; lean_object* v_fst_3875_; lean_object* v_snd_3876_; lean_object* v___x_3878_; uint8_t v_isShared_3879_; uint8_t v_isSharedCheck_3932_; 
v_lhsPrec_3871_ = lean_ctor_get(v_s_3870_, 1);
lean_inc(v_lhsPrec_3871_);
v_pos_3872_ = lean_ctor_get(v_s_3870_, 2);
lean_inc(v_pos_3872_);
v_errorMsg_3873_ = lean_ctor_get(v_s_3870_, 4);
lean_inc(v_errorMsg_3873_);
lean_inc(v_prevPrio_3866_);
v_previousScore_3874_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3870_, v_prevPrio_3866_);
v_fst_3875_ = lean_ctor_get(v_previousScore_3874_, 0);
v_snd_3876_ = lean_ctor_get(v_previousScore_3874_, 1);
v_isSharedCheck_3932_ = !lean_is_exclusive(v_previousScore_3874_);
if (v_isSharedCheck_3932_ == 0)
{
v___x_3878_ = v_previousScore_3874_;
v_isShared_3879_ = v_isSharedCheck_3932_;
goto v_resetjp_3877_;
}
else
{
lean_inc(v_snd_3876_);
lean_inc(v_fst_3875_);
lean_dec(v_previousScore_3874_);
v___x_3878_ = lean_box(0);
v_isShared_3879_ = v_isSharedCheck_3932_;
goto v_resetjp_3877_;
}
v_resetjp_3877_:
{
lean_object* v_prevSize_3880_; lean_object* v_s_3881_; lean_object* v_s_3882_; lean_object* v___x_3891_; lean_object* v_fst_3892_; lean_object* v_snd_3893_; uint8_t v___x_3894_; 
v_prevSize_3880_ = l_Lean_Parser_ParserState_stackSize(v_s_3870_);
v_s_3881_ = l_Lean_Parser_ParserState_restore(v_s_3870_, v_prevSize_3880_, v_startPos_3865_);
v_s_3882_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_3862_, v_startLhsPrec_3864_, v_p_3868_, v_c_3869_, v_s_3881_);
lean_inc(v_prio_3867_);
v___x_3891_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3882_, v_prio_3867_);
v_fst_3892_ = lean_ctor_get(v___x_3891_, 0);
lean_inc(v_fst_3892_);
v_snd_3893_ = lean_ctor_get(v___x_3891_, 1);
lean_inc(v_snd_3893_);
lean_dec_ref(v___x_3891_);
v___x_3894_ = lean_nat_dec_lt(v_fst_3875_, v_fst_3892_);
if (v___x_3894_ == 0)
{
uint8_t v___x_3895_; 
v___x_3895_ = lean_nat_dec_eq(v_fst_3875_, v_fst_3892_);
lean_dec(v_fst_3892_);
lean_dec(v_fst_3875_);
if (v___x_3895_ == 0)
{
lean_dec(v_snd_3893_);
lean_del_object(v___x_3878_);
lean_dec(v_snd_3876_);
lean_dec(v_prio_3867_);
goto v___jp_3888_;
}
else
{
lean_object* v_fst_3896_; lean_object* v_snd_3897_; lean_object* v_fst_3898_; lean_object* v_snd_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3931_; 
v_fst_3896_ = lean_ctor_get(v_snd_3876_, 0);
lean_inc(v_fst_3896_);
v_snd_3897_ = lean_ctor_get(v_snd_3876_, 1);
lean_inc(v_snd_3897_);
lean_dec(v_snd_3876_);
v_fst_3898_ = lean_ctor_get(v_snd_3893_, 0);
v_snd_3899_ = lean_ctor_get(v_snd_3893_, 1);
v_isSharedCheck_3931_ = !lean_is_exclusive(v_snd_3893_);
if (v_isSharedCheck_3931_ == 0)
{
v___x_3901_ = v_snd_3893_;
v_isShared_3902_ = v_isSharedCheck_3931_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_snd_3899_);
lean_inc(v_fst_3898_);
lean_dec(v_snd_3893_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3931_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
uint8_t v___x_3903_; 
v___x_3903_ = lean_nat_dec_lt(v_fst_3896_, v_fst_3898_);
if (v___x_3903_ == 0)
{
uint8_t v___x_3904_; 
v___x_3904_ = lean_nat_dec_eq(v_fst_3896_, v_fst_3898_);
lean_dec(v_fst_3898_);
lean_dec(v_fst_3896_);
if (v___x_3904_ == 0)
{
lean_del_object(v___x_3901_);
lean_dec(v_snd_3899_);
lean_dec(v_snd_3897_);
lean_del_object(v___x_3878_);
lean_dec(v_prio_3867_);
goto v___jp_3888_;
}
else
{
uint8_t v___x_3905_; 
v___x_3905_ = lean_nat_dec_lt(v_snd_3897_, v_snd_3899_);
if (v___x_3905_ == 0)
{
uint8_t v___x_3906_; 
lean_del_object(v___x_3878_);
v___x_3906_ = lean_nat_dec_eq(v_snd_3897_, v_snd_3899_);
lean_dec(v_snd_3899_);
lean_dec(v_snd_3897_);
if (v___x_3906_ == 0)
{
lean_del_object(v___x_3901_);
lean_dec(v_prio_3867_);
goto v___jp_3888_;
}
else
{
lean_dec(v_pos_3872_);
lean_dec(v_prevPrio_3866_);
if (!lean_is_scalar(v_errorMsg_3873_))
{
lean_object* v_val_3926_; lean_object* v___x_3927_; lean_object* v___x_3929_; 
lean_dec(v_lhsPrec_3871_);
v_val_3926_ = lean_ctor_get(v_errorMsg_3873_, 0);
lean_inc(v_val_3926_);
lean_dec_ref_known(v_errorMsg_3873_, 1);
v___x_3927_ = l_Lean_Parser_ParserState_mergeErrors(v_s_3882_, v_prevSize_3880_, v_val_3926_);
lean_dec(v_prevSize_3880_);
if (v_isShared_3902_ == 0)
{
lean_ctor_set(v___x_3901_, 1, v_prio_3867_);
lean_ctor_set(v___x_3901_, 0, v___x_3927_);
v___x_3929_ = v___x_3901_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3930_; 
v_reuseFailAlloc_3930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3930_, 0, v___x_3927_);
lean_ctor_set(v_reuseFailAlloc_3930_, 1, v_prio_3867_);
v___x_3929_ = v_reuseFailAlloc_3930_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
return v___x_3929_;
}
}
else
{
lean_object* v_stxStack_3907_; lean_object* v_lhsPrec_3908_; lean_object* v_pos_3909_; lean_object* v_cache_3910_; lean_object* v_errorMsg_3911_; lean_object* v_recoveredErrors_3912_; lean_object* v___x_3914_; uint8_t v_isShared_3915_; uint8_t v_isSharedCheck_3925_; 
lean_dec(v_prevSize_3880_);
v_stxStack_3907_ = lean_ctor_get(v_s_3882_, 0);
v_lhsPrec_3908_ = lean_ctor_get(v_s_3882_, 1);
v_pos_3909_ = lean_ctor_get(v_s_3882_, 2);
v_cache_3910_ = lean_ctor_get(v_s_3882_, 3);
v_errorMsg_3911_ = lean_ctor_get(v_s_3882_, 4);
v_recoveredErrors_3912_ = lean_ctor_get(v_s_3882_, 5);
v_isSharedCheck_3925_ = !lean_is_exclusive(v_s_3882_);
if (v_isSharedCheck_3925_ == 0)
{
v___x_3914_ = v_s_3882_;
v_isShared_3915_ = v_isSharedCheck_3925_;
goto v_resetjp_3913_;
}
else
{
lean_inc(v_recoveredErrors_3912_);
lean_inc(v_errorMsg_3911_);
lean_inc(v_cache_3910_);
lean_inc(v_pos_3909_);
lean_inc(v_lhsPrec_3908_);
lean_inc(v_stxStack_3907_);
lean_dec(v_s_3882_);
v___x_3914_ = lean_box(0);
v_isShared_3915_ = v_isSharedCheck_3925_;
goto v_resetjp_3913_;
}
v_resetjp_3913_:
{
lean_object* v___y_3917_; uint8_t v___x_3924_; 
v___x_3924_ = lean_nat_dec_le(v_lhsPrec_3908_, v_lhsPrec_3871_);
if (v___x_3924_ == 0)
{
lean_dec(v_lhsPrec_3908_);
v___y_3917_ = v_lhsPrec_3871_;
goto v___jp_3916_;
}
else
{
lean_dec(v_lhsPrec_3871_);
v___y_3917_ = v_lhsPrec_3908_;
goto v___jp_3916_;
}
v___jp_3916_:
{
lean_object* v___x_3919_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 1, v___y_3917_);
v___x_3919_ = v___x_3914_;
goto v_reusejp_3918_;
}
else
{
lean_object* v_reuseFailAlloc_3923_; 
v_reuseFailAlloc_3923_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3923_, 0, v_stxStack_3907_);
lean_ctor_set(v_reuseFailAlloc_3923_, 1, v___y_3917_);
lean_ctor_set(v_reuseFailAlloc_3923_, 2, v_pos_3909_);
lean_ctor_set(v_reuseFailAlloc_3923_, 3, v_cache_3910_);
lean_ctor_set(v_reuseFailAlloc_3923_, 4, v_errorMsg_3911_);
lean_ctor_set(v_reuseFailAlloc_3923_, 5, v_recoveredErrors_3912_);
v___x_3919_ = v_reuseFailAlloc_3923_;
goto v_reusejp_3918_;
}
v_reusejp_3918_:
{
lean_object* v___x_3921_; 
if (v_isShared_3902_ == 0)
{
lean_ctor_set(v___x_3901_, 1, v_prio_3867_);
lean_ctor_set(v___x_3901_, 0, v___x_3919_);
v___x_3921_ = v___x_3901_;
goto v_reusejp_3920_;
}
else
{
lean_object* v_reuseFailAlloc_3922_; 
v_reuseFailAlloc_3922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3922_, 0, v___x_3919_);
lean_ctor_set(v_reuseFailAlloc_3922_, 1, v_prio_3867_);
v___x_3921_ = v_reuseFailAlloc_3922_;
goto v_reusejp_3920_;
}
v_reusejp_3920_:
{
return v___x_3921_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_3901_);
lean_dec(v_snd_3899_);
lean_dec(v_snd_3897_);
lean_dec(v_prevSize_3880_);
lean_dec(v_errorMsg_3873_);
lean_dec(v_pos_3872_);
lean_dec(v_lhsPrec_3871_);
lean_dec(v_prevPrio_3866_);
goto v___jp_3883_;
}
}
}
else
{
lean_del_object(v___x_3901_);
lean_dec(v_snd_3899_);
lean_dec(v_fst_3898_);
lean_dec(v_snd_3897_);
lean_dec(v_fst_3896_);
lean_dec(v_prevSize_3880_);
lean_dec(v_errorMsg_3873_);
lean_dec(v_pos_3872_);
lean_dec(v_lhsPrec_3871_);
lean_dec(v_prevPrio_3866_);
goto v___jp_3883_;
}
}
}
}
else
{
lean_dec(v_snd_3893_);
lean_dec(v_fst_3892_);
lean_dec(v_prevSize_3880_);
lean_dec(v_snd_3876_);
lean_dec(v_fst_3875_);
lean_dec(v_errorMsg_3873_);
lean_dec(v_pos_3872_);
lean_dec(v_lhsPrec_3871_);
lean_dec(v_prevPrio_3866_);
goto v___jp_3883_;
}
v___jp_3883_:
{
lean_object* v___x_3884_; lean_object* v___x_3886_; 
v___x_3884_ = l_Lean_Parser_ParserState_keepNewError(v_s_3882_, v_startSize_3863_);
if (v_isShared_3879_ == 0)
{
lean_ctor_set(v___x_3878_, 1, v_prio_3867_);
lean_ctor_set(v___x_3878_, 0, v___x_3884_);
v___x_3886_ = v___x_3878_;
goto v_reusejp_3885_;
}
else
{
lean_object* v_reuseFailAlloc_3887_; 
v_reuseFailAlloc_3887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3887_, 0, v___x_3884_);
lean_ctor_set(v_reuseFailAlloc_3887_, 1, v_prio_3867_);
v___x_3886_ = v_reuseFailAlloc_3887_;
goto v_reusejp_3885_;
}
v_reusejp_3885_:
{
return v___x_3886_;
}
}
v___jp_3888_:
{
lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3889_ = l_Lean_Parser_ParserState_keepPrevError(v_s_3882_, v_prevSize_3880_, v_pos_3872_, v_errorMsg_3873_, v_lhsPrec_3871_);
lean_dec(v_prevSize_3880_);
v___x_3890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3890_, 0, v___x_3889_);
lean_ctor_set(v___x_3890_, 1, v_prevPrio_3866_);
return v___x_3890_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___boxed(lean_object* v_left_x3f_3933_, lean_object* v_startSize_3934_, lean_object* v_startLhsPrec_3935_, lean_object* v_startPos_3936_, lean_object* v_prevPrio_3937_, lean_object* v_prio_3938_, lean_object* v_p_3939_, lean_object* v_c_3940_, lean_object* v_s_3941_){
_start:
{
lean_object* v_res_3942_; 
v_res_3942_ = l_Lean_Parser_longestMatchStep(v_left_x3f_3933_, v_startSize_3934_, v_startLhsPrec_3935_, v_startPos_3936_, v_prevPrio_3937_, v_prio_3938_, v_p_3939_, v_c_3940_, v_s_3941_);
lean_dec(v_startSize_3934_);
return v_res_3942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchMkResult(lean_object* v_startSize_3943_, lean_object* v_s_3944_){
_start:
{
lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; uint8_t v___x_3948_; 
v___x_3945_ = lean_unsigned_to_nat(1u);
v___x_3946_ = lean_nat_add(v_startSize_3943_, v___x_3945_);
v___x_3947_ = l_Lean_Parser_ParserState_stackSize(v_s_3944_);
v___x_3948_ = lean_nat_dec_lt(v___x_3946_, v___x_3947_);
lean_dec(v___x_3947_);
lean_dec(v___x_3946_);
if (v___x_3948_ == 0)
{
return v_s_3944_;
}
else
{
lean_object* v___x_3949_; lean_object* v___x_3950_; 
v___x_3949_ = ((lean_object*)(l_Lean_Parser_orelseFnCore___lam__0___closed__1));
v___x_3950_ = l_Lean_Parser_ParserState_mkNode(v_s_3944_, v___x_3949_, v_startSize_3943_);
return v___x_3950_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchMkResult___boxed(lean_object* v_startSize_3951_, lean_object* v_s_3952_){
_start:
{
lean_object* v_res_3953_; 
v_res_3953_ = l_Lean_Parser_longestMatchMkResult(v_startSize_3951_, v_s_3952_);
lean_dec(v_startSize_3951_);
return v_res_3953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(lean_object* v_left_x3f_3954_, lean_object* v_startSize_3955_, lean_object* v_startLhsPrec_3956_, lean_object* v_startPos_3957_, lean_object* v_prevPrio_3958_, lean_object* v_ps_3959_, lean_object* v_a_3960_, lean_object* v_a_3961_){
_start:
{
if (!lean_is_scalar(v_ps_3959_))
{
lean_object* v_head_3963_; lean_object* v_fst_3964_; lean_object* v_tail_3965_; lean_object* v_snd_3966_; lean_object* v_fn_3967_; lean_object* v___x_3968_; lean_object* v_fst_3969_; lean_object* v_snd_3970_; 
v_head_3963_ = lean_ctor_get(v_ps_3959_, 0);
lean_inc(v_head_3963_);
v_fst_3964_ = lean_ctor_get(v_head_3963_, 0);
lean_inc(v_fst_3964_);
v_tail_3965_ = lean_ctor_get(v_ps_3959_, 1);
lean_inc(v_tail_3965_);
lean_dec_ref_known(v_ps_3959_, 2);
v_snd_3966_ = lean_ctor_get(v_head_3963_, 1);
lean_inc(v_snd_3966_);
lean_dec(v_head_3963_);
v_fn_3967_ = lean_ctor_get(v_fst_3964_, 1);
lean_inc_ref(v_fn_3967_);
lean_dec(v_fst_3964_);
lean_inc_ref(v_a_3960_);
lean_inc(v_startPos_3957_);
lean_inc(v_startLhsPrec_3956_);
lean_inc(v_left_x3f_3954_);
v___x_3968_ = l_Lean_Parser_longestMatchStep(v_left_x3f_3954_, v_startSize_3955_, v_startLhsPrec_3956_, v_startPos_3957_, v_prevPrio_3958_, v_snd_3966_, v_fn_3967_, v_a_3960_, v_a_3961_);
v_fst_3969_ = lean_ctor_get(v___x_3968_, 0);
lean_inc(v_fst_3969_);
v_snd_3970_ = lean_ctor_get(v___x_3968_, 1);
lean_inc(v_snd_3970_);
lean_dec_ref(v___x_3968_);
v_prevPrio_3958_ = v_snd_3970_;
v_ps_3959_ = v_tail_3965_;
v_a_3961_ = v_fst_3969_;
goto _start;
}
else
{
lean_object* v___x_3962_; 
lean_dec_ref(v_a_3960_);
lean_dec(v_prevPrio_3958_);
lean_dec(v_startPos_3957_);
lean_dec(v_startLhsPrec_3956_);
lean_dec(v_left_x3f_3954_);
v___x_3962_ = l_Lean_Parser_longestMatchMkResult(v_startSize_3955_, v_a_3961_);
return v___x_3962_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse___boxed(lean_object* v_left_x3f_3972_, lean_object* v_startSize_3973_, lean_object* v_startLhsPrec_3974_, lean_object* v_startPos_3975_, lean_object* v_prevPrio_3976_, lean_object* v_ps_3977_, lean_object* v_a_3978_, lean_object* v_a_3979_){
_start:
{
lean_object* v_res_3980_; 
v_res_3980_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_3972_, v_startSize_3973_, v_startLhsPrec_3974_, v_startPos_3975_, v_prevPrio_3976_, v_ps_3977_, v_a_3978_, v_a_3979_);
lean_dec(v_startSize_3973_);
return v_res_3980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFnAux(lean_object* v_left_x3f_3981_, lean_object* v_startSize_3982_, lean_object* v_startLhsPrec_3983_, lean_object* v_startPos_3984_, lean_object* v_prevPrio_3985_, lean_object* v_ps_3986_, lean_object* v_a_3987_, lean_object* v_a_3988_){
_start:
{
lean_object* v___x_3989_; 
v___x_3989_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_3981_, v_startSize_3982_, v_startLhsPrec_3983_, v_startPos_3984_, v_prevPrio_3985_, v_ps_3986_, v_a_3987_, v_a_3988_);
return v___x_3989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFnAux___boxed(lean_object* v_left_x3f_3990_, lean_object* v_startSize_3991_, lean_object* v_startLhsPrec_3992_, lean_object* v_startPos_3993_, lean_object* v_prevPrio_3994_, lean_object* v_ps_3995_, lean_object* v_a_3996_, lean_object* v_a_3997_){
_start:
{
lean_object* v_res_3998_; 
v_res_3998_ = l_Lean_Parser_longestMatchFnAux(v_left_x3f_3990_, v_startSize_3991_, v_startLhsPrec_3992_, v_startPos_3993_, v_prevPrio_3994_, v_ps_3995_, v_a_3996_, v_a_3997_);
lean_dec(v_startSize_3991_);
return v_res_3998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFn(lean_object* v_left_x3f_4000_, lean_object* v_x_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_){
_start:
{
if (!lean_is_scalar(v_x_4001_))
{
lean_object* v_tail_4006_; 
v_tail_4006_ = lean_ctor_get(v_x_4001_, 1);
if (lean_obj_tag(v_tail_4006_) == 0)
{
lean_object* v_head_4007_; lean_object* v_fst_4008_; lean_object* v_lhsPrec_4009_; lean_object* v_fn_4010_; lean_object* v___x_4011_; 
v_head_4007_ = lean_ctor_get(v_x_4001_, 0);
lean_inc(v_head_4007_);
lean_dec_ref_known(v_x_4001_, 2);
v_fst_4008_ = lean_ctor_get(v_head_4007_, 0);
lean_inc(v_fst_4008_);
lean_dec(v_head_4007_);
v_lhsPrec_4009_ = lean_ctor_get(v_a_4003_, 1);
lean_inc(v_lhsPrec_4009_);
v_fn_4010_ = lean_ctor_get(v_fst_4008_, 1);
lean_inc_ref(v_fn_4010_);
lean_dec(v_fst_4008_);
v___x_4011_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_4000_, v_lhsPrec_4009_, v_fn_4010_, v_a_4002_, v_a_4003_);
return v___x_4011_;
}
else
{
lean_object* v_head_4012_; lean_object* v_fst_4013_; lean_object* v_lhsPrec_4014_; lean_object* v_pos_4015_; lean_object* v_snd_4016_; lean_object* v_fn_4017_; lean_object* v_startSize_4018_; lean_object* v_s_4019_; lean_object* v___x_4020_; 
lean_inc(v_tail_4006_);
v_head_4012_ = lean_ctor_get(v_x_4001_, 0);
lean_inc(v_head_4012_);
lean_dec_ref_known(v_x_4001_, 2);
v_fst_4013_ = lean_ctor_get(v_head_4012_, 0);
lean_inc(v_fst_4013_);
v_lhsPrec_4014_ = lean_ctor_get(v_a_4003_, 1);
lean_inc_n(v_lhsPrec_4014_, 2);
v_pos_4015_ = lean_ctor_get(v_a_4003_, 2);
lean_inc(v_pos_4015_);
v_snd_4016_ = lean_ctor_get(v_head_4012_, 1);
lean_inc(v_snd_4016_);
lean_dec(v_head_4012_);
v_fn_4017_ = lean_ctor_get(v_fst_4013_, 1);
lean_inc_ref(v_fn_4017_);
lean_dec(v_fst_4013_);
v_startSize_4018_ = l_Lean_Parser_ParserState_stackSize(v_a_4003_);
lean_inc_ref(v_a_4002_);
lean_inc(v_left_x3f_4000_);
v_s_4019_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_4000_, v_lhsPrec_4014_, v_fn_4017_, v_a_4002_, v_a_4003_);
v___x_4020_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_4000_, v_startSize_4018_, v_lhsPrec_4014_, v_pos_4015_, v_snd_4016_, v_tail_4006_, v_a_4002_, v_s_4019_);
lean_dec(v_startSize_4018_);
return v___x_4020_;
}
}
else
{
lean_object* v___x_4004_; lean_object* v___x_4005_; 
lean_dec_ref(v_a_4002_);
lean_dec(v_left_x3f_4000_);
v___x_4004_ = ((lean_object*)(l_Lean_Parser_longestMatchFn___closed__0));
v___x_4005_ = l_Lean_Parser_ParserState_mkError(v_a_4003_, v___x_4004_);
return v___x_4005_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_anyOfFn(lean_object* v_x_4022_, lean_object* v_x_4023_, lean_object* v_x_4024_){
_start:
{
if (!lean_is_scalar(v_x_4022_))
{
lean_object* v_tail_4027_; 
v_tail_4027_ = lean_ctor_get(v_x_4022_, 1);
if (lean_obj_tag(v_tail_4027_) == 0)
{
lean_object* v_head_4028_; lean_object* v_fn_4029_; lean_object* v___x_4030_; 
v_head_4028_ = lean_ctor_get(v_x_4022_, 0);
lean_inc(v_head_4028_);
lean_dec_ref_known(v_x_4022_, 2);
v_fn_4029_ = lean_ctor_get(v_head_4028_, 1);
lean_inc_ref(v_fn_4029_);
lean_dec(v_head_4028_);
v___x_4030_ = lean_apply_2(v_fn_4029_, v_x_4023_, v_x_4024_);
return v___x_4030_;
}
else
{
lean_object* v_head_4031_; lean_object* v_fn_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; 
lean_inc(v_tail_4027_);
v_head_4031_ = lean_ctor_get(v_x_4022_, 0);
lean_inc(v_head_4031_);
lean_dec_ref_known(v_x_4022_, 2);
v_fn_4032_ = lean_ctor_get(v_head_4031_, 1);
lean_inc_ref(v_fn_4032_);
lean_dec(v_head_4031_);
v___x_4033_ = lean_alloc_closure((void*)(l_Lean_Parser_anyOfFn), 3, 1);
lean_closure_set(v___x_4033_, 0, v_tail_4027_);
v___x_4034_ = l_Lean_Parser_orelseFn(v_fn_4032_, v___x_4033_, v_x_4023_, v_x_4024_);
return v___x_4034_;
}
}
else
{
lean_object* v___x_4025_; lean_object* v___x_4026_; 
lean_dec_ref(v_x_4023_);
v___x_4025_ = ((lean_object*)(l_Lean_Parser_anyOfFn___closed__0));
v___x_4026_ = l_Lean_Parser_ParserState_mkError(v_x_4024_, v___x_4025_);
return v___x_4026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColEqFn(lean_object* v_errorMsg_4035_, lean_object* v_c_4036_, lean_object* v_s_4037_){
_start:
{
lean_object* v_toCacheableParserContext_4038_; lean_object* v_savedPos_x3f_4039_; 
v_toCacheableParserContext_4038_ = lean_ctor_get(v_c_4036_, 2);
v_savedPos_x3f_4039_ = lean_ctor_get(v_toCacheableParserContext_4038_, 2);
lean_inc(v_savedPos_x3f_4039_);
if (!lean_is_scalar(v_savedPos_x3f_4039_))
{
lean_object* v_toInputContext_4040_; lean_object* v_val_4041_; lean_object* v_fileMap_4042_; lean_object* v_pos_4043_; lean_object* v_savedPos_4044_; lean_object* v_pos_4045_; lean_object* v_column_4046_; lean_object* v_column_4047_; uint8_t v___x_4048_; 
v_toInputContext_4040_ = lean_ctor_get(v_c_4036_, 0);
lean_inc_ref(v_toInputContext_4040_);
lean_dec_ref(v_c_4036_);
v_val_4041_ = lean_ctor_get(v_savedPos_x3f_4039_, 0);
lean_inc(v_val_4041_);
lean_dec_ref_known(v_savedPos_x3f_4039_, 1);
v_fileMap_4042_ = lean_ctor_get(v_toInputContext_4040_, 2);
lean_inc_ref_n(v_fileMap_4042_, 2);
lean_dec_ref(v_toInputContext_4040_);
v_pos_4043_ = lean_ctor_get(v_s_4037_, 2);
v_savedPos_4044_ = l_Lean_FileMap_toPosition(v_fileMap_4042_, v_val_4041_);
lean_dec(v_val_4041_);
v_pos_4045_ = l_Lean_FileMap_toPosition(v_fileMap_4042_, v_pos_4043_);
v_column_4046_ = lean_ctor_get(v_pos_4045_, 1);
lean_inc(v_column_4046_);
lean_dec_ref(v_pos_4045_);
v_column_4047_ = lean_ctor_get(v_savedPos_4044_, 1);
lean_inc(v_column_4047_);
lean_dec_ref(v_savedPos_4044_);
v___x_4048_ = lean_nat_dec_eq(v_column_4046_, v_column_4047_);
lean_dec(v_column_4047_);
lean_dec(v_column_4046_);
if (v___x_4048_ == 0)
{
lean_object* v___x_4049_; 
v___x_4049_ = l_Lean_Parser_ParserState_mkError(v_s_4037_, v_errorMsg_4035_);
return v___x_4049_;
}
else
{
lean_dec_ref(v_errorMsg_4035_);
return v_s_4037_;
}
}
else
{
lean_dec_ref(v_c_4036_);
lean_dec_ref(v_errorMsg_4035_);
return v_s_4037_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColEq(lean_object* v_errorMsg_4050_){
_start:
{
lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; 
v___x_4051_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4052_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColEqFn), 3, 1);
lean_closure_set(v___x_4052_, 0, v_errorMsg_4050_);
v___x_4053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4053_, 0, v___x_4051_);
lean_ctor_set(v___x_4053_, 1, v___x_4052_);
return v___x_4053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1(){
_start:
{
lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; 
v___x_4061_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1));
v___x_4062_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__2));
v___x_4063_ = l_Lean_addBuiltinDocString(v___x_4061_, v___x_4062_);
return v___x_4063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___boxed(lean_object* v_a_4064_){
_start:
{
lean_object* v_res_4065_; 
v_res_4065_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1();
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGeFn(lean_object* v_errorMsg_4066_, lean_object* v_c_4067_, lean_object* v_s_4068_){
_start:
{
lean_object* v_toCacheableParserContext_4069_; lean_object* v_savedPos_x3f_4070_; 
v_toCacheableParserContext_4069_ = lean_ctor_get(v_c_4067_, 2);
v_savedPos_x3f_4070_ = lean_ctor_get(v_toCacheableParserContext_4069_, 2);
lean_inc(v_savedPos_x3f_4070_);
if (!lean_is_scalar(v_savedPos_x3f_4070_))
{
lean_object* v_toInputContext_4071_; lean_object* v_val_4072_; lean_object* v_fileMap_4073_; lean_object* v_pos_4074_; lean_object* v_savedPos_4075_; lean_object* v_column_4076_; lean_object* v_pos_4077_; lean_object* v_column_4078_; uint8_t v___x_4079_; 
v_toInputContext_4071_ = lean_ctor_get(v_c_4067_, 0);
lean_inc_ref(v_toInputContext_4071_);
lean_dec_ref(v_c_4067_);
v_val_4072_ = lean_ctor_get(v_savedPos_x3f_4070_, 0);
lean_inc(v_val_4072_);
lean_dec_ref_known(v_savedPos_x3f_4070_, 1);
v_fileMap_4073_ = lean_ctor_get(v_toInputContext_4071_, 2);
lean_inc_ref_n(v_fileMap_4073_, 2);
lean_dec_ref(v_toInputContext_4071_);
v_pos_4074_ = lean_ctor_get(v_s_4068_, 2);
v_savedPos_4075_ = l_Lean_FileMap_toPosition(v_fileMap_4073_, v_val_4072_);
lean_dec(v_val_4072_);
v_column_4076_ = lean_ctor_get(v_savedPos_4075_, 1);
lean_inc(v_column_4076_);
lean_dec_ref(v_savedPos_4075_);
v_pos_4077_ = l_Lean_FileMap_toPosition(v_fileMap_4073_, v_pos_4074_);
v_column_4078_ = lean_ctor_get(v_pos_4077_, 1);
lean_inc(v_column_4078_);
lean_dec_ref(v_pos_4077_);
v___x_4079_ = lean_nat_dec_le(v_column_4076_, v_column_4078_);
lean_dec(v_column_4078_);
lean_dec(v_column_4076_);
if (v___x_4079_ == 0)
{
lean_object* v___x_4080_; 
v___x_4080_ = l_Lean_Parser_ParserState_mkError(v_s_4068_, v_errorMsg_4066_);
return v___x_4080_;
}
else
{
lean_dec_ref(v_errorMsg_4066_);
return v_s_4068_;
}
}
else
{
lean_dec_ref(v_c_4067_);
lean_dec_ref(v_errorMsg_4066_);
return v_s_4068_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGe(lean_object* v_errorMsg_4081_){
_start:
{
lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; 
v___x_4082_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_4083_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColGeFn), 3, 1);
lean_closure_set(v___x_4083_, 0, v_errorMsg_4081_);
v___x_4084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4084_, 0, v___x_4082_);
lean_ctor_set(v___x_4084_, 1, v___x_4083_);
return v___x_4084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1(){
_start:
{
lean_object* v___x_4092_; lean_object* v___x_4093_; lean_object* v___x_4094_; 
v___x_4092_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1));
v___x_4093_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__2));
v___x_4094_ = l_Lean_addBuiltinDocString(v___x_4092_, v___x_4093_);
return v___x_4094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___boxed(lean_object* v_a_4095_){
_start:
{
lean_object* v_res_4096_; 
v_res_4096_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1();
return v_res_4096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGtFn(lean_object* v_errorMsg_4097_, lean_object* v_c_4098_, lean_object* v_s_4099_){
_start:
{
lean_object* v_toCacheableParserContext_4100_; lean_object* v_savedPos_x3f_4101_; 
v_toCacheableParserContext_4100_ = lean_ctor_get(v_c_4098_, 2);
v_savedPos_x3f_4101_ = lean_ctor_get(v_toCacheableParserContext_4100_, 2);
lean_inc(v_savedPos_x3f_4101_);
if (!lean_is_scalar(v_savedPos_x3f_4101_))
{
lean_object* v_toInputContext_4102_; lean_object* v_val_4103_; lean_object* v_fileMap_4104_; lean_object* v_pos_4105_; lean_object* v_savedPos_4106_; lean_object* v_column_4107_; lean_object* v_pos_4108_; lean_object* v_column_4109_; uint8_t v___x_4110_; 
v_toInputContext_4102_ = lean_ctor_get(v_c_4098_, 0);
lean_inc_ref(v_toInputContext_4102_);
lean_dec_ref(v_c_4098_);
v_val_4103_ = lean_ctor_get(v_savedPos_x3f_4101_, 0);
lean_inc(v_val_4103_);
lean_dec_ref_known(v_savedPos_x3f_4101_, 1);
v_fileMap_4104_ = lean_ctor_get(v_toInputContext_4102_, 2);
lean_inc_ref_n(v_fileMap_4104_, 2);
lean_dec_ref(v_toInputContext_4102_);
v_pos_4105_ = lean_ctor_get(v_s_4099_, 2);
v_savedPos_4106_ = l_Lean_FileMap_toPosition(v_fileMap_4104_, v_val_4103_);
lean_dec(v_val_4103_);
v_column_4107_ = lean_ctor_get(v_savedPos_4106_, 1);
lean_inc(v_column_4107_);
lean_dec_ref(v_savedPos_4106_);
v_pos_4108_ = l_Lean_FileMap_toPosition(v_fileMap_4104_, v_pos_4105_);
v_column_4109_ = lean_ctor_get(v_pos_4108_, 1);
lean_inc(v_column_4109_);
lean_dec_ref(v_pos_4108_);
v___x_4110_ = lean_nat_dec_lt(v_column_4107_, v_column_4109_);
lean_dec(v_column_4109_);
lean_dec(v_column_4107_);
if (v___x_4110_ == 0)
{
lean_object* v___x_4111_; 
v___x_4111_ = l_Lean_Parser_ParserState_mkError(v_s_4099_, v_errorMsg_4097_);
return v___x_4111_;
}
else
{
lean_dec_ref(v_errorMsg_4097_);
return v_s_4099_;
}
}
else
{
lean_dec_ref(v_c_4098_);
lean_dec_ref(v_errorMsg_4097_);
return v_s_4099_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGt(lean_object* v_errorMsg_4112_){
_start:
{
lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; 
v___x_4113_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4114_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColGtFn), 3, 1);
lean_closure_set(v___x_4114_, 0, v_errorMsg_4112_);
v___x_4115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4115_, 0, v___x_4113_);
lean_ctor_set(v___x_4115_, 1, v___x_4114_);
return v___x_4115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1(){
_start:
{
lean_object* v___x_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; 
v___x_4123_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1));
v___x_4124_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__2));
v___x_4125_ = l_Lean_addBuiltinDocString(v___x_4123_, v___x_4124_);
return v___x_4125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___boxed(lean_object* v_a_4126_){
_start:
{
lean_object* v_res_4127_; 
v_res_4127_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1();
return v_res_4127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLineEqFn(lean_object* v_errorMsg_4128_, lean_object* v_c_4129_, lean_object* v_s_4130_){
_start:
{
lean_object* v_toCacheableParserContext_4131_; lean_object* v_savedPos_x3f_4132_; 
v_toCacheableParserContext_4131_ = lean_ctor_get(v_c_4129_, 2);
v_savedPos_x3f_4132_ = lean_ctor_get(v_toCacheableParserContext_4131_, 2);
lean_inc(v_savedPos_x3f_4132_);
if (!lean_is_scalar(v_savedPos_x3f_4132_))
{
lean_object* v_toInputContext_4133_; lean_object* v_val_4134_; lean_object* v_fileMap_4135_; lean_object* v_pos_4136_; lean_object* v_savedPos_4137_; lean_object* v_pos_4138_; lean_object* v_line_4139_; lean_object* v_line_4140_; uint8_t v___x_4141_; 
v_toInputContext_4133_ = lean_ctor_get(v_c_4129_, 0);
lean_inc_ref(v_toInputContext_4133_);
lean_dec_ref(v_c_4129_);
v_val_4134_ = lean_ctor_get(v_savedPos_x3f_4132_, 0);
lean_inc(v_val_4134_);
lean_dec_ref_known(v_savedPos_x3f_4132_, 1);
v_fileMap_4135_ = lean_ctor_get(v_toInputContext_4133_, 2);
lean_inc_ref_n(v_fileMap_4135_, 2);
lean_dec_ref(v_toInputContext_4133_);
v_pos_4136_ = lean_ctor_get(v_s_4130_, 2);
v_savedPos_4137_ = l_Lean_FileMap_toPosition(v_fileMap_4135_, v_val_4134_);
lean_dec(v_val_4134_);
v_pos_4138_ = l_Lean_FileMap_toPosition(v_fileMap_4135_, v_pos_4136_);
v_line_4139_ = lean_ctor_get(v_pos_4138_, 0);
lean_inc(v_line_4139_);
lean_dec_ref(v_pos_4138_);
v_line_4140_ = lean_ctor_get(v_savedPos_4137_, 0);
lean_inc(v_line_4140_);
lean_dec_ref(v_savedPos_4137_);
v___x_4141_ = lean_nat_dec_eq(v_line_4139_, v_line_4140_);
lean_dec(v_line_4140_);
lean_dec(v_line_4139_);
if (v___x_4141_ == 0)
{
lean_object* v___x_4142_; 
v___x_4142_ = l_Lean_Parser_ParserState_mkError(v_s_4130_, v_errorMsg_4128_);
return v___x_4142_;
}
else
{
lean_dec_ref(v_errorMsg_4128_);
return v_s_4130_;
}
}
else
{
lean_dec_ref(v_c_4129_);
lean_dec_ref(v_errorMsg_4128_);
return v_s_4130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLineEq(lean_object* v_errorMsg_4143_){
_start:
{
lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; 
v___x_4144_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4145_ = lean_alloc_closure((void*)(l_Lean_Parser_checkLineEqFn), 3, 1);
lean_closure_set(v___x_4145_, 0, v_errorMsg_4143_);
v___x_4146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4146_, 0, v___x_4144_);
lean_ctor_set(v___x_4146_, 1, v___x_4145_);
return v___x_4146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1(){
_start:
{
lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; 
v___x_4154_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1));
v___x_4155_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__2));
v___x_4156_ = l_Lean_addBuiltinDocString(v___x_4154_, v___x_4155_);
return v___x_4156_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___boxed(lean_object* v_a_4157_){
_start:
{
lean_object* v_res_4158_; 
v_res_4158_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1();
return v_res_4158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__0(lean_object* v___y_4159_, lean_object* v_x_4160_){
_start:
{
lean_object* v_prec_4161_; lean_object* v_quotDepth_4162_; uint8_t v_suppressInsideQuot_4163_; lean_object* v_forbiddenTks_4164_; lean_object* v___x_4166_; uint8_t v_isShared_4167_; uint8_t v_isSharedCheck_4173_; 
v_prec_4161_ = lean_ctor_get(v_x_4160_, 0);
v_quotDepth_4162_ = lean_ctor_get(v_x_4160_, 1);
v_suppressInsideQuot_4163_ = lean_ctor_get_uint8(v_x_4160_, sizeof(void*)*4);
v_forbiddenTks_4164_ = lean_ctor_get(v_x_4160_, 3);
v_isSharedCheck_4173_ = !lean_is_exclusive(v_x_4160_);
if (v_isSharedCheck_4173_ == 0)
{
lean_object* v_unused_4174_; 
v_unused_4174_ = lean_ctor_get(v_x_4160_, 2);
lean_dec(v_unused_4174_);
v___x_4166_ = v_x_4160_;
v_isShared_4167_ = v_isSharedCheck_4173_;
goto v_resetjp_4165_;
}
else
{
lean_inc(v_forbiddenTks_4164_);
lean_inc(v_quotDepth_4162_);
lean_inc(v_prec_4161_);
lean_dec(v_x_4160_);
v___x_4166_ = lean_box(0);
v_isShared_4167_ = v_isSharedCheck_4173_;
goto v_resetjp_4165_;
}
v_resetjp_4165_:
{
lean_object* v_pos_4168_; lean_object* v___x_4169_; lean_object* v___x_4171_; 
v_pos_4168_ = lean_ctor_get(v___y_4159_, 2);
lean_inc(v_pos_4168_);
v___x_4169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4169_, 0, v_pos_4168_);
if (v_isShared_4167_ == 0)
{
lean_ctor_set(v___x_4166_, 2, v___x_4169_);
v___x_4171_ = v___x_4166_;
goto v_reusejp_4170_;
}
else
{
lean_object* v_reuseFailAlloc_4172_; 
v_reuseFailAlloc_4172_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4172_, 0, v_prec_4161_);
lean_ctor_set(v_reuseFailAlloc_4172_, 1, v_quotDepth_4162_);
lean_ctor_set(v_reuseFailAlloc_4172_, 2, v___x_4169_);
lean_ctor_set(v_reuseFailAlloc_4172_, 3, v_forbiddenTks_4164_);
lean_ctor_set_uint8(v_reuseFailAlloc_4172_, sizeof(void*)*4, v_suppressInsideQuot_4163_);
v___x_4171_ = v_reuseFailAlloc_4172_;
goto v_reusejp_4170_;
}
v_reusejp_4170_:
{
return v___x_4171_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__0___boxed(lean_object* v___y_4175_, lean_object* v_x_4176_){
_start:
{
lean_object* v_res_4177_; 
v_res_4177_ = l_Lean_Parser_withPosition___lam__0(v___y_4175_, v_x_4176_);
lean_dec_ref(v___y_4175_);
return v_res_4177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__1(lean_object* v_fn_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_){
_start:
{
lean_object* v___f_4181_; lean_object* v___x_4182_; 
lean_inc_ref(v___y_4180_);
v___f_4181_ = lean_alloc_closure((void*)(l_Lean_Parser_withPosition___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4181_, 0, v___y_4180_);
v___x_4182_ = l_Lean_Parser_adaptCacheableContextFn(v___f_4181_, v_fn_4178_, v___y_4179_, v___y_4180_);
return v___x_4182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition(lean_object* v_p_4183_){
_start:
{
lean_object* v_info_4184_; lean_object* v_fn_4185_; lean_object* v___x_4187_; uint8_t v_isShared_4188_; uint8_t v_isSharedCheck_4193_; 
v_info_4184_ = lean_ctor_get(v_p_4183_, 0);
v_fn_4185_ = lean_ctor_get(v_p_4183_, 1);
v_isSharedCheck_4193_ = !lean_is_exclusive(v_p_4183_);
if (v_isSharedCheck_4193_ == 0)
{
v___x_4187_ = v_p_4183_;
v_isShared_4188_ = v_isSharedCheck_4193_;
goto v_resetjp_4186_;
}
else
{
lean_inc(v_fn_4185_);
lean_inc(v_info_4184_);
lean_dec(v_p_4183_);
v___x_4187_ = lean_box(0);
v_isShared_4188_ = v_isSharedCheck_4193_;
goto v_resetjp_4186_;
}
v_resetjp_4186_:
{
lean_object* v___f_4189_; lean_object* v___x_4191_; 
v___f_4189_ = lean_alloc_closure((void*)(l_Lean_Parser_withPosition___lam__1), 3, 1);
lean_closure_set(v___f_4189_, 0, v_fn_4185_);
if (v_isShared_4188_ == 0)
{
lean_ctor_set(v___x_4187_, 1, v___f_4189_);
v___x_4191_ = v___x_4187_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4192_; 
v_reuseFailAlloc_4192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4192_, 0, v_info_4184_);
lean_ctor_set(v_reuseFailAlloc_4192_, 1, v___f_4189_);
v___x_4191_ = v_reuseFailAlloc_4192_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
return v___x_4191_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1(){
_start:
{
lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; 
v___x_4201_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1));
v___x_4202_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__2));
v___x_4203_ = l_Lean_addBuiltinDocString(v___x_4201_, v___x_4202_);
return v___x_4203_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___boxed(lean_object* v_a_4204_){
_start:
{
lean_object* v_res_4205_; 
v_res_4205_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1();
return v_res_4205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__0(lean_object* v_prev_4206_, lean_object* v_pos_4207_, lean_object* v_c_4208_){
_start:
{
uint8_t v___x_4209_; 
v___x_4209_ = l_Lean_Parser_checkTailLinebreak(v_prev_4206_);
if (v___x_4209_ == 0)
{
lean_dec(v_pos_4207_);
return v_c_4208_;
}
else
{
lean_object* v_prec_4210_; lean_object* v_quotDepth_4211_; uint8_t v_suppressInsideQuot_4212_; lean_object* v_forbiddenTks_4213_; lean_object* v___x_4215_; uint8_t v_isShared_4216_; uint8_t v_isSharedCheck_4221_; 
v_prec_4210_ = lean_ctor_get(v_c_4208_, 0);
v_quotDepth_4211_ = lean_ctor_get(v_c_4208_, 1);
v_suppressInsideQuot_4212_ = lean_ctor_get_uint8(v_c_4208_, sizeof(void*)*4);
v_forbiddenTks_4213_ = lean_ctor_get(v_c_4208_, 3);
v_isSharedCheck_4221_ = !lean_is_exclusive(v_c_4208_);
if (v_isSharedCheck_4221_ == 0)
{
lean_object* v_unused_4222_; 
v_unused_4222_ = lean_ctor_get(v_c_4208_, 2);
lean_dec(v_unused_4222_);
v___x_4215_ = v_c_4208_;
v_isShared_4216_ = v_isSharedCheck_4221_;
goto v_resetjp_4214_;
}
else
{
lean_inc(v_forbiddenTks_4213_);
lean_inc(v_quotDepth_4211_);
lean_inc(v_prec_4210_);
lean_dec(v_c_4208_);
v___x_4215_ = lean_box(0);
v_isShared_4216_ = v_isSharedCheck_4221_;
goto v_resetjp_4214_;
}
v_resetjp_4214_:
{
lean_object* v___x_4217_; lean_object* v___x_4219_; 
v___x_4217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4217_, 0, v_pos_4207_);
if (v_isShared_4216_ == 0)
{
lean_ctor_set(v___x_4215_, 2, v___x_4217_);
v___x_4219_ = v___x_4215_;
goto v_reusejp_4218_;
}
else
{
lean_object* v_reuseFailAlloc_4220_; 
v_reuseFailAlloc_4220_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4220_, 0, v_prec_4210_);
lean_ctor_set(v_reuseFailAlloc_4220_, 1, v_quotDepth_4211_);
lean_ctor_set(v_reuseFailAlloc_4220_, 2, v___x_4217_);
lean_ctor_set(v_reuseFailAlloc_4220_, 3, v_forbiddenTks_4213_);
lean_ctor_set_uint8(v_reuseFailAlloc_4220_, sizeof(void*)*4, v_suppressInsideQuot_4212_);
v___x_4219_ = v_reuseFailAlloc_4220_;
goto v_reusejp_4218_;
}
v_reusejp_4218_:
{
return v___x_4219_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed(lean_object* v_prev_4223_, lean_object* v_pos_4224_, lean_object* v_c_4225_){
_start:
{
lean_object* v_res_4226_; 
v_res_4226_ = l_Lean_Parser_withPositionAfterLinebreak___lam__0(v_prev_4223_, v_pos_4224_, v_c_4225_);
lean_dec(v_prev_4223_);
return v_res_4226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__1(lean_object* v_fn_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_){
_start:
{
lean_object* v_stxStack_4230_; lean_object* v_pos_4231_; lean_object* v_prev_4232_; lean_object* v___f_4233_; lean_object* v___x_4234_; 
v_stxStack_4230_ = lean_ctor_get(v___y_4229_, 0);
v_pos_4231_ = lean_ctor_get(v___y_4229_, 2);
v_prev_4232_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_4230_);
lean_inc(v_pos_4231_);
v___f_4233_ = lean_alloc_closure((void*)(l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4233_, 0, v_prev_4232_);
lean_closure_set(v___f_4233_, 1, v_pos_4231_);
v___x_4234_ = l_Lean_Parser_adaptCacheableContextFn(v___f_4233_, v_fn_4227_, v___y_4228_, v___y_4229_);
return v___x_4234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak(lean_object* v_p_4235_){
_start:
{
lean_object* v_info_4236_; lean_object* v_fn_4237_; lean_object* v___x_4239_; uint8_t v_isShared_4240_; uint8_t v_isSharedCheck_4245_; 
v_info_4236_ = lean_ctor_get(v_p_4235_, 0);
v_fn_4237_ = lean_ctor_get(v_p_4235_, 1);
v_isSharedCheck_4245_ = !lean_is_exclusive(v_p_4235_);
if (v_isSharedCheck_4245_ == 0)
{
v___x_4239_ = v_p_4235_;
v_isShared_4240_ = v_isSharedCheck_4245_;
goto v_resetjp_4238_;
}
else
{
lean_inc(v_fn_4237_);
lean_inc(v_info_4236_);
lean_dec(v_p_4235_);
v___x_4239_ = lean_box(0);
v_isShared_4240_ = v_isSharedCheck_4245_;
goto v_resetjp_4238_;
}
v_resetjp_4238_:
{
lean_object* v___f_4241_; lean_object* v___x_4243_; 
v___f_4241_ = lean_alloc_closure((void*)(l_Lean_Parser_withPositionAfterLinebreak___lam__1), 3, 1);
lean_closure_set(v___f_4241_, 0, v_fn_4237_);
if (v_isShared_4240_ == 0)
{
lean_ctor_set(v___x_4239_, 1, v___f_4241_);
v___x_4243_ = v___x_4239_;
goto v_reusejp_4242_;
}
else
{
lean_object* v_reuseFailAlloc_4244_; 
v_reuseFailAlloc_4244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4244_, 0, v_info_4236_);
lean_ctor_set(v_reuseFailAlloc_4244_, 1, v___f_4241_);
v___x_4243_ = v_reuseFailAlloc_4244_;
goto v_reusejp_4242_;
}
v_reusejp_4242_:
{
return v___x_4243_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutPosition___lam__0(lean_object* v_x_4246_){
_start:
{
lean_object* v_prec_4247_; lean_object* v_quotDepth_4248_; uint8_t v_suppressInsideQuot_4249_; lean_object* v_forbiddenTks_4250_; lean_object* v___x_4252_; uint8_t v_isShared_4253_; uint8_t v_isSharedCheck_4258_; 
v_prec_4247_ = lean_ctor_get(v_x_4246_, 0);
v_quotDepth_4248_ = lean_ctor_get(v_x_4246_, 1);
v_suppressInsideQuot_4249_ = lean_ctor_get_uint8(v_x_4246_, sizeof(void*)*4);
v_forbiddenTks_4250_ = lean_ctor_get(v_x_4246_, 3);
v_isSharedCheck_4258_ = !lean_is_exclusive(v_x_4246_);
if (v_isSharedCheck_4258_ == 0)
{
lean_object* v_unused_4259_; 
v_unused_4259_ = lean_ctor_get(v_x_4246_, 2);
lean_dec(v_unused_4259_);
v___x_4252_ = v_x_4246_;
v_isShared_4253_ = v_isSharedCheck_4258_;
goto v_resetjp_4251_;
}
else
{
lean_inc(v_forbiddenTks_4250_);
lean_inc(v_quotDepth_4248_);
lean_inc(v_prec_4247_);
lean_dec(v_x_4246_);
v___x_4252_ = lean_box(0);
v_isShared_4253_ = v_isSharedCheck_4258_;
goto v_resetjp_4251_;
}
v_resetjp_4251_:
{
lean_object* v___x_4254_; lean_object* v___x_4256_; 
v___x_4254_ = lean_box(0);
if (v_isShared_4253_ == 0)
{
lean_ctor_set(v___x_4252_, 2, v___x_4254_);
v___x_4256_ = v___x_4252_;
goto v_reusejp_4255_;
}
else
{
lean_object* v_reuseFailAlloc_4257_; 
v_reuseFailAlloc_4257_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4257_, 0, v_prec_4247_);
lean_ctor_set(v_reuseFailAlloc_4257_, 1, v_quotDepth_4248_);
lean_ctor_set(v_reuseFailAlloc_4257_, 2, v___x_4254_);
lean_ctor_set(v_reuseFailAlloc_4257_, 3, v_forbiddenTks_4250_);
lean_ctor_set_uint8(v_reuseFailAlloc_4257_, sizeof(void*)*4, v_suppressInsideQuot_4249_);
v___x_4256_ = v_reuseFailAlloc_4257_;
goto v_reusejp_4255_;
}
v_reusejp_4255_:
{
return v___x_4256_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutPosition(lean_object* v_p_4261_){
_start:
{
lean_object* v___f_4262_; lean_object* v___x_4263_; 
v___f_4262_ = ((lean_object*)(l_Lean_Parser_withoutPosition___closed__0));
v___x_4263_ = l_Lean_Parser_adaptCacheableContext(v___f_4262_, v_p_4261_);
return v___x_4263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1(){
_start:
{
lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; 
v___x_4271_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1));
v___x_4272_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__2));
v___x_4273_ = l_Lean_addBuiltinDocString(v___x_4271_, v___x_4272_);
return v___x_4273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___boxed(lean_object* v_a_4274_){
_start:
{
lean_object* v_res_4275_; 
v_res_4275_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1();
return v_res_4275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbidden___lam__0(lean_object* v_tk_4276_, lean_object* v_c_4277_){
_start:
{
lean_object* v_prec_4278_; lean_object* v_quotDepth_4279_; uint8_t v_suppressInsideQuot_4280_; lean_object* v_savedPos_x3f_4281_; lean_object* v_forbiddenTks_4282_; uint8_t v___x_4283_; 
v_prec_4278_ = lean_ctor_get(v_c_4277_, 0);
v_quotDepth_4279_ = lean_ctor_get(v_c_4277_, 1);
v_suppressInsideQuot_4280_ = lean_ctor_get_uint8(v_c_4277_, sizeof(void*)*4);
v_savedPos_x3f_4281_ = lean_ctor_get(v_c_4277_, 2);
v_forbiddenTks_4282_ = lean_ctor_get(v_c_4277_, 3);
v___x_4283_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_4282_, v_tk_4276_);
if (v___x_4283_ == 0)
{
lean_object* v___x_4285_; uint8_t v_isShared_4286_; uint8_t v_isSharedCheck_4291_; 
lean_inc_ref(v_forbiddenTks_4282_);
lean_inc(v_savedPos_x3f_4281_);
lean_inc(v_quotDepth_4279_);
lean_inc(v_prec_4278_);
v_isSharedCheck_4291_ = !lean_is_exclusive(v_c_4277_);
if (v_isSharedCheck_4291_ == 0)
{
lean_object* v_unused_4292_; lean_object* v_unused_4293_; lean_object* v_unused_4294_; lean_object* v_unused_4295_; 
v_unused_4292_ = lean_ctor_get(v_c_4277_, 3);
lean_dec(v_unused_4292_);
v_unused_4293_ = lean_ctor_get(v_c_4277_, 2);
lean_dec(v_unused_4293_);
v_unused_4294_ = lean_ctor_get(v_c_4277_, 1);
lean_dec(v_unused_4294_);
v_unused_4295_ = lean_ctor_get(v_c_4277_, 0);
lean_dec(v_unused_4295_);
v___x_4285_ = v_c_4277_;
v_isShared_4286_ = v_isSharedCheck_4291_;
goto v_resetjp_4284_;
}
else
{
lean_dec(v_c_4277_);
v___x_4285_ = lean_box(0);
v_isShared_4286_ = v_isSharedCheck_4291_;
goto v_resetjp_4284_;
}
v_resetjp_4284_:
{
lean_object* v___x_4287_; lean_object* v___x_4289_; 
v___x_4287_ = lean_array_push(v_forbiddenTks_4282_, v_tk_4276_);
if (v_isShared_4286_ == 0)
{
lean_ctor_set(v___x_4285_, 3, v___x_4287_);
v___x_4289_ = v___x_4285_;
goto v_reusejp_4288_;
}
else
{
lean_object* v_reuseFailAlloc_4290_; 
v_reuseFailAlloc_4290_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4290_, 0, v_prec_4278_);
lean_ctor_set(v_reuseFailAlloc_4290_, 1, v_quotDepth_4279_);
lean_ctor_set(v_reuseFailAlloc_4290_, 2, v_savedPos_x3f_4281_);
lean_ctor_set(v_reuseFailAlloc_4290_, 3, v___x_4287_);
lean_ctor_set_uint8(v_reuseFailAlloc_4290_, sizeof(void*)*4, v_suppressInsideQuot_4280_);
v___x_4289_ = v_reuseFailAlloc_4290_;
goto v_reusejp_4288_;
}
v_reusejp_4288_:
{
return v___x_4289_;
}
}
}
else
{
lean_dec_ref(v_tk_4276_);
return v_c_4277_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbidden(lean_object* v_tk_4296_, lean_object* v_p_4297_){
_start:
{
lean_object* v___f_4298_; lean_object* v___x_4299_; 
v___f_4298_ = lean_alloc_closure((void*)(l_Lean_Parser_withForbidden___lam__0), 2, 1);
lean_closure_set(v___f_4298_, 0, v_tk_4296_);
v___x_4299_ = l_Lean_Parser_adaptCacheableContext(v___f_4298_, v_p_4297_);
return v___x_4299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1(){
_start:
{
lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; 
v___x_4307_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1));
v___x_4308_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__2));
v___x_4309_ = l_Lean_addBuiltinDocString(v___x_4307_, v___x_4308_);
return v___x_4309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___boxed(lean_object* v_a_4310_){
_start:
{
lean_object* v_res_4311_; 
v_res_4311_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1();
return v_res_4311_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(lean_object* v_a_4312_, lean_object* v_as_4313_, size_t v_i_4314_, size_t v_stop_4315_){
_start:
{
uint8_t v___x_4316_; 
v___x_4316_ = lean_usize_dec_eq(v_i_4314_, v_stop_4315_);
if (v___x_4316_ == 0)
{
lean_object* v___x_4317_; uint8_t v___x_4318_; 
v___x_4317_ = lean_array_uget_borrowed(v_as_4313_, v_i_4314_);
v___x_4318_ = lean_string_dec_eq(v___x_4317_, v_a_4312_);
if (v___x_4318_ == 0)
{
size_t v___x_4319_; size_t v___x_4320_; 
v___x_4319_ = ((size_t)1ULL);
v___x_4320_ = lean_usize_add(v_i_4314_, v___x_4319_);
v_i_4314_ = v___x_4320_;
goto _start;
}
else
{
return v___x_4318_;
}
}
else
{
uint8_t v___x_4322_; 
v___x_4322_ = 0;
return v___x_4322_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0___boxed(lean_object* v_a_4323_, lean_object* v_as_4324_, lean_object* v_i_4325_, lean_object* v_stop_4326_){
_start:
{
size_t v_i_boxed_4327_; size_t v_stop_boxed_4328_; uint8_t v_res_4329_; lean_object* v_r_4330_; 
v_i_boxed_4327_ = lean_unbox_usize(v_i_4325_);
lean_dec(v_i_4325_);
v_stop_boxed_4328_ = lean_unbox_usize(v_stop_4326_);
lean_dec(v_stop_4326_);
v_res_4329_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(v_a_4323_, v_as_4324_, v_i_boxed_4327_, v_stop_boxed_4328_);
lean_dec_ref(v_as_4324_);
lean_dec_ref(v_a_4323_);
v_r_4330_ = lean_box(v_res_4329_);
return v_r_4330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(lean_object* v_size_4331_, lean_object* v_as_4332_, size_t v_sz_4333_, size_t v_i_4334_, lean_object* v_b_4335_){
_start:
{
lean_object* v_a_4337_; uint8_t v___x_4341_; 
v___x_4341_ = lean_usize_dec_lt(v_i_4334_, v_sz_4333_);
if (v___x_4341_ == 0)
{
lean_dec(v_size_4331_);
return v_b_4335_;
}
else
{
lean_object* v_a_4342_; lean_object* v___x_4345_; lean_object* v___y_4347_; uint8_t v___x_4352_; 
v_a_4342_ = lean_array_uget_borrowed(v_as_4332_, v_i_4334_);
v___x_4345_ = lean_unsigned_to_nat(0u);
v___x_4352_ = lean_nat_dec_lt(v___x_4345_, v_size_4331_);
if (v___x_4352_ == 0)
{
goto v___jp_4343_;
}
else
{
lean_object* v___x_4353_; uint8_t v___x_4354_; 
v___x_4353_ = lean_array_get_size(v_b_4335_);
v___x_4354_ = lean_nat_dec_le(v_size_4331_, v___x_4353_);
if (v___x_4354_ == 0)
{
v___y_4347_ = v___x_4353_;
goto v___jp_4346_;
}
else
{
lean_inc(v_size_4331_);
v___y_4347_ = v_size_4331_;
goto v___jp_4346_;
}
}
v___jp_4343_:
{
lean_object* v___x_4344_; 
lean_inc(v_a_4342_);
v___x_4344_ = lean_array_push(v_b_4335_, v_a_4342_);
v_a_4337_ = v___x_4344_;
goto v___jp_4336_;
}
v___jp_4346_:
{
uint8_t v___x_4348_; 
v___x_4348_ = lean_nat_dec_lt(v___x_4345_, v___y_4347_);
if (v___x_4348_ == 0)
{
lean_dec(v___y_4347_);
goto v___jp_4343_;
}
else
{
size_t v___x_4349_; size_t v___x_4350_; uint8_t v___x_4351_; 
v___x_4349_ = ((size_t)0ULL);
v___x_4350_ = lean_usize_of_nat(v___y_4347_);
lean_dec(v___y_4347_);
v___x_4351_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(v_a_4342_, v_b_4335_, v___x_4349_, v___x_4350_);
if (v___x_4351_ == 0)
{
goto v___jp_4343_;
}
else
{
v_a_4337_ = v_b_4335_;
goto v___jp_4336_;
}
}
}
}
v___jp_4336_:
{
size_t v___x_4338_; size_t v___x_4339_; 
v___x_4338_ = ((size_t)1ULL);
v___x_4339_ = lean_usize_add(v_i_4334_, v___x_4338_);
v_i_4334_ = v___x_4339_;
v_b_4335_ = v_a_4337_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1___boxed(lean_object* v_size_4355_, lean_object* v_as_4356_, lean_object* v_sz_4357_, lean_object* v_i_4358_, lean_object* v_b_4359_){
_start:
{
size_t v_sz_boxed_4360_; size_t v_i_boxed_4361_; lean_object* v_res_4362_; 
v_sz_boxed_4360_ = lean_unbox_usize(v_sz_4357_);
lean_dec(v_sz_4357_);
v_i_boxed_4361_ = lean_unbox_usize(v_i_4358_);
lean_dec(v_i_4358_);
v_res_4362_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(v_size_4355_, v_as_4356_, v_sz_boxed_4360_, v_i_boxed_4361_, v_b_4359_);
lean_dec_ref(v_as_4356_);
return v_res_4362_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(lean_object* v_init_4363_, lean_object* v_tks_4364_){
_start:
{
lean_object* v_size_4365_; size_t v_sz_4366_; size_t v___x_4367_; lean_object* v___x_4368_; 
v_size_4365_ = lean_array_get_size(v_init_4363_);
v_sz_4366_ = lean_array_size(v_tks_4364_);
v___x_4367_ = ((size_t)0ULL);
v___x_4368_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(v_size_4365_, v_tks_4364_, v_sz_4366_, v___x_4367_, v_init_4363_);
return v___x_4368_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks___boxed(lean_object* v_init_4369_, lean_object* v_tks_4370_){
_start:
{
lean_object* v_res_4371_; 
v_res_4371_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(v_init_4369_, v_tks_4370_);
lean_dec_ref(v_tks_4370_);
return v_res_4371_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__8(void){
_start:
{
lean_object* v___x_4393_; lean_object* v___x_4394_; 
v___x_4393_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__6));
v___x_4394_ = l_Lean_mkAtom(v___x_4393_);
return v___x_4394_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__9(void){
_start:
{
lean_object* v___x_4395_; lean_object* v___x_4396_; lean_object* v___x_4397_; 
v___x_4395_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__8, &l_Lean_Parser_withForbiddens___auto__1___closed__8_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__8);
v___x_4396_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4397_ = lean_array_push(v___x_4396_, v___x_4395_);
return v___x_4397_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__13(void){
_start:
{
lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; 
v___x_4408_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__12));
v___x_4409_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4410_ = lean_array_push(v___x_4409_, v___x_4408_);
return v___x_4410_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__14(void){
_start:
{
lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; 
v___x_4411_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__13, &l_Lean_Parser_withForbiddens___auto__1___closed__13_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__13);
v___x_4412_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__11));
v___x_4413_ = lean_box(2);
v___x_4414_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4414_, 0, v___x_4413_);
lean_ctor_set(v___x_4414_, 1, v___x_4412_);
lean_ctor_set(v___x_4414_, 2, v___x_4411_);
return v___x_4414_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__15(void){
_start:
{
lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; 
v___x_4415_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__14, &l_Lean_Parser_withForbiddens___auto__1___closed__14_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__14);
v___x_4416_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__9, &l_Lean_Parser_withForbiddens___auto__1___closed__9_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__9);
v___x_4417_ = lean_array_push(v___x_4416_, v___x_4415_);
return v___x_4417_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__16(void){
_start:
{
lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; 
v___x_4418_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__15, &l_Lean_Parser_withForbiddens___auto__1___closed__15_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__15);
v___x_4419_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__7));
v___x_4420_ = lean_box(2);
v___x_4421_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4421_, 0, v___x_4420_);
lean_ctor_set(v___x_4421_, 1, v___x_4419_);
lean_ctor_set(v___x_4421_, 2, v___x_4418_);
return v___x_4421_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__17(void){
_start:
{
lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; 
v___x_4422_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__16, &l_Lean_Parser_withForbiddens___auto__1___closed__16_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__16);
v___x_4423_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4424_ = lean_array_push(v___x_4423_, v___x_4422_);
return v___x_4424_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__18(void){
_start:
{
lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; 
v___x_4425_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__17, &l_Lean_Parser_withForbiddens___auto__1___closed__17_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__17);
v___x_4426_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_4427_ = lean_box(2);
v___x_4428_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4428_, 0, v___x_4427_);
lean_ctor_set(v___x_4428_, 1, v___x_4426_);
lean_ctor_set(v___x_4428_, 2, v___x_4425_);
return v___x_4428_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__19(void){
_start:
{
lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; 
v___x_4429_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__18, &l_Lean_Parser_withForbiddens___auto__1___closed__18_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__18);
v___x_4430_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4431_ = lean_array_push(v___x_4430_, v___x_4429_);
return v___x_4431_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__20(void){
_start:
{
lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; 
v___x_4432_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__19, &l_Lean_Parser_withForbiddens___auto__1___closed__19_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__19);
v___x_4433_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__5));
v___x_4434_ = lean_box(2);
v___x_4435_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4435_, 0, v___x_4434_);
lean_ctor_set(v___x_4435_, 1, v___x_4433_);
lean_ctor_set(v___x_4435_, 2, v___x_4432_);
return v___x_4435_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__21(void){
_start:
{
lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; 
v___x_4436_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__20, &l_Lean_Parser_withForbiddens___auto__1___closed__20_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__20);
v___x_4437_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4438_ = lean_array_push(v___x_4437_, v___x_4436_);
return v___x_4438_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__22(void){
_start:
{
lean_object* v___x_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; lean_object* v___x_4442_; 
v___x_4439_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__21, &l_Lean_Parser_withForbiddens___auto__1___closed__21_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__21);
v___x_4440_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__2));
v___x_4441_ = lean_box(2);
v___x_4442_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4442_, 0, v___x_4441_);
lean_ctor_set(v___x_4442_, 1, v___x_4440_);
lean_ctor_set(v___x_4442_, 2, v___x_4439_);
return v___x_4442_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1(void){
_start:
{
lean_object* v___x_4443_; 
v___x_4443_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__22, &l_Lean_Parser_withForbiddens___auto__1___closed__22_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__22);
return v___x_4443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___redArg___lam__0(lean_object* v_tks_4444_, lean_object* v_c_4445_){
_start:
{
lean_object* v_prec_4446_; lean_object* v_quotDepth_4447_; uint8_t v_suppressInsideQuot_4448_; lean_object* v_savedPos_x3f_4449_; lean_object* v_forbiddenTks_4450_; lean_object* v___x_4452_; uint8_t v_isShared_4453_; uint8_t v_isSharedCheck_4464_; 
v_prec_4446_ = lean_ctor_get(v_c_4445_, 0);
v_quotDepth_4447_ = lean_ctor_get(v_c_4445_, 1);
v_suppressInsideQuot_4448_ = lean_ctor_get_uint8(v_c_4445_, sizeof(void*)*4);
v_savedPos_x3f_4449_ = lean_ctor_get(v_c_4445_, 2);
v_forbiddenTks_4450_ = lean_ctor_get(v_c_4445_, 3);
v_isSharedCheck_4464_ = !lean_is_exclusive(v_c_4445_);
if (v_isSharedCheck_4464_ == 0)
{
v___x_4452_ = v_c_4445_;
v_isShared_4453_ = v_isSharedCheck_4464_;
goto v_resetjp_4451_;
}
else
{
lean_inc(v_forbiddenTks_4450_);
lean_inc(v_savedPos_x3f_4449_);
lean_inc(v_quotDepth_4447_);
lean_inc(v_prec_4446_);
lean_dec(v_c_4445_);
v___x_4452_ = lean_box(0);
v_isShared_4453_ = v_isSharedCheck_4464_;
goto v_resetjp_4451_;
}
v_resetjp_4451_:
{
lean_object* v___x_4454_; lean_object* v___x_4455_; uint8_t v___x_4456_; 
v___x_4454_ = lean_array_get_size(v_forbiddenTks_4450_);
v___x_4455_ = lean_unsigned_to_nat(0u);
v___x_4456_ = lean_nat_dec_eq(v___x_4454_, v___x_4455_);
if (v___x_4456_ == 0)
{
lean_object* v___x_4457_; lean_object* v___x_4459_; 
v___x_4457_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(v_forbiddenTks_4450_, v_tks_4444_);
lean_dec_ref(v_tks_4444_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 3, v___x_4457_);
v___x_4459_ = v___x_4452_;
goto v_reusejp_4458_;
}
else
{
lean_object* v_reuseFailAlloc_4460_; 
v_reuseFailAlloc_4460_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4460_, 0, v_prec_4446_);
lean_ctor_set(v_reuseFailAlloc_4460_, 1, v_quotDepth_4447_);
lean_ctor_set(v_reuseFailAlloc_4460_, 2, v_savedPos_x3f_4449_);
lean_ctor_set(v_reuseFailAlloc_4460_, 3, v___x_4457_);
lean_ctor_set_uint8(v_reuseFailAlloc_4460_, sizeof(void*)*4, v_suppressInsideQuot_4448_);
v___x_4459_ = v_reuseFailAlloc_4460_;
goto v_reusejp_4458_;
}
v_reusejp_4458_:
{
return v___x_4459_;
}
}
else
{
lean_object* v___x_4462_; 
lean_dec_ref(v_forbiddenTks_4450_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 3, v_tks_4444_);
v___x_4462_ = v___x_4452_;
goto v_reusejp_4461_;
}
else
{
lean_object* v_reuseFailAlloc_4463_; 
v_reuseFailAlloc_4463_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4463_, 0, v_prec_4446_);
lean_ctor_set(v_reuseFailAlloc_4463_, 1, v_quotDepth_4447_);
lean_ctor_set(v_reuseFailAlloc_4463_, 2, v_savedPos_x3f_4449_);
lean_ctor_set(v_reuseFailAlloc_4463_, 3, v_tks_4444_);
lean_ctor_set_uint8(v_reuseFailAlloc_4463_, sizeof(void*)*4, v_suppressInsideQuot_4448_);
v___x_4462_ = v_reuseFailAlloc_4463_;
goto v_reusejp_4461_;
}
v_reusejp_4461_:
{
return v___x_4462_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___redArg(lean_object* v_tks_4465_, lean_object* v_p_4466_){
_start:
{
lean_object* v___f_4467_; lean_object* v___x_4468_; 
v___f_4467_ = lean_alloc_closure((void*)(l_Lean_Parser_withForbiddens___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4467_, 0, v_tks_4465_);
v___x_4468_ = l_Lean_Parser_adaptCacheableContext(v___f_4467_, v_p_4466_);
return v___x_4468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens(lean_object* v_tks_4469_, lean_object* v_p_4470_, lean_object* v___h_4471_){
_start:
{
lean_object* v___x_4472_; 
v___x_4472_ = l_Lean_Parser_withForbiddens___redArg(v_tks_4469_, v_p_4470_);
return v___x_4472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1(){
_start:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; 
v___x_4480_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1));
v___x_4481_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__2));
v___x_4482_ = l_Lean_addBuiltinDocString(v___x_4480_, v___x_4481_);
return v___x_4482_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___boxed(lean_object* v_a_4483_){
_start:
{
lean_object* v_res_4484_; 
v_res_4484_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1();
return v_res_4484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutForbidden___lam__0(lean_object* v_x_4487_){
_start:
{
lean_object* v_prec_4488_; lean_object* v_quotDepth_4489_; uint8_t v_suppressInsideQuot_4490_; lean_object* v_savedPos_x3f_4491_; lean_object* v___x_4493_; uint8_t v_isShared_4494_; uint8_t v_isSharedCheck_4499_; 
v_prec_4488_ = lean_ctor_get(v_x_4487_, 0);
v_quotDepth_4489_ = lean_ctor_get(v_x_4487_, 1);
v_suppressInsideQuot_4490_ = lean_ctor_get_uint8(v_x_4487_, sizeof(void*)*4);
v_savedPos_x3f_4491_ = lean_ctor_get(v_x_4487_, 2);
v_isSharedCheck_4499_ = !lean_is_exclusive(v_x_4487_);
if (v_isSharedCheck_4499_ == 0)
{
lean_object* v_unused_4500_; 
v_unused_4500_ = lean_ctor_get(v_x_4487_, 3);
lean_dec(v_unused_4500_);
v___x_4493_ = v_x_4487_;
v_isShared_4494_ = v_isSharedCheck_4499_;
goto v_resetjp_4492_;
}
else
{
lean_inc(v_savedPos_x3f_4491_);
lean_inc(v_quotDepth_4489_);
lean_inc(v_prec_4488_);
lean_dec(v_x_4487_);
v___x_4493_ = lean_box(0);
v_isShared_4494_ = v_isSharedCheck_4499_;
goto v_resetjp_4492_;
}
v_resetjp_4492_:
{
lean_object* v___x_4495_; lean_object* v___x_4497_; 
v___x_4495_ = ((lean_object*)(l_Lean_Parser_withoutForbidden___lam__0___closed__0));
if (v_isShared_4494_ == 0)
{
lean_ctor_set(v___x_4493_, 3, v___x_4495_);
v___x_4497_ = v___x_4493_;
goto v_reusejp_4496_;
}
else
{
lean_object* v_reuseFailAlloc_4498_; 
v_reuseFailAlloc_4498_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4498_, 0, v_prec_4488_);
lean_ctor_set(v_reuseFailAlloc_4498_, 1, v_quotDepth_4489_);
lean_ctor_set(v_reuseFailAlloc_4498_, 2, v_savedPos_x3f_4491_);
lean_ctor_set(v_reuseFailAlloc_4498_, 3, v___x_4495_);
lean_ctor_set_uint8(v_reuseFailAlloc_4498_, sizeof(void*)*4, v_suppressInsideQuot_4490_);
v___x_4497_ = v_reuseFailAlloc_4498_;
goto v_reusejp_4496_;
}
v_reusejp_4496_:
{
return v___x_4497_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutForbidden(lean_object* v_p_4502_){
_start:
{
lean_object* v___f_4503_; lean_object* v___x_4504_; 
v___f_4503_ = ((lean_object*)(l_Lean_Parser_withoutForbidden___closed__0));
v___x_4504_ = l_Lean_Parser_adaptCacheableContext(v___f_4503_, v_p_4502_);
return v___x_4504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1(){
_start:
{
lean_object* v___x_4512_; lean_object* v___x_4513_; lean_object* v___x_4514_; 
v___x_4512_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1));
v___x_4513_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__2));
v___x_4514_ = l_Lean_addBuiltinDocString(v___x_4512_, v___x_4513_);
return v___x_4514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___boxed(lean_object* v_a_4515_){
_start:
{
lean_object* v_res_4516_; 
v_res_4516_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1();
return v_res_4516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_eoiFn(lean_object* v_c_4518_, lean_object* v_s_4519_){
_start:
{
lean_object* v_pos_4520_; lean_object* v_toInputContext_4521_; uint8_t v___x_4522_; 
v_pos_4520_ = lean_ctor_get(v_s_4519_, 2);
v_toInputContext_4521_ = lean_ctor_get(v_c_4518_, 0);
v___x_4522_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_4521_, v_pos_4520_);
if (v___x_4522_ == 0)
{
lean_object* v___x_4523_; lean_object* v___x_4524_; 
v___x_4523_ = ((lean_object*)(l_Lean_Parser_eoiFn___closed__0));
v___x_4524_ = l_Lean_Parser_ParserState_mkError(v_s_4519_, v___x_4523_);
return v___x_4524_;
}
else
{
return v_s_4519_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_eoiFn___boxed(lean_object* v_c_4525_, lean_object* v_s_4526_){
_start:
{
lean_object* v_res_4527_; 
v_res_4527_ = l_Lean_Parser_eoiFn(v_c_4525_, v_s_4526_);
lean_dec_ref(v_c_4525_);
return v_res_4527_;
}
}
static lean_object* _init_l_Lean_Parser_eoi___closed__0(void){
_start:
{
lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; 
v___x_4528_ = lean_alloc_closure((void*)(l_Lean_Parser_eoiFn___boxed), 2, 0);
v___x_4529_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4530_, 0, v___x_4529_);
lean_ctor_set(v___x_4530_, 1, v___x_4528_);
return v___x_4530_;
}
}
static lean_object* _init_l_Lean_Parser_eoi(void){
_start:
{
lean_object* v___x_4531_; 
v___x_4531_ = lean_obj_once(&l_Lean_Parser_eoi___closed__0, &l_Lean_Parser_eoi___closed__0_once, _init_l_Lean_Parser_eoi___closed__0);
return v___x_4531_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(lean_object* v_k_4532_, lean_object* v_v_4533_, lean_object* v_t_4534_){
_start:
{
if (!lean_is_scalar(v_t_4534_))
{
lean_object* v_size_4535_; lean_object* v_k_4536_; lean_object* v_v_4537_; lean_object* v_l_4538_; lean_object* v_r_4539_; lean_object* v___x_4541_; uint8_t v_isShared_4542_; uint8_t v_isSharedCheck_4819_; 
v_size_4535_ = lean_ctor_get(v_t_4534_, 0);
v_k_4536_ = lean_ctor_get(v_t_4534_, 1);
v_v_4537_ = lean_ctor_get(v_t_4534_, 2);
v_l_4538_ = lean_ctor_get(v_t_4534_, 3);
v_r_4539_ = lean_ctor_get(v_t_4534_, 4);
v_isSharedCheck_4819_ = !lean_is_exclusive(v_t_4534_);
if (v_isSharedCheck_4819_ == 0)
{
v___x_4541_ = v_t_4534_;
v_isShared_4542_ = v_isSharedCheck_4819_;
goto v_resetjp_4540_;
}
else
{
lean_inc(v_r_4539_);
lean_inc(v_l_4538_);
lean_inc(v_v_4537_);
lean_inc(v_k_4536_);
lean_inc(v_size_4535_);
lean_dec(v_t_4534_);
v___x_4541_ = lean_box(0);
v_isShared_4542_ = v_isSharedCheck_4819_;
goto v_resetjp_4540_;
}
v_resetjp_4540_:
{
uint8_t v___x_4543_; 
v___x_4543_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4532_, v_k_4536_);
switch(v___x_4543_)
{
case 0:
{
lean_object* v_impl_4544_; lean_object* v___x_4545_; 
lean_dec(v_size_4535_);
v_impl_4544_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4532_, v_v_4533_, v_l_4538_);
v___x_4545_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_4539_))
{
lean_object* v_size_4546_; lean_object* v_size_4547_; lean_object* v_k_4548_; lean_object* v_v_4549_; lean_object* v_l_4550_; lean_object* v_r_4551_; lean_object* v___x_4552_; lean_object* v___x_4553_; uint8_t v___x_4554_; 
v_size_4546_ = lean_ctor_get(v_r_4539_, 0);
v_size_4547_ = lean_ctor_get(v_impl_4544_, 0);
v_k_4548_ = lean_ctor_get(v_impl_4544_, 1);
v_v_4549_ = lean_ctor_get(v_impl_4544_, 2);
v_l_4550_ = lean_ctor_get(v_impl_4544_, 3);
v_r_4551_ = lean_ctor_get(v_impl_4544_, 4);
lean_inc(v_r_4551_);
v___x_4552_ = lean_unsigned_to_nat(3u);
v___x_4553_ = lean_nat_mul(v___x_4552_, v_size_4546_);
v___x_4554_ = lean_nat_dec_lt(v___x_4553_, v_size_4547_);
lean_dec(v___x_4553_);
if (v___x_4554_ == 0)
{
lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4558_; 
lean_dec(v_r_4551_);
v___x_4555_ = lean_nat_add(v___x_4545_, v_size_4547_);
v___x_4556_ = lean_nat_add(v___x_4555_, v_size_4546_);
lean_dec(v___x_4555_);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 3, v_impl_4544_);
lean_ctor_set(v___x_4541_, 0, v___x_4556_);
v___x_4558_ = v___x_4541_;
goto v_reusejp_4557_;
}
else
{
lean_object* v_reuseFailAlloc_4559_; 
v_reuseFailAlloc_4559_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4559_, 0, v___x_4556_);
lean_ctor_set(v_reuseFailAlloc_4559_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4559_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4559_, 3, v_impl_4544_);
lean_ctor_set(v_reuseFailAlloc_4559_, 4, v_r_4539_);
v___x_4558_ = v_reuseFailAlloc_4559_;
goto v_reusejp_4557_;
}
v_reusejp_4557_:
{
return v___x_4558_;
}
}
else
{
lean_object* v___x_4561_; uint8_t v_isShared_4562_; uint8_t v_isSharedCheck_4625_; 
lean_inc(v_l_4550_);
lean_inc(v_v_4549_);
lean_inc(v_k_4548_);
lean_inc(v_size_4547_);
v_isSharedCheck_4625_ = !lean_is_exclusive(v_impl_4544_);
if (v_isSharedCheck_4625_ == 0)
{
lean_object* v_unused_4626_; lean_object* v_unused_4627_; lean_object* v_unused_4628_; lean_object* v_unused_4629_; lean_object* v_unused_4630_; 
v_unused_4626_ = lean_ctor_get(v_impl_4544_, 4);
lean_dec(v_unused_4626_);
v_unused_4627_ = lean_ctor_get(v_impl_4544_, 3);
lean_dec(v_unused_4627_);
v_unused_4628_ = lean_ctor_get(v_impl_4544_, 2);
lean_dec(v_unused_4628_);
v_unused_4629_ = lean_ctor_get(v_impl_4544_, 1);
lean_dec(v_unused_4629_);
v_unused_4630_ = lean_ctor_get(v_impl_4544_, 0);
lean_dec(v_unused_4630_);
v___x_4561_ = v_impl_4544_;
v_isShared_4562_ = v_isSharedCheck_4625_;
goto v_resetjp_4560_;
}
else
{
lean_dec(v_impl_4544_);
v___x_4561_ = lean_box(0);
v_isShared_4562_ = v_isSharedCheck_4625_;
goto v_resetjp_4560_;
}
v_resetjp_4560_:
{
lean_object* v_size_4563_; lean_object* v_size_4564_; lean_object* v_k_4565_; lean_object* v_v_4566_; lean_object* v_l_4567_; lean_object* v_r_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; uint8_t v___x_4571_; 
v_size_4563_ = lean_ctor_get(v_l_4550_, 0);
v_size_4564_ = lean_ctor_get(v_r_4551_, 0);
v_k_4565_ = lean_ctor_get(v_r_4551_, 1);
v_v_4566_ = lean_ctor_get(v_r_4551_, 2);
v_l_4567_ = lean_ctor_get(v_r_4551_, 3);
v_r_4568_ = lean_ctor_get(v_r_4551_, 4);
v___x_4569_ = lean_unsigned_to_nat(2u);
v___x_4570_ = lean_nat_mul(v___x_4569_, v_size_4563_);
v___x_4571_ = lean_nat_dec_lt(v_size_4564_, v___x_4570_);
lean_dec(v___x_4570_);
if (v___x_4571_ == 0)
{
lean_object* v___x_4573_; uint8_t v_isShared_4574_; uint8_t v_isSharedCheck_4600_; 
lean_inc(v_r_4568_);
lean_inc(v_l_4567_);
lean_inc(v_v_4566_);
lean_inc(v_k_4565_);
v_isSharedCheck_4600_ = !lean_is_exclusive(v_r_4551_);
if (v_isSharedCheck_4600_ == 0)
{
lean_object* v_unused_4601_; lean_object* v_unused_4602_; lean_object* v_unused_4603_; lean_object* v_unused_4604_; lean_object* v_unused_4605_; 
v_unused_4601_ = lean_ctor_get(v_r_4551_, 4);
lean_dec(v_unused_4601_);
v_unused_4602_ = lean_ctor_get(v_r_4551_, 3);
lean_dec(v_unused_4602_);
v_unused_4603_ = lean_ctor_get(v_r_4551_, 2);
lean_dec(v_unused_4603_);
v_unused_4604_ = lean_ctor_get(v_r_4551_, 1);
lean_dec(v_unused_4604_);
v_unused_4605_ = lean_ctor_get(v_r_4551_, 0);
lean_dec(v_unused_4605_);
v___x_4573_ = v_r_4551_;
v_isShared_4574_ = v_isSharedCheck_4600_;
goto v_resetjp_4572_;
}
else
{
lean_dec(v_r_4551_);
v___x_4573_ = lean_box(0);
v_isShared_4574_ = v_isSharedCheck_4600_;
goto v_resetjp_4572_;
}
v_resetjp_4572_:
{
lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___y_4578_; lean_object* v___y_4579_; lean_object* v___y_4580_; lean_object* v___x_4588_; lean_object* v___y_4590_; 
v___x_4575_ = lean_nat_add(v___x_4545_, v_size_4547_);
lean_dec(v_size_4547_);
v___x_4576_ = lean_nat_add(v___x_4575_, v_size_4546_);
lean_dec(v___x_4575_);
v___x_4588_ = lean_nat_add(v___x_4545_, v_size_4563_);
if (!lean_is_scalar(v_l_4567_))
{
lean_object* v_size_4598_; 
v_size_4598_ = lean_ctor_get(v_l_4567_, 0);
lean_inc(v_size_4598_);
v___y_4590_ = v_size_4598_;
goto v___jp_4589_;
}
else
{
lean_object* v___x_4599_; 
v___x_4599_ = lean_unsigned_to_nat(0u);
v___y_4590_ = v___x_4599_;
goto v___jp_4589_;
}
v___jp_4577_:
{
lean_object* v___x_4581_; lean_object* v___x_4583_; 
v___x_4581_ = lean_nat_add(v___y_4578_, v___y_4580_);
lean_dec(v___y_4580_);
lean_dec(v___y_4578_);
if (v_isShared_4574_ == 0)
{
lean_ctor_set(v___x_4573_, 4, v_r_4539_);
lean_ctor_set(v___x_4573_, 3, v_r_4568_);
lean_ctor_set(v___x_4573_, 2, v_v_4537_);
lean_ctor_set(v___x_4573_, 1, v_k_4536_);
lean_ctor_set(v___x_4573_, 0, v___x_4581_);
v___x_4583_ = v___x_4573_;
goto v_reusejp_4582_;
}
else
{
lean_object* v_reuseFailAlloc_4587_; 
v_reuseFailAlloc_4587_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4587_, 0, v___x_4581_);
lean_ctor_set(v_reuseFailAlloc_4587_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4587_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4587_, 3, v_r_4568_);
lean_ctor_set(v_reuseFailAlloc_4587_, 4, v_r_4539_);
v___x_4583_ = v_reuseFailAlloc_4587_;
goto v_reusejp_4582_;
}
v_reusejp_4582_:
{
lean_object* v___x_4585_; 
if (v_isShared_4562_ == 0)
{
lean_ctor_set(v___x_4561_, 4, v___x_4583_);
lean_ctor_set(v___x_4561_, 3, v___y_4579_);
lean_ctor_set(v___x_4561_, 2, v_v_4566_);
lean_ctor_set(v___x_4561_, 1, v_k_4565_);
lean_ctor_set(v___x_4561_, 0, v___x_4576_);
v___x_4585_ = v___x_4561_;
goto v_reusejp_4584_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v___x_4576_);
lean_ctor_set(v_reuseFailAlloc_4586_, 1, v_k_4565_);
lean_ctor_set(v_reuseFailAlloc_4586_, 2, v_v_4566_);
lean_ctor_set(v_reuseFailAlloc_4586_, 3, v___y_4579_);
lean_ctor_set(v_reuseFailAlloc_4586_, 4, v___x_4583_);
v___x_4585_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4584_;
}
v_reusejp_4584_:
{
return v___x_4585_;
}
}
}
v___jp_4589_:
{
lean_object* v___x_4591_; lean_object* v___x_4593_; 
v___x_4591_ = lean_nat_add(v___x_4588_, v___y_4590_);
lean_dec(v___y_4590_);
lean_dec(v___x_4588_);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v_l_4567_);
lean_ctor_set(v___x_4541_, 3, v_l_4550_);
lean_ctor_set(v___x_4541_, 2, v_v_4549_);
lean_ctor_set(v___x_4541_, 1, v_k_4548_);
lean_ctor_set(v___x_4541_, 0, v___x_4591_);
v___x_4593_ = v___x_4541_;
goto v_reusejp_4592_;
}
else
{
lean_object* v_reuseFailAlloc_4597_; 
v_reuseFailAlloc_4597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4597_, 0, v___x_4591_);
lean_ctor_set(v_reuseFailAlloc_4597_, 1, v_k_4548_);
lean_ctor_set(v_reuseFailAlloc_4597_, 2, v_v_4549_);
lean_ctor_set(v_reuseFailAlloc_4597_, 3, v_l_4550_);
lean_ctor_set(v_reuseFailAlloc_4597_, 4, v_l_4567_);
v___x_4593_ = v_reuseFailAlloc_4597_;
goto v_reusejp_4592_;
}
v_reusejp_4592_:
{
lean_object* v___x_4594_; 
v___x_4594_ = lean_nat_add(v___x_4545_, v_size_4546_);
if (!lean_is_scalar(v_r_4568_))
{
lean_object* v_size_4595_; 
v_size_4595_ = lean_ctor_get(v_r_4568_, 0);
lean_inc(v_size_4595_);
v___y_4578_ = v___x_4594_;
v___y_4579_ = v___x_4593_;
v___y_4580_ = v_size_4595_;
goto v___jp_4577_;
}
else
{
lean_object* v___x_4596_; 
v___x_4596_ = lean_unsigned_to_nat(0u);
v___y_4578_ = v___x_4594_;
v___y_4579_ = v___x_4593_;
v___y_4580_ = v___x_4596_;
goto v___jp_4577_;
}
}
}
}
}
else
{
lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4611_; 
lean_del_object(v___x_4541_);
v___x_4606_ = lean_nat_add(v___x_4545_, v_size_4547_);
lean_dec(v_size_4547_);
v___x_4607_ = lean_nat_add(v___x_4606_, v_size_4546_);
lean_dec(v___x_4606_);
v___x_4608_ = lean_nat_add(v___x_4545_, v_size_4546_);
v___x_4609_ = lean_nat_add(v___x_4608_, v_size_4564_);
lean_dec(v___x_4608_);
lean_inc_ref(v_r_4539_);
if (v_isShared_4562_ == 0)
{
lean_ctor_set(v___x_4561_, 4, v_r_4539_);
lean_ctor_set(v___x_4561_, 3, v_r_4551_);
lean_ctor_set(v___x_4561_, 2, v_v_4537_);
lean_ctor_set(v___x_4561_, 1, v_k_4536_);
lean_ctor_set(v___x_4561_, 0, v___x_4609_);
v___x_4611_ = v___x_4561_;
goto v_reusejp_4610_;
}
else
{
lean_object* v_reuseFailAlloc_4624_; 
v_reuseFailAlloc_4624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4624_, 0, v___x_4609_);
lean_ctor_set(v_reuseFailAlloc_4624_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4624_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4624_, 3, v_r_4551_);
lean_ctor_set(v_reuseFailAlloc_4624_, 4, v_r_4539_);
v___x_4611_ = v_reuseFailAlloc_4624_;
goto v_reusejp_4610_;
}
v_reusejp_4610_:
{
lean_object* v___x_4613_; uint8_t v_isShared_4614_; uint8_t v_isSharedCheck_4618_; 
v_isSharedCheck_4618_ = !lean_is_exclusive(v_r_4539_);
if (v_isSharedCheck_4618_ == 0)
{
lean_object* v_unused_4619_; lean_object* v_unused_4620_; lean_object* v_unused_4621_; lean_object* v_unused_4622_; lean_object* v_unused_4623_; 
v_unused_4619_ = lean_ctor_get(v_r_4539_, 4);
lean_dec(v_unused_4619_);
v_unused_4620_ = lean_ctor_get(v_r_4539_, 3);
lean_dec(v_unused_4620_);
v_unused_4621_ = lean_ctor_get(v_r_4539_, 2);
lean_dec(v_unused_4621_);
v_unused_4622_ = lean_ctor_get(v_r_4539_, 1);
lean_dec(v_unused_4622_);
v_unused_4623_ = lean_ctor_get(v_r_4539_, 0);
lean_dec(v_unused_4623_);
v___x_4613_ = v_r_4539_;
v_isShared_4614_ = v_isSharedCheck_4618_;
goto v_resetjp_4612_;
}
else
{
lean_dec(v_r_4539_);
v___x_4613_ = lean_box(0);
v_isShared_4614_ = v_isSharedCheck_4618_;
goto v_resetjp_4612_;
}
v_resetjp_4612_:
{
lean_object* v___x_4616_; 
if (v_isShared_4614_ == 0)
{
lean_ctor_set(v___x_4613_, 4, v___x_4611_);
lean_ctor_set(v___x_4613_, 3, v_l_4550_);
lean_ctor_set(v___x_4613_, 2, v_v_4549_);
lean_ctor_set(v___x_4613_, 1, v_k_4548_);
lean_ctor_set(v___x_4613_, 0, v___x_4607_);
v___x_4616_ = v___x_4613_;
goto v_reusejp_4615_;
}
else
{
lean_object* v_reuseFailAlloc_4617_; 
v_reuseFailAlloc_4617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4617_, 0, v___x_4607_);
lean_ctor_set(v_reuseFailAlloc_4617_, 1, v_k_4548_);
lean_ctor_set(v_reuseFailAlloc_4617_, 2, v_v_4549_);
lean_ctor_set(v_reuseFailAlloc_4617_, 3, v_l_4550_);
lean_ctor_set(v_reuseFailAlloc_4617_, 4, v___x_4611_);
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
}
}
}
else
{
lean_object* v_l_4631_; 
v_l_4631_ = lean_ctor_get(v_impl_4544_, 3);
if (!lean_is_scalar(v_l_4631_))
{
lean_object* v_r_4632_; lean_object* v_k_4633_; lean_object* v_v_4634_; lean_object* v___x_4636_; uint8_t v_isShared_4637_; uint8_t v_isSharedCheck_4645_; 
lean_inc_ref(v_l_4631_);
v_r_4632_ = lean_ctor_get(v_impl_4544_, 4);
v_k_4633_ = lean_ctor_get(v_impl_4544_, 1);
v_v_4634_ = lean_ctor_get(v_impl_4544_, 2);
v_isSharedCheck_4645_ = !lean_is_exclusive(v_impl_4544_);
if (v_isSharedCheck_4645_ == 0)
{
lean_object* v_unused_4646_; lean_object* v_unused_4647_; 
v_unused_4646_ = lean_ctor_get(v_impl_4544_, 3);
lean_dec(v_unused_4646_);
v_unused_4647_ = lean_ctor_get(v_impl_4544_, 0);
lean_dec(v_unused_4647_);
v___x_4636_ = v_impl_4544_;
v_isShared_4637_ = v_isSharedCheck_4645_;
goto v_resetjp_4635_;
}
else
{
lean_inc(v_r_4632_);
lean_inc(v_v_4634_);
lean_inc(v_k_4633_);
lean_dec(v_impl_4544_);
v___x_4636_ = lean_box(0);
v_isShared_4637_ = v_isSharedCheck_4645_;
goto v_resetjp_4635_;
}
v_resetjp_4635_:
{
lean_object* v___x_4638_; lean_object* v___x_4640_; 
v___x_4638_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4632_);
if (v_isShared_4637_ == 0)
{
lean_ctor_set(v___x_4636_, 3, v_r_4632_);
lean_ctor_set(v___x_4636_, 2, v_v_4537_);
lean_ctor_set(v___x_4636_, 1, v_k_4536_);
lean_ctor_set(v___x_4636_, 0, v___x_4545_);
v___x_4640_ = v___x_4636_;
goto v_reusejp_4639_;
}
else
{
lean_object* v_reuseFailAlloc_4644_; 
v_reuseFailAlloc_4644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4644_, 0, v___x_4545_);
lean_ctor_set(v_reuseFailAlloc_4644_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4644_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4644_, 3, v_r_4632_);
lean_ctor_set(v_reuseFailAlloc_4644_, 4, v_r_4632_);
v___x_4640_ = v_reuseFailAlloc_4644_;
goto v_reusejp_4639_;
}
v_reusejp_4639_:
{
lean_object* v___x_4642_; 
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v___x_4640_);
lean_ctor_set(v___x_4541_, 3, v_l_4631_);
lean_ctor_set(v___x_4541_, 2, v_v_4634_);
lean_ctor_set(v___x_4541_, 1, v_k_4633_);
lean_ctor_set(v___x_4541_, 0, v___x_4638_);
v___x_4642_ = v___x_4541_;
goto v_reusejp_4641_;
}
else
{
lean_object* v_reuseFailAlloc_4643_; 
v_reuseFailAlloc_4643_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4643_, 0, v___x_4638_);
lean_ctor_set(v_reuseFailAlloc_4643_, 1, v_k_4633_);
lean_ctor_set(v_reuseFailAlloc_4643_, 2, v_v_4634_);
lean_ctor_set(v_reuseFailAlloc_4643_, 3, v_l_4631_);
lean_ctor_set(v_reuseFailAlloc_4643_, 4, v___x_4640_);
v___x_4642_ = v_reuseFailAlloc_4643_;
goto v_reusejp_4641_;
}
v_reusejp_4641_:
{
return v___x_4642_;
}
}
}
}
else
{
lean_object* v_r_4648_; 
v_r_4648_ = lean_ctor_get(v_impl_4544_, 4);
lean_inc(v_r_4648_);
if (!lean_is_scalar(v_r_4648_))
{
lean_object* v_k_4649_; lean_object* v_v_4650_; lean_object* v___x_4652_; uint8_t v_isShared_4653_; uint8_t v_isSharedCheck_4673_; 
lean_inc(v_l_4631_);
v_k_4649_ = lean_ctor_get(v_impl_4544_, 1);
v_v_4650_ = lean_ctor_get(v_impl_4544_, 2);
v_isSharedCheck_4673_ = !lean_is_exclusive(v_impl_4544_);
if (v_isSharedCheck_4673_ == 0)
{
lean_object* v_unused_4674_; lean_object* v_unused_4675_; lean_object* v_unused_4676_; 
v_unused_4674_ = lean_ctor_get(v_impl_4544_, 4);
lean_dec(v_unused_4674_);
v_unused_4675_ = lean_ctor_get(v_impl_4544_, 3);
lean_dec(v_unused_4675_);
v_unused_4676_ = lean_ctor_get(v_impl_4544_, 0);
lean_dec(v_unused_4676_);
v___x_4652_ = v_impl_4544_;
v_isShared_4653_ = v_isSharedCheck_4673_;
goto v_resetjp_4651_;
}
else
{
lean_inc(v_v_4650_);
lean_inc(v_k_4649_);
lean_dec(v_impl_4544_);
v___x_4652_ = lean_box(0);
v_isShared_4653_ = v_isSharedCheck_4673_;
goto v_resetjp_4651_;
}
v_resetjp_4651_:
{
lean_object* v_k_4654_; lean_object* v_v_4655_; lean_object* v___x_4657_; uint8_t v_isShared_4658_; uint8_t v_isSharedCheck_4669_; 
v_k_4654_ = lean_ctor_get(v_r_4648_, 1);
v_v_4655_ = lean_ctor_get(v_r_4648_, 2);
v_isSharedCheck_4669_ = !lean_is_exclusive(v_r_4648_);
if (v_isSharedCheck_4669_ == 0)
{
lean_object* v_unused_4670_; lean_object* v_unused_4671_; lean_object* v_unused_4672_; 
v_unused_4670_ = lean_ctor_get(v_r_4648_, 4);
lean_dec(v_unused_4670_);
v_unused_4671_ = lean_ctor_get(v_r_4648_, 3);
lean_dec(v_unused_4671_);
v_unused_4672_ = lean_ctor_get(v_r_4648_, 0);
lean_dec(v_unused_4672_);
v___x_4657_ = v_r_4648_;
v_isShared_4658_ = v_isSharedCheck_4669_;
goto v_resetjp_4656_;
}
else
{
lean_inc(v_v_4655_);
lean_inc(v_k_4654_);
lean_dec(v_r_4648_);
v___x_4657_ = lean_box(0);
v_isShared_4658_ = v_isSharedCheck_4669_;
goto v_resetjp_4656_;
}
v_resetjp_4656_:
{
lean_object* v___x_4659_; lean_object* v___x_4661_; 
v___x_4659_ = lean_unsigned_to_nat(3u);
if (v_isShared_4658_ == 0)
{
lean_ctor_set(v___x_4657_, 4, v_l_4631_);
lean_ctor_set(v___x_4657_, 3, v_l_4631_);
lean_ctor_set(v___x_4657_, 2, v_v_4650_);
lean_ctor_set(v___x_4657_, 1, v_k_4649_);
lean_ctor_set(v___x_4657_, 0, v___x_4545_);
v___x_4661_ = v___x_4657_;
goto v_reusejp_4660_;
}
else
{
lean_object* v_reuseFailAlloc_4668_; 
v_reuseFailAlloc_4668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4668_, 0, v___x_4545_);
lean_ctor_set(v_reuseFailAlloc_4668_, 1, v_k_4649_);
lean_ctor_set(v_reuseFailAlloc_4668_, 2, v_v_4650_);
lean_ctor_set(v_reuseFailAlloc_4668_, 3, v_l_4631_);
lean_ctor_set(v_reuseFailAlloc_4668_, 4, v_l_4631_);
v___x_4661_ = v_reuseFailAlloc_4668_;
goto v_reusejp_4660_;
}
v_reusejp_4660_:
{
lean_object* v___x_4663_; 
if (v_isShared_4653_ == 0)
{
lean_ctor_set(v___x_4652_, 4, v_l_4631_);
lean_ctor_set(v___x_4652_, 2, v_v_4537_);
lean_ctor_set(v___x_4652_, 1, v_k_4536_);
lean_ctor_set(v___x_4652_, 0, v___x_4545_);
v___x_4663_ = v___x_4652_;
goto v_reusejp_4662_;
}
else
{
lean_object* v_reuseFailAlloc_4667_; 
v_reuseFailAlloc_4667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4667_, 0, v___x_4545_);
lean_ctor_set(v_reuseFailAlloc_4667_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4667_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4667_, 3, v_l_4631_);
lean_ctor_set(v_reuseFailAlloc_4667_, 4, v_l_4631_);
v___x_4663_ = v_reuseFailAlloc_4667_;
goto v_reusejp_4662_;
}
v_reusejp_4662_:
{
lean_object* v___x_4665_; 
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v___x_4663_);
lean_ctor_set(v___x_4541_, 3, v___x_4661_);
lean_ctor_set(v___x_4541_, 2, v_v_4655_);
lean_ctor_set(v___x_4541_, 1, v_k_4654_);
lean_ctor_set(v___x_4541_, 0, v___x_4659_);
v___x_4665_ = v___x_4541_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4666_; 
v_reuseFailAlloc_4666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4666_, 0, v___x_4659_);
lean_ctor_set(v_reuseFailAlloc_4666_, 1, v_k_4654_);
lean_ctor_set(v_reuseFailAlloc_4666_, 2, v_v_4655_);
lean_ctor_set(v_reuseFailAlloc_4666_, 3, v___x_4661_);
lean_ctor_set(v_reuseFailAlloc_4666_, 4, v___x_4663_);
v___x_4665_ = v_reuseFailAlloc_4666_;
goto v_reusejp_4664_;
}
v_reusejp_4664_:
{
return v___x_4665_;
}
}
}
}
}
}
else
{
lean_object* v___x_4677_; lean_object* v___x_4679_; 
v___x_4677_ = lean_unsigned_to_nat(2u);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v_r_4648_);
lean_ctor_set(v___x_4541_, 3, v_impl_4544_);
lean_ctor_set(v___x_4541_, 0, v___x_4677_);
v___x_4679_ = v___x_4541_;
goto v_reusejp_4678_;
}
else
{
lean_object* v_reuseFailAlloc_4680_; 
v_reuseFailAlloc_4680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4680_, 0, v___x_4677_);
lean_ctor_set(v_reuseFailAlloc_4680_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4680_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4680_, 3, v_impl_4544_);
lean_ctor_set(v_reuseFailAlloc_4680_, 4, v_r_4648_);
v___x_4679_ = v_reuseFailAlloc_4680_;
goto v_reusejp_4678_;
}
v_reusejp_4678_:
{
return v___x_4679_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4682_; 
lean_dec(v_v_4537_);
lean_dec(v_k_4536_);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 2, v_v_4533_);
lean_ctor_set(v___x_4541_, 1, v_k_4532_);
v___x_4682_ = v___x_4541_;
goto v_reusejp_4681_;
}
else
{
lean_object* v_reuseFailAlloc_4683_; 
v_reuseFailAlloc_4683_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4683_, 0, v_size_4535_);
lean_ctor_set(v_reuseFailAlloc_4683_, 1, v_k_4532_);
lean_ctor_set(v_reuseFailAlloc_4683_, 2, v_v_4533_);
lean_ctor_set(v_reuseFailAlloc_4683_, 3, v_l_4538_);
lean_ctor_set(v_reuseFailAlloc_4683_, 4, v_r_4539_);
v___x_4682_ = v_reuseFailAlloc_4683_;
goto v_reusejp_4681_;
}
v_reusejp_4681_:
{
return v___x_4682_;
}
}
case 2:
{
lean_object* v_impl_4684_; lean_object* v___x_4685_; 
lean_dec(v_size_4535_);
v_impl_4684_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4532_, v_v_4533_, v_r_4539_);
v___x_4685_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_4538_))
{
lean_object* v_size_4686_; lean_object* v_size_4687_; lean_object* v_k_4688_; lean_object* v_v_4689_; lean_object* v_l_4690_; lean_object* v_r_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; uint8_t v___x_4694_; 
v_size_4686_ = lean_ctor_get(v_l_4538_, 0);
v_size_4687_ = lean_ctor_get(v_impl_4684_, 0);
v_k_4688_ = lean_ctor_get(v_impl_4684_, 1);
v_v_4689_ = lean_ctor_get(v_impl_4684_, 2);
v_l_4690_ = lean_ctor_get(v_impl_4684_, 3);
lean_inc(v_l_4690_);
v_r_4691_ = lean_ctor_get(v_impl_4684_, 4);
v___x_4692_ = lean_unsigned_to_nat(3u);
v___x_4693_ = lean_nat_mul(v___x_4692_, v_size_4686_);
v___x_4694_ = lean_nat_dec_lt(v___x_4693_, v_size_4687_);
lean_dec(v___x_4693_);
if (v___x_4694_ == 0)
{
lean_object* v___x_4695_; lean_object* v___x_4696_; lean_object* v___x_4698_; 
lean_dec(v_l_4690_);
v___x_4695_ = lean_nat_add(v___x_4685_, v_size_4686_);
v___x_4696_ = lean_nat_add(v___x_4695_, v_size_4687_);
lean_dec(v___x_4695_);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v_impl_4684_);
lean_ctor_set(v___x_4541_, 0, v___x_4696_);
v___x_4698_ = v___x_4541_;
goto v_reusejp_4697_;
}
else
{
lean_object* v_reuseFailAlloc_4699_; 
v_reuseFailAlloc_4699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4699_, 0, v___x_4696_);
lean_ctor_set(v_reuseFailAlloc_4699_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4699_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4699_, 3, v_l_4538_);
lean_ctor_set(v_reuseFailAlloc_4699_, 4, v_impl_4684_);
v___x_4698_ = v_reuseFailAlloc_4699_;
goto v_reusejp_4697_;
}
v_reusejp_4697_:
{
return v___x_4698_;
}
}
else
{
lean_object* v___x_4701_; uint8_t v_isShared_4702_; uint8_t v_isSharedCheck_4763_; 
lean_inc(v_r_4691_);
lean_inc(v_v_4689_);
lean_inc(v_k_4688_);
lean_inc(v_size_4687_);
v_isSharedCheck_4763_ = !lean_is_exclusive(v_impl_4684_);
if (v_isSharedCheck_4763_ == 0)
{
lean_object* v_unused_4764_; lean_object* v_unused_4765_; lean_object* v_unused_4766_; lean_object* v_unused_4767_; lean_object* v_unused_4768_; 
v_unused_4764_ = lean_ctor_get(v_impl_4684_, 4);
lean_dec(v_unused_4764_);
v_unused_4765_ = lean_ctor_get(v_impl_4684_, 3);
lean_dec(v_unused_4765_);
v_unused_4766_ = lean_ctor_get(v_impl_4684_, 2);
lean_dec(v_unused_4766_);
v_unused_4767_ = lean_ctor_get(v_impl_4684_, 1);
lean_dec(v_unused_4767_);
v_unused_4768_ = lean_ctor_get(v_impl_4684_, 0);
lean_dec(v_unused_4768_);
v___x_4701_ = v_impl_4684_;
v_isShared_4702_ = v_isSharedCheck_4763_;
goto v_resetjp_4700_;
}
else
{
lean_dec(v_impl_4684_);
v___x_4701_ = lean_box(0);
v_isShared_4702_ = v_isSharedCheck_4763_;
goto v_resetjp_4700_;
}
v_resetjp_4700_:
{
lean_object* v_size_4703_; lean_object* v_k_4704_; lean_object* v_v_4705_; lean_object* v_l_4706_; lean_object* v_r_4707_; lean_object* v_size_4708_; lean_object* v___x_4709_; lean_object* v___x_4710_; uint8_t v___x_4711_; 
v_size_4703_ = lean_ctor_get(v_l_4690_, 0);
v_k_4704_ = lean_ctor_get(v_l_4690_, 1);
v_v_4705_ = lean_ctor_get(v_l_4690_, 2);
v_l_4706_ = lean_ctor_get(v_l_4690_, 3);
v_r_4707_ = lean_ctor_get(v_l_4690_, 4);
v_size_4708_ = lean_ctor_get(v_r_4691_, 0);
v___x_4709_ = lean_unsigned_to_nat(2u);
v___x_4710_ = lean_nat_mul(v___x_4709_, v_size_4708_);
v___x_4711_ = lean_nat_dec_lt(v_size_4703_, v___x_4710_);
lean_dec(v___x_4710_);
if (v___x_4711_ == 0)
{
lean_object* v___x_4713_; uint8_t v_isShared_4714_; uint8_t v_isSharedCheck_4739_; 
lean_inc(v_r_4707_);
lean_inc(v_l_4706_);
lean_inc(v_v_4705_);
lean_inc(v_k_4704_);
v_isSharedCheck_4739_ = !lean_is_exclusive(v_l_4690_);
if (v_isSharedCheck_4739_ == 0)
{
lean_object* v_unused_4740_; lean_object* v_unused_4741_; lean_object* v_unused_4742_; lean_object* v_unused_4743_; lean_object* v_unused_4744_; 
v_unused_4740_ = lean_ctor_get(v_l_4690_, 4);
lean_dec(v_unused_4740_);
v_unused_4741_ = lean_ctor_get(v_l_4690_, 3);
lean_dec(v_unused_4741_);
v_unused_4742_ = lean_ctor_get(v_l_4690_, 2);
lean_dec(v_unused_4742_);
v_unused_4743_ = lean_ctor_get(v_l_4690_, 1);
lean_dec(v_unused_4743_);
v_unused_4744_ = lean_ctor_get(v_l_4690_, 0);
lean_dec(v_unused_4744_);
v___x_4713_ = v_l_4690_;
v_isShared_4714_ = v_isSharedCheck_4739_;
goto v_resetjp_4712_;
}
else
{
lean_dec(v_l_4690_);
v___x_4713_ = lean_box(0);
v_isShared_4714_ = v_isSharedCheck_4739_;
goto v_resetjp_4712_;
}
v_resetjp_4712_:
{
lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___y_4718_; lean_object* v___y_4719_; lean_object* v___y_4720_; lean_object* v___y_4729_; 
v___x_4715_ = lean_nat_add(v___x_4685_, v_size_4686_);
v___x_4716_ = lean_nat_add(v___x_4715_, v_size_4687_);
lean_dec(v_size_4687_);
if (!lean_is_scalar(v_l_4706_))
{
lean_object* v_size_4737_; 
v_size_4737_ = lean_ctor_get(v_l_4706_, 0);
lean_inc(v_size_4737_);
v___y_4729_ = v_size_4737_;
goto v___jp_4728_;
}
else
{
lean_object* v___x_4738_; 
v___x_4738_ = lean_unsigned_to_nat(0u);
v___y_4729_ = v___x_4738_;
goto v___jp_4728_;
}
v___jp_4717_:
{
lean_object* v___x_4721_; lean_object* v___x_4723_; 
v___x_4721_ = lean_nat_add(v___y_4718_, v___y_4720_);
lean_dec(v___y_4720_);
lean_dec(v___y_4718_);
if (v_isShared_4714_ == 0)
{
lean_ctor_set(v___x_4713_, 4, v_r_4691_);
lean_ctor_set(v___x_4713_, 3, v_r_4707_);
lean_ctor_set(v___x_4713_, 2, v_v_4689_);
lean_ctor_set(v___x_4713_, 1, v_k_4688_);
lean_ctor_set(v___x_4713_, 0, v___x_4721_);
v___x_4723_ = v___x_4713_;
goto v_reusejp_4722_;
}
else
{
lean_object* v_reuseFailAlloc_4727_; 
v_reuseFailAlloc_4727_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4727_, 0, v___x_4721_);
lean_ctor_set(v_reuseFailAlloc_4727_, 1, v_k_4688_);
lean_ctor_set(v_reuseFailAlloc_4727_, 2, v_v_4689_);
lean_ctor_set(v_reuseFailAlloc_4727_, 3, v_r_4707_);
lean_ctor_set(v_reuseFailAlloc_4727_, 4, v_r_4691_);
v___x_4723_ = v_reuseFailAlloc_4727_;
goto v_reusejp_4722_;
}
v_reusejp_4722_:
{
lean_object* v___x_4725_; 
if (v_isShared_4702_ == 0)
{
lean_ctor_set(v___x_4701_, 4, v___x_4723_);
lean_ctor_set(v___x_4701_, 3, v___y_4719_);
lean_ctor_set(v___x_4701_, 2, v_v_4705_);
lean_ctor_set(v___x_4701_, 1, v_k_4704_);
lean_ctor_set(v___x_4701_, 0, v___x_4716_);
v___x_4725_ = v___x_4701_;
goto v_reusejp_4724_;
}
else
{
lean_object* v_reuseFailAlloc_4726_; 
v_reuseFailAlloc_4726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4726_, 0, v___x_4716_);
lean_ctor_set(v_reuseFailAlloc_4726_, 1, v_k_4704_);
lean_ctor_set(v_reuseFailAlloc_4726_, 2, v_v_4705_);
lean_ctor_set(v_reuseFailAlloc_4726_, 3, v___y_4719_);
lean_ctor_set(v_reuseFailAlloc_4726_, 4, v___x_4723_);
v___x_4725_ = v_reuseFailAlloc_4726_;
goto v_reusejp_4724_;
}
v_reusejp_4724_:
{
return v___x_4725_;
}
}
}
v___jp_4728_:
{
lean_object* v___x_4730_; lean_object* v___x_4732_; 
v___x_4730_ = lean_nat_add(v___x_4715_, v___y_4729_);
lean_dec(v___y_4729_);
lean_dec(v___x_4715_);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v_l_4706_);
lean_ctor_set(v___x_4541_, 0, v___x_4730_);
v___x_4732_ = v___x_4541_;
goto v_reusejp_4731_;
}
else
{
lean_object* v_reuseFailAlloc_4736_; 
v_reuseFailAlloc_4736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4736_, 0, v___x_4730_);
lean_ctor_set(v_reuseFailAlloc_4736_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4736_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4736_, 3, v_l_4538_);
lean_ctor_set(v_reuseFailAlloc_4736_, 4, v_l_4706_);
v___x_4732_ = v_reuseFailAlloc_4736_;
goto v_reusejp_4731_;
}
v_reusejp_4731_:
{
lean_object* v___x_4733_; 
v___x_4733_ = lean_nat_add(v___x_4685_, v_size_4708_);
if (!lean_is_scalar(v_r_4707_))
{
lean_object* v_size_4734_; 
v_size_4734_ = lean_ctor_get(v_r_4707_, 0);
lean_inc(v_size_4734_);
v___y_4718_ = v___x_4733_;
v___y_4719_ = v___x_4732_;
v___y_4720_ = v_size_4734_;
goto v___jp_4717_;
}
else
{
lean_object* v___x_4735_; 
v___x_4735_ = lean_unsigned_to_nat(0u);
v___y_4718_ = v___x_4733_;
v___y_4719_ = v___x_4732_;
v___y_4720_ = v___x_4735_;
goto v___jp_4717_;
}
}
}
}
}
else
{
lean_object* v___x_4745_; lean_object* v___x_4746_; lean_object* v___x_4747_; lean_object* v___x_4749_; 
lean_del_object(v___x_4541_);
v___x_4745_ = lean_nat_add(v___x_4685_, v_size_4686_);
v___x_4746_ = lean_nat_add(v___x_4745_, v_size_4687_);
lean_dec(v_size_4687_);
v___x_4747_ = lean_nat_add(v___x_4745_, v_size_4703_);
lean_dec(v___x_4745_);
lean_inc_ref(v_l_4538_);
if (v_isShared_4702_ == 0)
{
lean_ctor_set(v___x_4701_, 4, v_l_4690_);
lean_ctor_set(v___x_4701_, 3, v_l_4538_);
lean_ctor_set(v___x_4701_, 2, v_v_4537_);
lean_ctor_set(v___x_4701_, 1, v_k_4536_);
lean_ctor_set(v___x_4701_, 0, v___x_4747_);
v___x_4749_ = v___x_4701_;
goto v_reusejp_4748_;
}
else
{
lean_object* v_reuseFailAlloc_4762_; 
v_reuseFailAlloc_4762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4762_, 0, v___x_4747_);
lean_ctor_set(v_reuseFailAlloc_4762_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4762_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4762_, 3, v_l_4538_);
lean_ctor_set(v_reuseFailAlloc_4762_, 4, v_l_4690_);
v___x_4749_ = v_reuseFailAlloc_4762_;
goto v_reusejp_4748_;
}
v_reusejp_4748_:
{
lean_object* v___x_4751_; uint8_t v_isShared_4752_; uint8_t v_isSharedCheck_4756_; 
v_isSharedCheck_4756_ = !lean_is_exclusive(v_l_4538_);
if (v_isSharedCheck_4756_ == 0)
{
lean_object* v_unused_4757_; lean_object* v_unused_4758_; lean_object* v_unused_4759_; lean_object* v_unused_4760_; lean_object* v_unused_4761_; 
v_unused_4757_ = lean_ctor_get(v_l_4538_, 4);
lean_dec(v_unused_4757_);
v_unused_4758_ = lean_ctor_get(v_l_4538_, 3);
lean_dec(v_unused_4758_);
v_unused_4759_ = lean_ctor_get(v_l_4538_, 2);
lean_dec(v_unused_4759_);
v_unused_4760_ = lean_ctor_get(v_l_4538_, 1);
lean_dec(v_unused_4760_);
v_unused_4761_ = lean_ctor_get(v_l_4538_, 0);
lean_dec(v_unused_4761_);
v___x_4751_ = v_l_4538_;
v_isShared_4752_ = v_isSharedCheck_4756_;
goto v_resetjp_4750_;
}
else
{
lean_dec(v_l_4538_);
v___x_4751_ = lean_box(0);
v_isShared_4752_ = v_isSharedCheck_4756_;
goto v_resetjp_4750_;
}
v_resetjp_4750_:
{
lean_object* v___x_4754_; 
if (v_isShared_4752_ == 0)
{
lean_ctor_set(v___x_4751_, 4, v_r_4691_);
lean_ctor_set(v___x_4751_, 3, v___x_4749_);
lean_ctor_set(v___x_4751_, 2, v_v_4689_);
lean_ctor_set(v___x_4751_, 1, v_k_4688_);
lean_ctor_set(v___x_4751_, 0, v___x_4746_);
v___x_4754_ = v___x_4751_;
goto v_reusejp_4753_;
}
else
{
lean_object* v_reuseFailAlloc_4755_; 
v_reuseFailAlloc_4755_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4755_, 0, v___x_4746_);
lean_ctor_set(v_reuseFailAlloc_4755_, 1, v_k_4688_);
lean_ctor_set(v_reuseFailAlloc_4755_, 2, v_v_4689_);
lean_ctor_set(v_reuseFailAlloc_4755_, 3, v___x_4749_);
lean_ctor_set(v_reuseFailAlloc_4755_, 4, v_r_4691_);
v___x_4754_ = v_reuseFailAlloc_4755_;
goto v_reusejp_4753_;
}
v_reusejp_4753_:
{
return v___x_4754_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4769_; 
v_l_4769_ = lean_ctor_get(v_impl_4684_, 3);
lean_inc(v_l_4769_);
if (!lean_is_scalar(v_l_4769_))
{
lean_object* v_r_4770_; lean_object* v_k_4771_; lean_object* v_v_4772_; lean_object* v___x_4774_; uint8_t v_isShared_4775_; uint8_t v_isSharedCheck_4795_; 
v_r_4770_ = lean_ctor_get(v_impl_4684_, 4);
v_k_4771_ = lean_ctor_get(v_impl_4684_, 1);
v_v_4772_ = lean_ctor_get(v_impl_4684_, 2);
v_isSharedCheck_4795_ = !lean_is_exclusive(v_impl_4684_);
if (v_isSharedCheck_4795_ == 0)
{
lean_object* v_unused_4796_; lean_object* v_unused_4797_; 
v_unused_4796_ = lean_ctor_get(v_impl_4684_, 3);
lean_dec(v_unused_4796_);
v_unused_4797_ = lean_ctor_get(v_impl_4684_, 0);
lean_dec(v_unused_4797_);
v___x_4774_ = v_impl_4684_;
v_isShared_4775_ = v_isSharedCheck_4795_;
goto v_resetjp_4773_;
}
else
{
lean_inc(v_r_4770_);
lean_inc(v_v_4772_);
lean_inc(v_k_4771_);
lean_dec(v_impl_4684_);
v___x_4774_ = lean_box(0);
v_isShared_4775_ = v_isSharedCheck_4795_;
goto v_resetjp_4773_;
}
v_resetjp_4773_:
{
lean_object* v_k_4776_; lean_object* v_v_4777_; lean_object* v___x_4779_; uint8_t v_isShared_4780_; uint8_t v_isSharedCheck_4791_; 
v_k_4776_ = lean_ctor_get(v_l_4769_, 1);
v_v_4777_ = lean_ctor_get(v_l_4769_, 2);
v_isSharedCheck_4791_ = !lean_is_exclusive(v_l_4769_);
if (v_isSharedCheck_4791_ == 0)
{
lean_object* v_unused_4792_; lean_object* v_unused_4793_; lean_object* v_unused_4794_; 
v_unused_4792_ = lean_ctor_get(v_l_4769_, 4);
lean_dec(v_unused_4792_);
v_unused_4793_ = lean_ctor_get(v_l_4769_, 3);
lean_dec(v_unused_4793_);
v_unused_4794_ = lean_ctor_get(v_l_4769_, 0);
lean_dec(v_unused_4794_);
v___x_4779_ = v_l_4769_;
v_isShared_4780_ = v_isSharedCheck_4791_;
goto v_resetjp_4778_;
}
else
{
lean_inc(v_v_4777_);
lean_inc(v_k_4776_);
lean_dec(v_l_4769_);
v___x_4779_ = lean_box(0);
v_isShared_4780_ = v_isSharedCheck_4791_;
goto v_resetjp_4778_;
}
v_resetjp_4778_:
{
lean_object* v___x_4781_; lean_object* v___x_4783_; 
v___x_4781_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4770_, 2);
if (v_isShared_4780_ == 0)
{
lean_ctor_set(v___x_4779_, 4, v_r_4770_);
lean_ctor_set(v___x_4779_, 3, v_r_4770_);
lean_ctor_set(v___x_4779_, 2, v_v_4537_);
lean_ctor_set(v___x_4779_, 1, v_k_4536_);
lean_ctor_set(v___x_4779_, 0, v___x_4685_);
v___x_4783_ = v___x_4779_;
goto v_reusejp_4782_;
}
else
{
lean_object* v_reuseFailAlloc_4790_; 
v_reuseFailAlloc_4790_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4790_, 0, v___x_4685_);
lean_ctor_set(v_reuseFailAlloc_4790_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4790_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4790_, 3, v_r_4770_);
lean_ctor_set(v_reuseFailAlloc_4790_, 4, v_r_4770_);
v___x_4783_ = v_reuseFailAlloc_4790_;
goto v_reusejp_4782_;
}
v_reusejp_4782_:
{
lean_object* v___x_4785_; 
lean_inc(v_r_4770_);
if (v_isShared_4775_ == 0)
{
lean_ctor_set(v___x_4774_, 3, v_r_4770_);
lean_ctor_set(v___x_4774_, 0, v___x_4685_);
v___x_4785_ = v___x_4774_;
goto v_reusejp_4784_;
}
else
{
lean_object* v_reuseFailAlloc_4789_; 
v_reuseFailAlloc_4789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4789_, 0, v___x_4685_);
lean_ctor_set(v_reuseFailAlloc_4789_, 1, v_k_4771_);
lean_ctor_set(v_reuseFailAlloc_4789_, 2, v_v_4772_);
lean_ctor_set(v_reuseFailAlloc_4789_, 3, v_r_4770_);
lean_ctor_set(v_reuseFailAlloc_4789_, 4, v_r_4770_);
v___x_4785_ = v_reuseFailAlloc_4789_;
goto v_reusejp_4784_;
}
v_reusejp_4784_:
{
lean_object* v___x_4787_; 
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v___x_4785_);
lean_ctor_set(v___x_4541_, 3, v___x_4783_);
lean_ctor_set(v___x_4541_, 2, v_v_4777_);
lean_ctor_set(v___x_4541_, 1, v_k_4776_);
lean_ctor_set(v___x_4541_, 0, v___x_4781_);
v___x_4787_ = v___x_4541_;
goto v_reusejp_4786_;
}
else
{
lean_object* v_reuseFailAlloc_4788_; 
v_reuseFailAlloc_4788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4788_, 0, v___x_4781_);
lean_ctor_set(v_reuseFailAlloc_4788_, 1, v_k_4776_);
lean_ctor_set(v_reuseFailAlloc_4788_, 2, v_v_4777_);
lean_ctor_set(v_reuseFailAlloc_4788_, 3, v___x_4783_);
lean_ctor_set(v_reuseFailAlloc_4788_, 4, v___x_4785_);
v___x_4787_ = v_reuseFailAlloc_4788_;
goto v_reusejp_4786_;
}
v_reusejp_4786_:
{
return v___x_4787_;
}
}
}
}
}
}
else
{
lean_object* v_r_4798_; 
v_r_4798_ = lean_ctor_get(v_impl_4684_, 4);
lean_inc(v_r_4798_);
if (!lean_is_scalar(v_r_4798_))
{
lean_object* v_k_4799_; lean_object* v_v_4800_; lean_object* v___x_4802_; uint8_t v_isShared_4803_; uint8_t v_isSharedCheck_4811_; 
v_k_4799_ = lean_ctor_get(v_impl_4684_, 1);
v_v_4800_ = lean_ctor_get(v_impl_4684_, 2);
v_isSharedCheck_4811_ = !lean_is_exclusive(v_impl_4684_);
if (v_isSharedCheck_4811_ == 0)
{
lean_object* v_unused_4812_; lean_object* v_unused_4813_; lean_object* v_unused_4814_; 
v_unused_4812_ = lean_ctor_get(v_impl_4684_, 4);
lean_dec(v_unused_4812_);
v_unused_4813_ = lean_ctor_get(v_impl_4684_, 3);
lean_dec(v_unused_4813_);
v_unused_4814_ = lean_ctor_get(v_impl_4684_, 0);
lean_dec(v_unused_4814_);
v___x_4802_ = v_impl_4684_;
v_isShared_4803_ = v_isSharedCheck_4811_;
goto v_resetjp_4801_;
}
else
{
lean_inc(v_v_4800_);
lean_inc(v_k_4799_);
lean_dec(v_impl_4684_);
v___x_4802_ = lean_box(0);
v_isShared_4803_ = v_isSharedCheck_4811_;
goto v_resetjp_4801_;
}
v_resetjp_4801_:
{
lean_object* v___x_4804_; lean_object* v___x_4806_; 
v___x_4804_ = lean_unsigned_to_nat(3u);
if (v_isShared_4803_ == 0)
{
lean_ctor_set(v___x_4802_, 4, v_l_4769_);
lean_ctor_set(v___x_4802_, 2, v_v_4537_);
lean_ctor_set(v___x_4802_, 1, v_k_4536_);
lean_ctor_set(v___x_4802_, 0, v___x_4685_);
v___x_4806_ = v___x_4802_;
goto v_reusejp_4805_;
}
else
{
lean_object* v_reuseFailAlloc_4810_; 
v_reuseFailAlloc_4810_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4810_, 0, v___x_4685_);
lean_ctor_set(v_reuseFailAlloc_4810_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4810_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4810_, 3, v_l_4769_);
lean_ctor_set(v_reuseFailAlloc_4810_, 4, v_l_4769_);
v___x_4806_ = v_reuseFailAlloc_4810_;
goto v_reusejp_4805_;
}
v_reusejp_4805_:
{
lean_object* v___x_4808_; 
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v_r_4798_);
lean_ctor_set(v___x_4541_, 3, v___x_4806_);
lean_ctor_set(v___x_4541_, 2, v_v_4800_);
lean_ctor_set(v___x_4541_, 1, v_k_4799_);
lean_ctor_set(v___x_4541_, 0, v___x_4804_);
v___x_4808_ = v___x_4541_;
goto v_reusejp_4807_;
}
else
{
lean_object* v_reuseFailAlloc_4809_; 
v_reuseFailAlloc_4809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4809_, 0, v___x_4804_);
lean_ctor_set(v_reuseFailAlloc_4809_, 1, v_k_4799_);
lean_ctor_set(v_reuseFailAlloc_4809_, 2, v_v_4800_);
lean_ctor_set(v_reuseFailAlloc_4809_, 3, v___x_4806_);
lean_ctor_set(v_reuseFailAlloc_4809_, 4, v_r_4798_);
v___x_4808_ = v_reuseFailAlloc_4809_;
goto v_reusejp_4807_;
}
v_reusejp_4807_:
{
return v___x_4808_;
}
}
}
}
else
{
lean_object* v___x_4815_; lean_object* v___x_4817_; 
v___x_4815_ = lean_unsigned_to_nat(2u);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v_impl_4684_);
lean_ctor_set(v___x_4541_, 3, v_r_4798_);
lean_ctor_set(v___x_4541_, 0, v___x_4815_);
v___x_4817_ = v___x_4541_;
goto v_reusejp_4816_;
}
else
{
lean_object* v_reuseFailAlloc_4818_; 
v_reuseFailAlloc_4818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4818_, 0, v___x_4815_);
lean_ctor_set(v_reuseFailAlloc_4818_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4818_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4818_, 3, v_r_4798_);
lean_ctor_set(v_reuseFailAlloc_4818_, 4, v_impl_4684_);
v___x_4817_ = v_reuseFailAlloc_4818_;
goto v_reusejp_4816_;
}
v_reusejp_4816_:
{
return v___x_4817_;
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
lean_object* v___x_4820_; lean_object* v___x_4821_; 
v___x_4820_ = lean_unsigned_to_nat(1u);
v___x_4821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4821_, 0, v___x_4820_);
lean_ctor_set(v___x_4821_, 1, v_k_4532_);
lean_ctor_set(v___x_4821_, 2, v_v_4533_);
lean_ctor_set(v___x_4821_, 3, v_t_4534_);
lean_ctor_set(v___x_4821_, 4, v_t_4534_);
return v___x_4821_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(lean_object* v_t_4822_, lean_object* v_k_4823_){
_start:
{
if (!lean_is_scalar(v_t_4822_))
{
lean_object* v_k_4824_; lean_object* v_v_4825_; lean_object* v_l_4826_; lean_object* v_r_4827_; uint8_t v___x_4828_; 
v_k_4824_ = lean_ctor_get(v_t_4822_, 1);
v_v_4825_ = lean_ctor_get(v_t_4822_, 2);
v_l_4826_ = lean_ctor_get(v_t_4822_, 3);
v_r_4827_ = lean_ctor_get(v_t_4822_, 4);
v___x_4828_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4823_, v_k_4824_);
switch(v___x_4828_)
{
case 0:
{
v_t_4822_ = v_l_4826_;
goto _start;
}
case 1:
{
lean_object* v___x_4830_; 
lean_inc(v_v_4825_);
v___x_4830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4830_, 0, v_v_4825_);
return v___x_4830_;
}
case 2:
{
v_t_4822_ = v_r_4827_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4832_; 
v___x_4832_ = lean_box(0);
return v___x_4832_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg___boxed(lean_object* v_t_4833_, lean_object* v_k_4834_){
_start:
{
lean_object* v_res_4835_; 
v_res_4835_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_t_4833_, v_k_4834_);
lean_dec(v_k_4834_);
lean_dec(v_t_4833_);
return v_res_4835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_insert___redArg(lean_object* v_map_4836_, lean_object* v_k_4837_, lean_object* v_v_4838_){
_start:
{
lean_object* v___x_4839_; 
v___x_4839_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_4836_, v_k_4837_);
if (!lean_is_scalar(v___x_4839_))
{
lean_object* v_val_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; 
v_val_4843_ = lean_ctor_get(v___x_4839_, 0);
lean_inc(v_val_4843_);
lean_dec_ref_known(v___x_4839_, 1);
v___x_4844_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4844_, 0, v_v_4838_);
lean_ctor_set(v___x_4844_, 1, v_val_4843_);
v___x_4845_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4837_, v___x_4844_, v_map_4836_);
return v___x_4845_;
}
else
{
lean_object* v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; 
v___x_4840_ = lean_box(0);
v___x_4841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4841_, 0, v_v_4838_);
lean_ctor_set(v___x_4841_, 1, v___x_4840_);
v___x_4842_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4837_, v___x_4841_, v_map_4836_);
return v___x_4842_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_insert(lean_object* v_00_u03b1_4846_, lean_object* v_map_4847_, lean_object* v_k_4848_, lean_object* v_v_4849_){
_start:
{
lean_object* v___x_4850_; 
v___x_4850_ = l_Lean_Parser_TokenMap_insert___redArg(v_map_4847_, v_k_4848_, v_v_4849_);
return v___x_4850_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0(lean_object* v_00_u03b4_4851_, lean_object* v_t_4852_, lean_object* v_k_4853_){
_start:
{
lean_object* v___x_4854_; 
v___x_4854_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_t_4852_, v_k_4853_);
return v___x_4854_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___boxed(lean_object* v_00_u03b4_4855_, lean_object* v_t_4856_, lean_object* v_k_4857_){
_start:
{
lean_object* v_res_4858_; 
v_res_4858_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0(v_00_u03b4_4855_, v_t_4856_, v_k_4857_);
lean_dec(v_k_4857_);
lean_dec(v_t_4856_);
return v_res_4858_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1(lean_object* v_00_u03b2_4859_, lean_object* v_k_4860_, lean_object* v_v_4861_, lean_object* v_t_4862_, lean_object* v_hl_4863_){
_start:
{
lean_object* v___x_4864_; 
v___x_4864_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4860_, v_v_4861_, v_t_4862_);
return v___x_4864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited___redArg(){
_start:
{
lean_object* v___x_4866_; 
v___x_4866_ = lean_box(1);
return v___x_4866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited___redArg___boxed(lean_object* v___dummy_4867_){
_start:
{
lean_object* v_res_4868_; 
v_res_4868_ = l_Lean_Parser_TokenMap_instInhabited___redArg();
return v_res_4868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited(lean_object* v_00_u03b1_4869_){
_start:
{
lean_object* v___x_4870_; 
v___x_4870_ = lean_box(1);
return v___x_4870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_4872_; 
v___x_4872_ = lean_box(1);
return v___x_4872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection___redArg___boxed(lean_object* v___dummy_4873_){
_start:
{
lean_object* v_res_4874_; 
v_res_4874_ = l_Lean_Parser_TokenMap_instEmptyCollection___redArg();
return v_res_4874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection(lean_object* v_00_u03b1_4875_){
_start:
{
lean_object* v___x_4876_; 
v___x_4876_ = lean_box(1);
return v___x_4876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0(lean_object* v_f_4877_, lean_object* v_a_4878_, lean_object* v_b_4879_, lean_object* v_c_4880_){
_start:
{
lean_object* v___x_4881_; lean_object* v___x_4882_; 
v___x_4881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4881_, 0, v_a_4878_);
lean_ctor_set(v___x_4881_, 1, v_b_4879_);
v___x_4882_ = lean_apply_2(v_f_4877_, v___x_4881_, v_c_4880_);
return v___x_4882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_4883_, lean_object* v_____do__lift_4884_){
_start:
{
lean_object* v_a_4885_; lean_object* v___x_4886_; 
v_a_4885_ = lean_ctor_get(v_____do__lift_4884_, 0);
lean_inc(v_a_4885_);
lean_dec_ref(v_____do__lift_4884_);
v___x_4886_ = lean_apply_2(v_toPure_4883_, lean_box(0), v_a_4885_);
return v___x_4886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg(lean_object* v_inst_4887_, lean_object* v_m_4888_, lean_object* v_init_4889_, lean_object* v_f_4890_){
_start:
{
lean_object* v_toApplicative_4891_; lean_object* v_toBind_4892_; lean_object* v_toPure_4893_; lean_object* v___f_4894_; lean_object* v___x_4895_; lean_object* v___f_4896_; lean_object* v___x_4897_; 
v_toApplicative_4891_ = lean_ctor_get(v_inst_4887_, 0);
v_toBind_4892_ = lean_ctor_get(v_inst_4887_, 1);
lean_inc(v_toBind_4892_);
v_toPure_4893_ = lean_ctor_get(v_toApplicative_4891_, 1);
lean_inc(v_toPure_4893_);
v___f_4894_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4894_, 0, v_f_4890_);
v___x_4895_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_4887_, v___f_4894_, v_init_4889_, v_m_4888_);
v___f_4896_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4896_, 0, v_toPure_4893_);
v___x_4897_ = lean_apply_4(v_toBind_4892_, lean_box(0), lean_box(0), v___x_4895_, v___f_4896_);
return v___x_4897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1(lean_object* v_m_4898_, lean_object* v_00_u03b1_4899_, lean_object* v_inst_4900_, lean_object* v_00_u03b2_4901_, lean_object* v_m_4902_, lean_object* v_init_4903_, lean_object* v_f_4904_){
_start:
{
lean_object* v_toApplicative_4905_; lean_object* v_toBind_4906_; lean_object* v_toPure_4907_; lean_object* v___f_4908_; lean_object* v___x_4909_; lean_object* v___f_4910_; lean_object* v___x_4911_; 
v_toApplicative_4905_ = lean_ctor_get(v_inst_4900_, 0);
v_toBind_4906_ = lean_ctor_get(v_inst_4900_, 1);
lean_inc(v_toBind_4906_);
v_toPure_4907_ = lean_ctor_get(v_toApplicative_4905_, 1);
lean_inc(v_toPure_4907_);
v___f_4908_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4908_, 0, v_f_4904_);
v___x_4909_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_4900_, v___f_4908_, v_init_4903_, v_m_4902_);
v___f_4910_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4910_, 0, v_toPure_4907_);
v___x_4911_ = lean_apply_4(v_toBind_4906_, lean_box(0), lean_box(0), v___x_4909_, v___f_4910_);
return v___x_4911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___redArg(lean_object* v_inst_4912_){
_start:
{
lean_object* v___x_4913_; 
v___x_4913_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_4913_, 0, lean_box(0));
lean_closure_set(v___x_4913_, 1, lean_box(0));
lean_closure_set(v___x_4913_, 2, v_inst_4912_);
return v___x_4913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad(lean_object* v_m_4914_, lean_object* v_00_u03b1_4915_, lean_object* v_inst_4916_){
_start:
{
lean_object* v___x_4917_; 
v___x_4917_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_4917_, 0, lean_box(0));
lean_closure_set(v___x_4917_, 1, lean_box(0));
lean_closure_set(v___x_4917_, 2, v_inst_4916_);
return v___x_4917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl(uint8_t v_x_4922_){
_start:
{
lean_object* v___x_4923_; lean_object* v___x_4924_; 
v___x_4923_ = lean_box(v_x_4922_);
v___x_4924_ = lean_obj_tag_nat(v___x_4923_);
lean_dec(v___x_4923_);
return v___x_4924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl___boxed(lean_object* v_x_4925_){
_start:
{
uint8_t v_x_4__boxed_4926_; lean_object* v_res_4927_; 
v_x_4__boxed_4926_ = lean_unbox(v_x_4925_);
v_res_4927_ = l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl(v_x_4__boxed_4926_);
return v_res_4927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg(lean_object* v_k_4928_){
_start:
{
lean_inc(v_k_4928_);
return v_k_4928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg___boxed(lean_object* v_k_4929_){
_start:
{
lean_object* v_res_4930_; 
v_res_4930_ = l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg(v_k_4929_);
lean_dec(v_k_4929_);
return v_res_4930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim(lean_object* v_motive_4931_, lean_object* v_ctorIdx_4932_, uint8_t v_t_4933_, lean_object* v_h_4934_, lean_object* v_k_4935_){
_start:
{
lean_inc(v_k_4935_);
return v_k_4935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___boxed(lean_object* v_motive_4936_, lean_object* v_ctorIdx_4937_, lean_object* v_t_4938_, lean_object* v_h_4939_, lean_object* v_k_4940_){
_start:
{
uint8_t v_t_boxed_4941_; lean_object* v_res_4942_; 
v_t_boxed_4941_ = lean_unbox(v_t_4938_);
v_res_4942_ = l_Lean_Parser_LeadingIdentBehavior_ctorElim(v_motive_4936_, v_ctorIdx_4937_, v_t_boxed_4941_, v_h_4939_, v_k_4940_);
lean_dec(v_k_4940_);
lean_dec(v_ctorIdx_4937_);
return v_res_4942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg(lean_object* v_default_4943_){
_start:
{
lean_inc(v_default_4943_);
return v_default_4943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg___boxed(lean_object* v_default_4944_){
_start:
{
lean_object* v_res_4945_; 
v_res_4945_ = l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg(v_default_4944_);
lean_dec(v_default_4944_);
return v_res_4945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim(lean_object* v_motive_4946_, uint8_t v_t_4947_, lean_object* v_h_4948_, lean_object* v_default_4949_){
_start:
{
lean_inc(v_default_4949_);
return v_default_4949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___boxed(lean_object* v_motive_4950_, lean_object* v_t_4951_, lean_object* v_h_4952_, lean_object* v_default_4953_){
_start:
{
uint8_t v_t_boxed_4954_; lean_object* v_res_4955_; 
v_t_boxed_4954_ = lean_unbox(v_t_4951_);
v_res_4955_ = l_Lean_Parser_LeadingIdentBehavior_default_elim(v_motive_4950_, v_t_boxed_4954_, v_h_4952_, v_default_4953_);
lean_dec(v_default_4953_);
return v_res_4955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg(lean_object* v_symbol_4956_){
_start:
{
lean_inc(v_symbol_4956_);
return v_symbol_4956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg___boxed(lean_object* v_symbol_4957_){
_start:
{
lean_object* v_res_4958_; 
v_res_4958_ = l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg(v_symbol_4957_);
lean_dec(v_symbol_4957_);
return v_res_4958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim(lean_object* v_motive_4959_, uint8_t v_t_4960_, lean_object* v_h_4961_, lean_object* v_symbol_4962_){
_start:
{
lean_inc(v_symbol_4962_);
return v_symbol_4962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___boxed(lean_object* v_motive_4963_, lean_object* v_t_4964_, lean_object* v_h_4965_, lean_object* v_symbol_4966_){
_start:
{
uint8_t v_t_boxed_4967_; lean_object* v_res_4968_; 
v_t_boxed_4967_ = lean_unbox(v_t_4964_);
v_res_4968_ = l_Lean_Parser_LeadingIdentBehavior_symbol_elim(v_motive_4963_, v_t_boxed_4967_, v_h_4965_, v_symbol_4966_);
lean_dec(v_symbol_4966_);
return v_res_4968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg(lean_object* v_both_4969_){
_start:
{
lean_inc(v_both_4969_);
return v_both_4969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg___boxed(lean_object* v_both_4970_){
_start:
{
lean_object* v_res_4971_; 
v_res_4971_ = l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg(v_both_4970_);
lean_dec(v_both_4970_);
return v_res_4971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim(lean_object* v_motive_4972_, uint8_t v_t_4973_, lean_object* v_h_4974_, lean_object* v_both_4975_){
_start:
{
lean_inc(v_both_4975_);
return v_both_4975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___boxed(lean_object* v_motive_4976_, lean_object* v_t_4977_, lean_object* v_h_4978_, lean_object* v_both_4979_){
_start:
{
uint8_t v_t_boxed_4980_; lean_object* v_res_4981_; 
v_t_boxed_4980_ = lean_unbox(v_t_4977_);
v_res_4981_ = l_Lean_Parser_LeadingIdentBehavior_both_elim(v_motive_4976_, v_t_boxed_4980_, v_h_4978_, v_both_4979_);
lean_dec(v_both_4979_);
return v_res_4981_;
}
}
static uint8_t _init_l_Lean_Parser_instInhabitedLeadingIdentBehavior_default(void){
_start:
{
uint8_t v___x_4982_; 
v___x_4982_ = 0;
return v___x_4982_;
}
}
static uint8_t _init_l_Lean_Parser_instInhabitedLeadingIdentBehavior(void){
_start:
{
uint8_t v___x_4983_; 
v___x_4983_ = 0;
return v___x_4983_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqLeadingIdentBehavior_beq(uint8_t v_x_4984_, uint8_t v_y_4985_){
_start:
{
lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; uint8_t v___x_4990_; 
v___x_4986_ = lean_box(v_x_4984_);
v___x_4987_ = lean_obj_tag_nat(v___x_4986_);
lean_dec(v___x_4986_);
v___x_4988_ = lean_box(v_y_4985_);
v___x_4989_ = lean_obj_tag_nat(v___x_4988_);
lean_dec(v___x_4988_);
v___x_4990_ = lean_nat_dec_eq(v___x_4987_, v___x_4989_);
return v___x_4990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqLeadingIdentBehavior_beq___boxed(lean_object* v_x_4991_, lean_object* v_y_4992_){
_start:
{
uint8_t v_x_24__boxed_4993_; uint8_t v_y_25__boxed_4994_; uint8_t v_res_4995_; lean_object* v_r_4996_; 
v_x_24__boxed_4993_ = lean_unbox(v_x_4991_);
v_y_25__boxed_4994_ = lean_unbox(v_y_4992_);
v_res_4995_ = l_Lean_Parser_instBEqLeadingIdentBehavior_beq(v_x_24__boxed_4993_, v_y_25__boxed_4994_);
v_r_4996_ = lean_box(v_res_4995_);
return v_r_4996_;
}
}
static lean_object* _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6(void){
_start:
{
lean_object* v___x_5008_; lean_object* v___x_5009_; 
v___x_5008_ = lean_unsigned_to_nat(2u);
v___x_5009_ = lean_nat_to_int(v___x_5008_);
return v___x_5009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr(uint8_t v_x_5010_, lean_object* v_prec_5011_){
_start:
{
lean_object* v___y_5013_; lean_object* v___y_5020_; lean_object* v___y_5027_; 
switch(v_x_5010_)
{
case 0:
{
lean_object* v___x_5033_; uint8_t v___x_5034_; 
v___x_5033_ = lean_unsigned_to_nat(1024u);
v___x_5034_ = lean_nat_dec_le(v___x_5033_, v_prec_5011_);
if (v___x_5034_ == 0)
{
lean_object* v___x_5035_; 
v___x_5035_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5013_ = v___x_5035_;
goto v___jp_5012_;
}
else
{
lean_object* v___x_5036_; 
v___x_5036_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5013_ = v___x_5036_;
goto v___jp_5012_;
}
}
case 1:
{
lean_object* v___x_5037_; uint8_t v___x_5038_; 
v___x_5037_ = lean_unsigned_to_nat(1024u);
v___x_5038_ = lean_nat_dec_le(v___x_5037_, v_prec_5011_);
if (v___x_5038_ == 0)
{
lean_object* v___x_5039_; 
v___x_5039_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5020_ = v___x_5039_;
goto v___jp_5019_;
}
else
{
lean_object* v___x_5040_; 
v___x_5040_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5020_ = v___x_5040_;
goto v___jp_5019_;
}
}
case 2:
{
lean_object* v___x_5041_; uint8_t v___x_5042_; 
v___x_5041_ = lean_unsigned_to_nat(1024u);
v___x_5042_ = lean_nat_dec_le(v___x_5041_, v_prec_5011_);
if (v___x_5042_ == 0)
{
lean_object* v___x_5043_; 
v___x_5043_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5027_ = v___x_5043_;
goto v___jp_5026_;
}
else
{
lean_object* v___x_5044_; 
v___x_5044_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5027_ = v___x_5044_;
goto v___jp_5026_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_5012_:
{
lean_object* v___x_5014_; lean_object* v___x_5015_; uint8_t v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; 
v___x_5014_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__1));
lean_inc(v___y_5013_);
v___x_5015_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5015_, 0, v___y_5013_);
lean_ctor_set(v___x_5015_, 1, v___x_5014_);
v___x_5016_ = 0;
v___x_5017_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5017_, 0, v___x_5015_);
lean_ctor_set_uint8(v___x_5017_, sizeof(void*)*1, v___x_5016_);
v___x_5018_ = l_Repr_addAppParen(v___x_5017_, v_prec_5011_);
return v___x_5018_;
}
v___jp_5019_:
{
lean_object* v___x_5021_; lean_object* v___x_5022_; uint8_t v___x_5023_; lean_object* v___x_5024_; lean_object* v___x_5025_; 
v___x_5021_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__3));
lean_inc(v___y_5020_);
v___x_5022_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5022_, 0, v___y_5020_);
lean_ctor_set(v___x_5022_, 1, v___x_5021_);
v___x_5023_ = 0;
v___x_5024_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5024_, 0, v___x_5022_);
lean_ctor_set_uint8(v___x_5024_, sizeof(void*)*1, v___x_5023_);
v___x_5025_ = l_Repr_addAppParen(v___x_5024_, v_prec_5011_);
return v___x_5025_;
}
v___jp_5026_:
{
lean_object* v___x_5028_; lean_object* v___x_5029_; uint8_t v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5032_; 
v___x_5028_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__5));
lean_inc(v___y_5027_);
v___x_5029_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5029_, 0, v___y_5027_);
lean_ctor_set(v___x_5029_, 1, v___x_5028_);
v___x_5030_ = 0;
v___x_5031_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5031_, 0, v___x_5029_);
lean_ctor_set_uint8(v___x_5031_, sizeof(void*)*1, v___x_5030_);
v___x_5032_ = l_Repr_addAppParen(v___x_5031_, v_prec_5011_);
return v___x_5032_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___boxed(lean_object* v_x_5045_, lean_object* v_prec_5046_){
_start:
{
uint8_t v_x_169__boxed_5047_; lean_object* v_res_5048_; 
v_x_169__boxed_5047_ = lean_unbox(v_x_5045_);
v_res_5048_ = l_Lean_Parser_instReprLeadingIdentBehavior_repr(v_x_169__boxed_5047_, v_prec_5046_);
lean_dec(v_prec_5046_);
return v_res_5048_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__0(void){
_start:
{
lean_object* v___x_5051_; 
v___x_5051_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_5051_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__1(void){
_start:
{
lean_object* v___x_5052_; lean_object* v___x_5053_; 
v___x_5052_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__0, &l_Lean_Parser_instInhabitedParserCategory_default___closed__0_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__0);
v___x_5053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5053_, 0, v___x_5052_);
return v___x_5053_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__2(void){
_start:
{
uint8_t v___x_5054_; lean_object* v___x_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; 
v___x_5054_ = 0;
v___x_5055_ = ((lean_object*)(l_Lean_Parser_instInhabitedPrattParsingTables___closed__0));
v___x_5056_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__1, &l_Lean_Parser_instInhabitedParserCategory_default___closed__1_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__1);
v___x_5057_ = lean_box(0);
v___x_5058_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5058_, 0, v___x_5057_);
lean_ctor_set(v___x_5058_, 1, v___x_5056_);
lean_ctor_set(v___x_5058_, 2, v___x_5055_);
lean_ctor_set_uint8(v___x_5058_, sizeof(void*)*3, v___x_5054_);
return v___x_5058_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default(void){
_start:
{
lean_object* v___x_5059_; 
v___x_5059_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__2, &l_Lean_Parser_instInhabitedParserCategory_default___closed__2_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__2);
return v___x_5059_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory(void){
_start:
{
lean_object* v___x_5060_; 
v___x_5060_ = l_Lean_Parser_instInhabitedParserCategory_default;
return v___x_5060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___redArg(lean_object* v_map_5061_, lean_object* v_c_5062_, lean_object* v_s_5063_, uint8_t v_behavior_5064_){
_start:
{
lean_object* v___x_5065_; lean_object* v_fst_5066_; lean_object* v_snd_5067_; lean_object* v___x_5069_; uint8_t v_isShared_5070_; uint8_t v_isSharedCheck_5109_; 
v___x_5065_ = l_Lean_Parser_peekToken(v_c_5062_, v_s_5063_);
v_fst_5066_ = lean_ctor_get(v___x_5065_, 0);
v_snd_5067_ = lean_ctor_get(v___x_5065_, 1);
v_isSharedCheck_5109_ = !lean_is_exclusive(v___x_5065_);
if (v_isSharedCheck_5109_ == 0)
{
v___x_5069_ = v___x_5065_;
v_isShared_5070_ = v_isSharedCheck_5109_;
goto v_resetjp_5068_;
}
else
{
lean_inc(v_snd_5067_);
lean_inc(v_fst_5066_);
lean_dec(v___x_5065_);
v___x_5069_ = lean_box(0);
v_isShared_5070_ = v_isSharedCheck_5109_;
goto v_resetjp_5068_;
}
v_resetjp_5068_:
{
lean_object* v_n_5072_; 
if (lean_obj_tag(v_snd_5067_) == 0)
{
lean_object* v_a_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; 
lean_del_object(v___x_5069_);
lean_dec(v_fst_5066_);
v_a_5084_ = lean_ctor_get(v_snd_5067_, 0);
lean_inc(v_a_5084_);
lean_dec_ref_known(v_snd_5067_, 1);
v___x_5085_ = lean_box(0);
v___x_5086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5086_, 0, v_a_5084_);
lean_ctor_set(v___x_5086_, 1, v___x_5085_);
return v___x_5086_;
}
else
{
lean_object* v_a_5087_; 
v_a_5087_ = lean_ctor_get(v_snd_5067_, 0);
lean_inc(v_a_5087_);
lean_dec_ref_known(v_snd_5067_, 1);
switch(lean_obj_tag(v_a_5087_))
{
case 2:
{
lean_object* v_val_5088_; lean_object* v___x_5089_; lean_object* v___x_5090_; 
v_val_5088_ = lean_ctor_get(v_a_5087_, 1);
lean_inc_ref(v_val_5088_);
lean_dec_ref_known(v_a_5087_, 2);
v___x_5089_ = lean_box(0);
v___x_5090_ = l_Lean_Name_str___override(v___x_5089_, v_val_5088_);
v_n_5072_ = v___x_5090_;
goto v___jp_5071_;
}
case 3:
{
switch(v_behavior_5064_)
{
case 0:
{
lean_dec_ref_known(v_a_5087_, 4);
goto v___jp_5082_;
}
case 1:
{
lean_object* v_val_5091_; lean_object* v___x_5092_; 
v_val_5091_ = lean_ctor_get(v_a_5087_, 2);
lean_inc(v_val_5091_);
lean_dec_ref_known(v_a_5087_, 4);
v___x_5092_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5061_, v_val_5091_);
lean_dec(v_val_5091_);
if (!lean_is_scalar(v___x_5092_))
{
lean_object* v_val_5093_; lean_object* v___x_5094_; 
lean_del_object(v___x_5069_);
v_val_5093_ = lean_ctor_get(v___x_5092_, 0);
lean_inc(v_val_5093_);
lean_dec_ref_known(v___x_5092_, 1);
v___x_5094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5094_, 0, v_fst_5066_);
lean_ctor_set(v___x_5094_, 1, v_val_5093_);
return v___x_5094_;
}
else
{
goto v___jp_5082_;
}
}
case 2:
{
lean_object* v_val_5095_; lean_object* v___x_5096_; 
v_val_5095_ = lean_ctor_get(v_a_5087_, 2);
lean_inc(v_val_5095_);
lean_dec_ref_known(v_a_5087_, 4);
v___x_5096_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5061_, v_val_5095_);
if (!lean_is_scalar(v___x_5096_))
{
lean_object* v_val_5097_; lean_object* v___x_5098_; uint8_t v___x_5099_; 
lean_del_object(v___x_5069_);
v_val_5097_ = lean_ctor_get(v___x_5096_, 0);
lean_inc(v_val_5097_);
lean_dec_ref_known(v___x_5096_, 1);
v___x_5098_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_5099_ = lean_name_eq(v_val_5095_, v___x_5098_);
lean_dec(v_val_5095_);
if (v___x_5099_ == 0)
{
lean_object* v___x_5100_; 
v___x_5100_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5061_, v___x_5098_);
if (lean_obj_tag(v___x_5100_) == 1)
{
lean_object* v_val_5101_; lean_object* v___x_5102_; lean_object* v___x_5103_; 
v_val_5101_ = lean_ctor_get(v___x_5100_, 0);
lean_inc(v_val_5101_);
lean_dec_ref_known(v___x_5100_, 1);
v___x_5102_ = l_List_appendTR___redArg(v_val_5097_, v_val_5101_);
v___x_5103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5103_, 0, v_fst_5066_);
lean_ctor_set(v___x_5103_, 1, v___x_5102_);
return v___x_5103_;
}
else
{
lean_object* v___x_5104_; 
lean_dec(v___x_5100_);
v___x_5104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5104_, 0, v_fst_5066_);
lean_ctor_set(v___x_5104_, 1, v_val_5097_);
return v___x_5104_;
}
}
else
{
lean_object* v___x_5105_; 
v___x_5105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5105_, 0, v_fst_5066_);
lean_ctor_set(v___x_5105_, 1, v_val_5097_);
return v___x_5105_;
}
}
else
{
lean_dec(v_val_5095_);
goto v___jp_5082_;
}
}
default: LEAN_UNREACHABLE();
}
}
case 1:
{
lean_object* v_kind_5106_; 
v_kind_5106_ = lean_ctor_get(v_a_5087_, 1);
lean_inc(v_kind_5106_);
lean_dec_ref_known(v_a_5087_, 3);
v_n_5072_ = v_kind_5106_;
goto v___jp_5071_;
}
default: 
{
lean_object* v___x_5107_; lean_object* v___x_5108_; 
lean_dec(v_a_5087_);
lean_del_object(v___x_5069_);
v___x_5107_ = lean_box(0);
v___x_5108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5108_, 0, v_fst_5066_);
lean_ctor_set(v___x_5108_, 1, v___x_5107_);
return v___x_5108_;
}
}
}
v___jp_5071_:
{
lean_object* v___x_5073_; 
v___x_5073_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5061_, v_n_5072_);
lean_dec(v_n_5072_);
if (lean_obj_tag(v___x_5073_) == 1)
{
lean_object* v_val_5074_; lean_object* v___x_5076_; 
v_val_5074_ = lean_ctor_get(v___x_5073_, 0);
lean_inc(v_val_5074_);
lean_dec_ref_known(v___x_5073_, 1);
if (v_isShared_5070_ == 0)
{
lean_ctor_set(v___x_5069_, 1, v_val_5074_);
v___x_5076_ = v___x_5069_;
goto v_reusejp_5075_;
}
else
{
lean_object* v_reuseFailAlloc_5077_; 
v_reuseFailAlloc_5077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5077_, 0, v_fst_5066_);
lean_ctor_set(v_reuseFailAlloc_5077_, 1, v_val_5074_);
v___x_5076_ = v_reuseFailAlloc_5077_;
goto v_reusejp_5075_;
}
v_reusejp_5075_:
{
return v___x_5076_;
}
}
else
{
lean_object* v___x_5078_; lean_object* v___x_5080_; 
lean_dec(v___x_5073_);
v___x_5078_ = lean_box(0);
if (v_isShared_5070_ == 0)
{
lean_ctor_set(v___x_5069_, 1, v___x_5078_);
v___x_5080_ = v___x_5069_;
goto v_reusejp_5079_;
}
else
{
lean_object* v_reuseFailAlloc_5081_; 
v_reuseFailAlloc_5081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5081_, 0, v_fst_5066_);
lean_ctor_set(v_reuseFailAlloc_5081_, 1, v___x_5078_);
v___x_5080_ = v_reuseFailAlloc_5081_;
goto v_reusejp_5079_;
}
v_reusejp_5079_:
{
return v___x_5080_;
}
}
}
v___jp_5082_:
{
lean_object* v___x_5083_; 
v___x_5083_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v_n_5072_ = v___x_5083_;
goto v___jp_5071_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___redArg___boxed(lean_object* v_map_5110_, lean_object* v_c_5111_, lean_object* v_s_5112_, lean_object* v_behavior_5113_){
_start:
{
uint8_t v_behavior_boxed_5114_; lean_object* v_res_5115_; 
v_behavior_boxed_5114_ = lean_unbox(v_behavior_5113_);
v_res_5115_ = l_Lean_Parser_indexed___redArg(v_map_5110_, v_c_5111_, v_s_5112_, v_behavior_boxed_5114_);
lean_dec(v_map_5110_);
return v_res_5115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed(lean_object* v_00_u03b1_5116_, lean_object* v_map_5117_, lean_object* v_c_5118_, lean_object* v_s_5119_, uint8_t v_behavior_5120_){
_start:
{
lean_object* v___x_5121_; 
v___x_5121_ = l_Lean_Parser_indexed___redArg(v_map_5117_, v_c_5118_, v_s_5119_, v_behavior_5120_);
return v___x_5121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___boxed(lean_object* v_00_u03b1_5122_, lean_object* v_map_5123_, lean_object* v_c_5124_, lean_object* v_s_5125_, lean_object* v_behavior_5126_){
_start:
{
uint8_t v_behavior_boxed_5127_; lean_object* v_res_5128_; 
v_behavior_boxed_5127_ = lean_unbox(v_behavior_5126_);
v_res_5128_ = l_Lean_Parser_indexed(v_00_u03b1_5122_, v_map_5123_, v_c_5124_, v_s_5125_, v_behavior_boxed_5127_);
lean_dec(v_map_5123_);
return v_res_5128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(lean_object* v_x_5129_, lean_object* v___y_5130_, lean_object* v___y_5131_){
_start:
{
lean_object* v___x_5132_; 
v___x_5132_ = l_Lean_Parser_whitespace(v___y_5130_, v___y_5131_);
return v___x_5132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object* v_x_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_){
_start:
{
lean_object* v_res_5136_; 
v_res_5136_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(v_x_5133_, v___y_5134_, v___y_5135_);
lean_dec(v_x_5133_);
return v_res_5136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5139_; lean_object* v___x_5140_; lean_object* v___x_5141_; 
v___f_5139_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_));
v___x_5140_ = lean_st_mk_ref(v___f_5139_);
v___x_5141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5141_, 0, v___x_5140_);
return v___x_5141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object* v_a_5142_){
_start:
{
lean_object* v_res_5143_; 
v_res_5143_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_();
return v_res_5143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(lean_object* v___x_5144_){
_start:
{
lean_object* v___x_5146_; lean_object* v___x_5147_; 
v___x_5146_ = lean_st_ref_get(v___x_5144_);
v___x_5147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5147_, 0, v___x_5146_);
return v___x_5147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object* v___x_5148_, lean_object* v___y_5149_){
_start:
{
lean_object* v_res_5150_; 
v_res_5150_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(v___x_5148_);
lean_dec(v___x_5148_);
return v_res_5150_;
}
}
static lean_object* _init_l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5151_; lean_object* v___f_5152_; 
v___x_5151_ = l_Lean_Parser_categoryParserFnRef;
v___f_5152_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_5152_, 0, v___x_5151_);
return v___f_5152_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; uint8_t v___x_5163_; lean_object* v___x_5164_; 
v___f_5159_ = lean_obj_once(&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_, &l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_);
v___x_5160_ = lean_box(0);
v___x_5161_ = lean_box(2);
v___x_5162_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_));
v___x_5163_ = 0;
v___x_5164_ = l_Lean_registerEnvExtension___redArg(v___f_5159_, v___x_5160_, v___x_5161_, v___x_5162_, v___x_5163_, v___x_5163_);
return v___x_5164_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object* v_a_5165_){
_start:
{
lean_object* v_res_5166_; 
v_res_5166_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_();
return v_res_5166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn___lam__0(lean_object* v_a_5167_, lean_object* v___y_5168_, lean_object* v___y_5169_){
_start:
{
lean_object* v___x_5170_; 
v___x_5170_ = l_Lean_Parser_instInhabitedParserFn___lam__0(v___y_5168_, v___y_5169_);
return v___x_5170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn___lam__0___boxed(lean_object* v_a_5171_, lean_object* v___y_5172_, lean_object* v___y_5173_){
_start:
{
lean_object* v_res_5174_; 
v_res_5174_ = l_Lean_Parser_categoryParserFn___lam__0(v_a_5171_, v___y_5172_, v___y_5173_);
lean_dec_ref(v___y_5173_);
lean_dec_ref(v___y_5172_);
lean_dec(v_a_5171_);
return v_res_5174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn(lean_object* v_catName_5178_, lean_object* v_ctx_5179_, lean_object* v_s_5180_){
_start:
{
lean_object* v_toParserModuleContext_5181_; lean_object* v_env_5182_; lean_object* v___x_5183_; lean_object* v_asyncMode_5184_; lean_object* v___f_5185_; lean_object* v___x_5186_; uint8_t v___x_5187_; lean_object* v___x_21__overap_5188_; lean_object* v___x_5189_; 
v_toParserModuleContext_5181_ = lean_ctor_get(v_ctx_5179_, 1);
v_env_5182_ = lean_ctor_get(v_toParserModuleContext_5181_, 0);
v___x_5183_ = l_Lean_Parser_categoryParserFnExtension;
v_asyncMode_5184_ = lean_ctor_get(v___x_5183_, 2);
v___f_5185_ = ((lean_object*)(l_Lean_Parser_categoryParserFn___closed__1));
v___x_5186_ = lean_box(0);
v___x_5187_ = 0;
v___x_21__overap_5188_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___f_5185_, v___x_5183_, v_env_5182_, v_asyncMode_5184_, v___x_5186_, v___x_5187_);
v___x_5189_ = lean_apply_3(v___x_21__overap_5188_, v_catName_5178_, v_ctx_5179_, v_s_5180_);
return v___x_5189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParser___lam__0(lean_object* v_prec_5190_, lean_object* v_x_5191_){
_start:
{
lean_object* v_quotDepth_5192_; uint8_t v_suppressInsideQuot_5193_; lean_object* v_savedPos_x3f_5194_; lean_object* v_forbiddenTks_5195_; lean_object* v___x_5197_; uint8_t v_isShared_5198_; uint8_t v_isSharedCheck_5202_; 
v_quotDepth_5192_ = lean_ctor_get(v_x_5191_, 1);
v_suppressInsideQuot_5193_ = lean_ctor_get_uint8(v_x_5191_, sizeof(void*)*4);
v_savedPos_x3f_5194_ = lean_ctor_get(v_x_5191_, 2);
v_forbiddenTks_5195_ = lean_ctor_get(v_x_5191_, 3);
v_isSharedCheck_5202_ = !lean_is_exclusive(v_x_5191_);
if (v_isSharedCheck_5202_ == 0)
{
lean_object* v_unused_5203_; 
v_unused_5203_ = lean_ctor_get(v_x_5191_, 0);
lean_dec(v_unused_5203_);
v___x_5197_ = v_x_5191_;
v_isShared_5198_ = v_isSharedCheck_5202_;
goto v_resetjp_5196_;
}
else
{
lean_inc(v_forbiddenTks_5195_);
lean_inc(v_savedPos_x3f_5194_);
lean_inc(v_quotDepth_5192_);
lean_dec(v_x_5191_);
v___x_5197_ = lean_box(0);
v_isShared_5198_ = v_isSharedCheck_5202_;
goto v_resetjp_5196_;
}
v_resetjp_5196_:
{
lean_object* v___x_5200_; 
if (v_isShared_5198_ == 0)
{
lean_ctor_set(v___x_5197_, 0, v_prec_5190_);
v___x_5200_ = v___x_5197_;
goto v_reusejp_5199_;
}
else
{
lean_object* v_reuseFailAlloc_5201_; 
v_reuseFailAlloc_5201_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_5201_, 0, v_prec_5190_);
lean_ctor_set(v_reuseFailAlloc_5201_, 1, v_quotDepth_5192_);
lean_ctor_set(v_reuseFailAlloc_5201_, 2, v_savedPos_x3f_5194_);
lean_ctor_set(v_reuseFailAlloc_5201_, 3, v_forbiddenTks_5195_);
lean_ctor_set_uint8(v_reuseFailAlloc_5201_, sizeof(void*)*4, v_suppressInsideQuot_5193_);
v___x_5200_ = v_reuseFailAlloc_5201_;
goto v_reusejp_5199_;
}
v_reusejp_5199_:
{
return v___x_5200_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParser(lean_object* v_catName_5204_, lean_object* v_prec_5205_){
_start:
{
lean_object* v___f_5206_; lean_object* v___x_5207_; lean_object* v___x_5208_; lean_object* v___x_5209_; lean_object* v___x_5210_; lean_object* v___x_5211_; 
v___f_5206_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParser___lam__0), 2, 1);
lean_closure_set(v___f_5206_, 0, v_prec_5205_);
v___x_5207_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
lean_inc(v_catName_5204_);
v___x_5208_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParserFn), 3, 1);
lean_closure_set(v___x_5208_, 0, v_catName_5204_);
v___x_5209_ = lean_alloc_closure((void*)(l_Lean_Parser_withCacheFn), 4, 2);
lean_closure_set(v___x_5209_, 0, v_catName_5204_);
lean_closure_set(v___x_5209_, 1, v___x_5208_);
v___x_5210_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptCacheableContextFn), 4, 2);
lean_closure_set(v___x_5210_, 0, v___f_5206_);
lean_closure_set(v___x_5210_, 1, v___x_5209_);
v___x_5211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5211_, 0, v___x_5207_);
lean_ctor_set(v___x_5211_, 1, v___x_5210_);
return v___x_5211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_termParser(lean_object* v_prec_5215_){
_start:
{
lean_object* v___x_5216_; lean_object* v___x_5217_; 
v___x_5216_ = ((lean_object*)(l_Lean_Parser_termParser___closed__1));
v___x_5217_ = l_Lean_Parser_categoryParser(v___x_5216_, v_prec_5215_);
return v___x_5217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0(lean_object* v_c_5219_, lean_object* v_s_5220_){
_start:
{
lean_object* v_stxStack_5221_; lean_object* v_pos_5222_; lean_object* v_prev_5223_; uint8_t v___x_5224_; 
v_stxStack_5221_ = lean_ctor_get(v_s_5220_, 0);
v_pos_5222_ = lean_ctor_get(v_s_5220_, 2);
v_prev_5223_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5221_);
v___x_5224_ = l_Lean_Parser_checkTailNoWs(v_prev_5223_);
lean_dec(v_prev_5223_);
if (v___x_5224_ == 0)
{
return v_s_5220_;
}
else
{
lean_object* v_toInputContext_5225_; uint8_t v___x_5226_; 
v_toInputContext_5225_ = lean_ctor_get(v_c_5219_, 0);
v___x_5226_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_5225_, v_pos_5222_);
if (v___x_5226_ == 0)
{
lean_object* v_inputString_5227_; uint32_t v_curr_5228_; uint32_t v___x_5229_; uint8_t v___x_5230_; 
v_inputString_5227_ = lean_ctor_get(v_toInputContext_5225_, 0);
v_curr_5228_ = lean_string_utf8_get_fast(v_inputString_5227_, v_pos_5222_);
v___x_5229_ = 58;
v___x_5230_ = lean_uint32_dec_eq(v_curr_5228_, v___x_5229_);
if (v___x_5230_ == 0)
{
return v_s_5220_;
}
else
{
lean_object* v___x_5231_; lean_object* v___x_5232_; lean_object* v___x_5233_; 
v___x_5231_ = ((lean_object*)(l_Lean_Parser_checkNoImmediateColon___lam__0___closed__0));
v___x_5232_ = lean_box(0);
v___x_5233_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5220_, v___x_5231_, v___x_5232_, v___x_5230_);
return v___x_5233_;
}
}
else
{
return v_s_5220_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0___boxed(lean_object* v_c_5234_, lean_object* v_s_5235_){
_start:
{
lean_object* v_res_5236_; 
v_res_5236_ = l_Lean_Parser_checkNoImmediateColon___lam__0(v_c_5234_, v_s_5235_);
lean_dec_ref(v_c_5234_);
return v_res_5236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1(){
_start:
{
lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; 
v___x_5249_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1));
v___x_5250_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__2));
v___x_5251_ = l_Lean_addBuiltinDocString(v___x_5249_, v___x_5250_);
return v___x_5251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___boxed(lean_object* v_a_5252_){
_start:
{
lean_object* v_res_5253_; 
v_res_5253_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1();
return v_res_5253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setExpectedFn(lean_object* v_expected_5254_, lean_object* v_p_5255_, lean_object* v_c_5256_, lean_object* v_s_5257_){
_start:
{
lean_object* v___x_5258_; lean_object* v_errorMsg_5259_; 
v___x_5258_ = lean_apply_2(v_p_5255_, v_c_5256_, v_s_5257_);
v_errorMsg_5259_ = lean_ctor_get(v___x_5258_, 4);
lean_inc(v_errorMsg_5259_);
if (lean_obj_tag(v_errorMsg_5259_) == 1)
{
lean_object* v_val_5260_; lean_object* v___x_5262_; uint8_t v_isShared_5263_; uint8_t v_isSharedCheck_5290_; 
v_val_5260_ = lean_ctor_get(v_errorMsg_5259_, 0);
v_isSharedCheck_5290_ = !lean_is_exclusive(v_errorMsg_5259_);
if (v_isSharedCheck_5290_ == 0)
{
v___x_5262_ = v_errorMsg_5259_;
v_isShared_5263_ = v_isSharedCheck_5290_;
goto v_resetjp_5261_;
}
else
{
lean_inc(v_val_5260_);
lean_dec(v_errorMsg_5259_);
v___x_5262_ = lean_box(0);
v_isShared_5263_ = v_isSharedCheck_5290_;
goto v_resetjp_5261_;
}
v_resetjp_5261_:
{
lean_object* v_stxStack_5264_; lean_object* v_lhsPrec_5265_; lean_object* v_pos_5266_; lean_object* v_cache_5267_; lean_object* v_recoveredErrors_5268_; lean_object* v___x_5270_; uint8_t v_isShared_5271_; uint8_t v_isSharedCheck_5288_; 
v_stxStack_5264_ = lean_ctor_get(v___x_5258_, 0);
v_lhsPrec_5265_ = lean_ctor_get(v___x_5258_, 1);
v_pos_5266_ = lean_ctor_get(v___x_5258_, 2);
v_cache_5267_ = lean_ctor_get(v___x_5258_, 3);
v_recoveredErrors_5268_ = lean_ctor_get(v___x_5258_, 5);
v_isSharedCheck_5288_ = !lean_is_exclusive(v___x_5258_);
if (v_isSharedCheck_5288_ == 0)
{
lean_object* v_unused_5289_; 
v_unused_5289_ = lean_ctor_get(v___x_5258_, 4);
lean_dec(v_unused_5289_);
v___x_5270_ = v___x_5258_;
v_isShared_5271_ = v_isSharedCheck_5288_;
goto v_resetjp_5269_;
}
else
{
lean_inc(v_recoveredErrors_5268_);
lean_inc(v_cache_5267_);
lean_inc(v_pos_5266_);
lean_inc(v_lhsPrec_5265_);
lean_inc(v_stxStack_5264_);
lean_dec(v___x_5258_);
v___x_5270_ = lean_box(0);
v_isShared_5271_ = v_isSharedCheck_5288_;
goto v_resetjp_5269_;
}
v_resetjp_5269_:
{
lean_object* v_unexpectedTk_5272_; lean_object* v_unexpected_5273_; lean_object* v___x_5275_; uint8_t v_isShared_5276_; uint8_t v_isSharedCheck_5286_; 
v_unexpectedTk_5272_ = lean_ctor_get(v_val_5260_, 0);
v_unexpected_5273_ = lean_ctor_get(v_val_5260_, 1);
v_isSharedCheck_5286_ = !lean_is_exclusive(v_val_5260_);
if (v_isSharedCheck_5286_ == 0)
{
lean_object* v_unused_5287_; 
v_unused_5287_ = lean_ctor_get(v_val_5260_, 2);
lean_dec(v_unused_5287_);
v___x_5275_ = v_val_5260_;
v_isShared_5276_ = v_isSharedCheck_5286_;
goto v_resetjp_5274_;
}
else
{
lean_inc(v_unexpected_5273_);
lean_inc(v_unexpectedTk_5272_);
lean_dec(v_val_5260_);
v___x_5275_ = lean_box(0);
v_isShared_5276_ = v_isSharedCheck_5286_;
goto v_resetjp_5274_;
}
v_resetjp_5274_:
{
lean_object* v___x_5278_; 
if (v_isShared_5276_ == 0)
{
lean_ctor_set(v___x_5275_, 2, v_expected_5254_);
v___x_5278_ = v___x_5275_;
goto v_reusejp_5277_;
}
else
{
lean_object* v_reuseFailAlloc_5285_; 
v_reuseFailAlloc_5285_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5285_, 0, v_unexpectedTk_5272_);
lean_ctor_set(v_reuseFailAlloc_5285_, 1, v_unexpected_5273_);
lean_ctor_set(v_reuseFailAlloc_5285_, 2, v_expected_5254_);
v___x_5278_ = v_reuseFailAlloc_5285_;
goto v_reusejp_5277_;
}
v_reusejp_5277_:
{
lean_object* v___x_5280_; 
if (v_isShared_5263_ == 0)
{
lean_ctor_set(v___x_5262_, 0, v___x_5278_);
v___x_5280_ = v___x_5262_;
goto v_reusejp_5279_;
}
else
{
lean_object* v_reuseFailAlloc_5284_; 
v_reuseFailAlloc_5284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5284_, 0, v___x_5278_);
v___x_5280_ = v_reuseFailAlloc_5284_;
goto v_reusejp_5279_;
}
v_reusejp_5279_:
{
lean_object* v___x_5282_; 
if (v_isShared_5271_ == 0)
{
lean_ctor_set(v___x_5270_, 4, v___x_5280_);
v___x_5282_ = v___x_5270_;
goto v_reusejp_5281_;
}
else
{
lean_object* v_reuseFailAlloc_5283_; 
v_reuseFailAlloc_5283_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5283_, 0, v_stxStack_5264_);
lean_ctor_set(v_reuseFailAlloc_5283_, 1, v_lhsPrec_5265_);
lean_ctor_set(v_reuseFailAlloc_5283_, 2, v_pos_5266_);
lean_ctor_set(v_reuseFailAlloc_5283_, 3, v_cache_5267_);
lean_ctor_set(v_reuseFailAlloc_5283_, 4, v___x_5280_);
lean_ctor_set(v_reuseFailAlloc_5283_, 5, v_recoveredErrors_5268_);
v___x_5282_ = v_reuseFailAlloc_5283_;
goto v_reusejp_5281_;
}
v_reusejp_5281_:
{
return v___x_5282_;
}
}
}
}
}
}
}
else
{
lean_dec(v_errorMsg_5259_);
lean_dec(v_expected_5254_);
return v___x_5258_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setExpected(lean_object* v_expected_5291_, lean_object* v_p_5292_){
_start:
{
lean_object* v_info_5293_; lean_object* v_fn_5294_; lean_object* v___x_5296_; uint8_t v_isShared_5297_; uint8_t v_isSharedCheck_5302_; 
v_info_5293_ = lean_ctor_get(v_p_5292_, 0);
v_fn_5294_ = lean_ctor_get(v_p_5292_, 1);
v_isSharedCheck_5302_ = !lean_is_exclusive(v_p_5292_);
if (v_isSharedCheck_5302_ == 0)
{
v___x_5296_ = v_p_5292_;
v_isShared_5297_ = v_isSharedCheck_5302_;
goto v_resetjp_5295_;
}
else
{
lean_inc(v_fn_5294_);
lean_inc(v_info_5293_);
lean_dec(v_p_5292_);
v___x_5296_ = lean_box(0);
v_isShared_5297_ = v_isSharedCheck_5302_;
goto v_resetjp_5295_;
}
v_resetjp_5295_:
{
lean_object* v___x_5298_; lean_object* v___x_5300_; 
v___x_5298_ = lean_alloc_closure((void*)(l_Lean_Parser_setExpectedFn), 4, 2);
lean_closure_set(v___x_5298_, 0, v_expected_5291_);
lean_closure_set(v___x_5298_, 1, v_fn_5294_);
if (v_isShared_5297_ == 0)
{
lean_ctor_set(v___x_5296_, 1, v___x_5298_);
v___x_5300_ = v___x_5296_;
goto v_reusejp_5299_;
}
else
{
lean_object* v_reuseFailAlloc_5301_; 
v_reuseFailAlloc_5301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5301_, 0, v_info_5293_);
lean_ctor_set(v_reuseFailAlloc_5301_, 1, v___x_5298_);
v___x_5300_ = v_reuseFailAlloc_5301_;
goto v_reusejp_5299_;
}
v_reusejp_5299_:
{
return v___x_5300_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_pushNone___lam__0(lean_object* v_x_5303_, lean_object* v_s_5304_){
_start:
{
lean_object* v___x_5305_; lean_object* v___x_5306_; 
v___x_5305_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__12));
v___x_5306_ = l_Lean_Parser_ParserState_pushSyntax(v_s_5304_, v___x_5305_);
return v___x_5306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_pushNone___lam__0___boxed(lean_object* v_x_5307_, lean_object* v_s_5308_){
_start:
{
lean_object* v_res_5309_; 
v_res_5309_ = l_Lean_Parser_pushNone___lam__0(v_x_5307_, v_s_5308_);
lean_dec_ref(v_x_5307_);
return v_res_5309_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__3(void){
_start:
{
lean_object* v___x_5319_; lean_object* v___x_5320_; 
v___x_5319_ = ((lean_object*)(l_Lean_Parser_antiquotNestedExpr___closed__2));
v___x_5320_ = l_Lean_Parser_symbolNoAntiquot(v___x_5319_);
return v___x_5320_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__4(void){
_start:
{
lean_object* v___x_5321_; lean_object* v___x_5322_; 
v___x_5321_ = lean_unsigned_to_nat(0u);
v___x_5322_ = l_Lean_Parser_termParser(v___x_5321_);
return v___x_5322_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__5(void){
_start:
{
lean_object* v___x_5323_; lean_object* v___x_5324_; 
v___x_5323_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__4, &l_Lean_Parser_antiquotNestedExpr___closed__4_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__4);
v___x_5324_ = l_Lean_Parser_decQuotDepth(v___x_5323_);
return v___x_5324_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__6(void){
_start:
{
lean_object* v___x_5325_; lean_object* v___x_5326_; 
v___x_5325_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__6));
v___x_5326_ = l_Lean_Parser_symbolNoAntiquot(v___x_5325_);
return v___x_5326_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__7(void){
_start:
{
lean_object* v___x_5327_; lean_object* v___x_5328_; lean_object* v___x_5329_; 
v___x_5327_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__6, &l_Lean_Parser_antiquotNestedExpr___closed__6_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__6);
v___x_5328_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__5, &l_Lean_Parser_antiquotNestedExpr___closed__5_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__5);
v___x_5329_ = l_Lean_Parser_andthen(v___x_5328_, v___x_5327_);
return v___x_5329_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__8(void){
_start:
{
lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; 
v___x_5330_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__7, &l_Lean_Parser_antiquotNestedExpr___closed__7_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__7);
v___x_5331_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__3, &l_Lean_Parser_antiquotNestedExpr___closed__3_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__3);
v___x_5332_ = l_Lean_Parser_andthen(v___x_5331_, v___x_5330_);
return v___x_5332_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__9(void){
_start:
{
lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; 
v___x_5333_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__8, &l_Lean_Parser_antiquotNestedExpr___closed__8_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__8);
v___x_5334_ = ((lean_object*)(l_Lean_Parser_antiquotNestedExpr___closed__1));
v___x_5335_ = l_Lean_Parser_node(v___x_5334_, v___x_5333_);
return v___x_5335_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr(void){
_start:
{
lean_object* v___x_5336_; 
v___x_5336_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__9, &l_Lean_Parser_antiquotNestedExpr___closed__9_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__9);
return v___x_5336_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__1(void){
_start:
{
lean_object* v___x_5338_; lean_object* v___x_5339_; 
v___x_5338_ = ((lean_object*)(l_Lean_Parser_antiquotExpr___closed__0));
v___x_5339_ = l_Lean_Parser_symbolNoAntiquot(v___x_5338_);
return v___x_5339_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__2(void){
_start:
{
lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; 
v___x_5340_ = l_Lean_Parser_antiquotNestedExpr;
v___x_5341_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__1, &l_Lean_Parser_antiquotExpr___closed__1_once, _init_l_Lean_Parser_antiquotExpr___closed__1);
v___x_5342_ = l_Lean_Parser_orelse(v___x_5341_, v___x_5340_);
return v___x_5342_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__3(void){
_start:
{
lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; 
v___x_5343_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__2, &l_Lean_Parser_antiquotExpr___closed__2_once, _init_l_Lean_Parser_antiquotExpr___closed__2);
v___x_5344_ = l_Lean_Parser_identNoAntiquot;
v___x_5345_ = l_Lean_Parser_orelse(v___x_5344_, v___x_5343_);
return v___x_5345_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr(void){
_start:
{
lean_object* v___x_5346_; 
v___x_5346_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__3, &l_Lean_Parser_antiquotExpr___closed__3_once, _init_l_Lean_Parser_antiquotExpr___closed__3);
return v___x_5346_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__1(void){
_start:
{
lean_object* v___x_5348_; lean_object* v___x_5349_; 
v___x_5348_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__0));
v___x_5349_ = l_Lean_Parser_checkNoWsBefore(v___x_5348_);
return v___x_5349_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__3(void){
_start:
{
lean_object* v___x_5351_; lean_object* v___x_5352_; 
v___x_5351_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__2));
v___x_5352_ = l_Lean_Parser_symbolNoAntiquot(v___x_5351_);
return v___x_5352_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__5(void){
_start:
{
lean_object* v___x_5354_; lean_object* v___x_5355_; 
v___x_5354_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__4));
v___x_5355_ = l_Lean_Parser_symbolNoAntiquot(v___x_5354_);
return v___x_5355_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__6(void){
_start:
{
lean_object* v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; 
v___x_5356_ = l_Lean_Parser_antiquotExpr;
v___x_5357_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__1, &l_Lean_Parser_tokenAntiquotFn___closed__1_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__1);
v___x_5358_ = l_Lean_Parser_andthen(v___x_5357_, v___x_5356_);
return v___x_5358_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__7(void){
_start:
{
lean_object* v___x_5359_; lean_object* v___x_5360_; lean_object* v___x_5361_; 
v___x_5359_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__6, &l_Lean_Parser_tokenAntiquotFn___closed__6_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__6);
v___x_5360_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__5, &l_Lean_Parser_tokenAntiquotFn___closed__5_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__5);
v___x_5361_ = l_Lean_Parser_andthen(v___x_5360_, v___x_5359_);
return v___x_5361_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__8(void){
_start:
{
lean_object* v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; 
v___x_5362_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__7, &l_Lean_Parser_tokenAntiquotFn___closed__7_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__7);
v___x_5363_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__3, &l_Lean_Parser_tokenAntiquotFn___closed__3_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__3);
v___x_5364_ = l_Lean_Parser_andthen(v___x_5363_, v___x_5362_);
return v___x_5364_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__9(void){
_start:
{
lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; 
v___x_5365_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__8, &l_Lean_Parser_tokenAntiquotFn___closed__8_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__8);
v___x_5366_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__1, &l_Lean_Parser_tokenAntiquotFn___closed__1_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__1);
v___x_5367_ = l_Lean_Parser_andthen(v___x_5366_, v___x_5365_);
return v___x_5367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenAntiquotFn(lean_object* v_c_5371_, lean_object* v_s_5372_){
_start:
{
lean_object* v_pos_5373_; lean_object* v_errorMsg_5374_; lean_object* v___x_5375_; uint8_t v___x_5376_; 
v_pos_5373_ = lean_ctor_get(v_s_5372_, 2);
v_errorMsg_5374_ = lean_ctor_get(v_s_5372_, 4);
v___x_5375_ = lean_box(0);
v___x_5376_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5374_, v___x_5375_);
if (v___x_5376_ == 0)
{
lean_dec_ref(v_c_5371_);
return v_s_5372_;
}
else
{
lean_object* v___x_5377_; lean_object* v_fn_5378_; lean_object* v_iniSz_5379_; lean_object* v_s_5380_; lean_object* v_errorMsg_5381_; uint8_t v___x_5382_; 
lean_inc(v_pos_5373_);
v___x_5377_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__9, &l_Lean_Parser_tokenAntiquotFn___closed__9_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__9);
v_fn_5378_ = lean_ctor_get(v___x_5377_, 1);
v_iniSz_5379_ = l_Lean_Parser_ParserState_stackSize(v_s_5372_);
lean_inc_ref(v_fn_5378_);
v_s_5380_ = lean_apply_2(v_fn_5378_, v_c_5371_, v_s_5372_);
v_errorMsg_5381_ = lean_ctor_get(v_s_5380_, 4);
lean_inc(v_errorMsg_5381_);
v___x_5382_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5381_, v___x_5375_);
lean_dec(v_errorMsg_5381_);
if (v___x_5382_ == 0)
{
lean_object* v___x_5383_; 
v___x_5383_ = l_Lean_Parser_ParserState_restore(v_s_5380_, v_iniSz_5379_, v_pos_5373_);
lean_dec(v_iniSz_5379_);
return v___x_5383_;
}
else
{
lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; 
lean_dec(v_pos_5373_);
v___x_5384_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__11));
v___x_5385_ = lean_unsigned_to_nat(1u);
v___x_5386_ = lean_nat_sub(v_iniSz_5379_, v___x_5385_);
lean_dec(v_iniSz_5379_);
v___x_5387_ = l_Lean_Parser_ParserState_mkNode(v_s_5380_, v___x_5384_, v___x_5386_);
lean_dec(v___x_5386_);
return v___x_5387_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenWithAntiquot___lam__0(lean_object* v_fn_5388_, lean_object* v___y_5389_, lean_object* v___y_5390_){
_start:
{
lean_object* v_toInputContext_5391_; lean_object* v_s_5392_; lean_object* v_pos_5393_; lean_object* v_inputString_5394_; uint32_t v___x_5395_; uint32_t v___x_5396_; uint8_t v___x_5397_; 
v_toInputContext_5391_ = lean_ctor_get(v___y_5389_, 0);
lean_inc_ref(v___y_5389_);
v_s_5392_ = lean_apply_2(v_fn_5388_, v___y_5389_, v___y_5390_);
v_pos_5393_ = lean_ctor_get(v_s_5392_, 2);
lean_inc(v_pos_5393_);
v_inputString_5394_ = lean_ctor_get(v_toInputContext_5391_, 0);
v___x_5395_ = lean_string_utf8_get(v_inputString_5394_, v_pos_5393_);
lean_dec(v_pos_5393_);
v___x_5396_ = 37;
v___x_5397_ = lean_uint32_dec_eq(v___x_5395_, v___x_5396_);
if (v___x_5397_ == 0)
{
lean_dec_ref(v___y_5389_);
return v_s_5392_;
}
else
{
lean_object* v___x_5398_; 
v___x_5398_ = l_Lean_Parser_tokenAntiquotFn(v___y_5389_, v_s_5392_);
return v___x_5398_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenWithAntiquot(lean_object* v_p_5399_){
_start:
{
lean_object* v_info_5400_; lean_object* v_fn_5401_; lean_object* v___x_5403_; uint8_t v_isShared_5404_; uint8_t v_isSharedCheck_5409_; 
v_info_5400_ = lean_ctor_get(v_p_5399_, 0);
v_fn_5401_ = lean_ctor_get(v_p_5399_, 1);
v_isSharedCheck_5409_ = !lean_is_exclusive(v_p_5399_);
if (v_isSharedCheck_5409_ == 0)
{
v___x_5403_ = v_p_5399_;
v_isShared_5404_ = v_isSharedCheck_5409_;
goto v_resetjp_5402_;
}
else
{
lean_inc(v_fn_5401_);
lean_inc(v_info_5400_);
lean_dec(v_p_5399_);
v___x_5403_ = lean_box(0);
v_isShared_5404_ = v_isSharedCheck_5409_;
goto v_resetjp_5402_;
}
v_resetjp_5402_:
{
lean_object* v___f_5405_; lean_object* v___x_5407_; 
v___f_5405_ = lean_alloc_closure((void*)(l_Lean_Parser_tokenWithAntiquot___lam__0), 3, 1);
lean_closure_set(v___f_5405_, 0, v_fn_5401_);
if (v_isShared_5404_ == 0)
{
lean_ctor_set(v___x_5403_, 1, v___f_5405_);
v___x_5407_ = v___x_5403_;
goto v_reusejp_5406_;
}
else
{
lean_object* v_reuseFailAlloc_5408_; 
v_reuseFailAlloc_5408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5408_, 0, v_info_5400_);
lean_ctor_set(v_reuseFailAlloc_5408_, 1, v___f_5405_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_symbol(lean_object* v_sym_5410_){
_start:
{
lean_object* v___x_5411_; lean_object* v___x_5412_; 
v___x_5411_ = l_Lean_Parser_symbolNoAntiquot(v_sym_5410_);
v___x_5412_ = l_Lean_Parser_tokenWithAntiquot(v___x_5411_);
return v___x_5412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbol(lean_object* v_sym_5415_, uint8_t v_includeIdent_5416_){
_start:
{
lean_object* v___x_5417_; lean_object* v___x_5418_; 
v___x_5417_ = l_Lean_Parser_nonReservedSymbolNoAntiquot(v_sym_5415_, v_includeIdent_5416_);
v___x_5418_ = l_Lean_Parser_tokenWithAntiquot(v___x_5417_);
return v___x_5418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbol___boxed(lean_object* v_sym_5419_, lean_object* v_includeIdent_5420_){
_start:
{
uint8_t v_includeIdent_boxed_5421_; lean_object* v_res_5422_; 
v_includeIdent_boxed_5421_ = lean_unbox(v_includeIdent_5420_);
v_res_5422_ = l_Lean_Parser_nonReservedSymbol(v_sym_5419_, v_includeIdent_boxed_5421_);
return v_res_5422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol___redArg(lean_object* v_sym_5423_, lean_object* v_asciiSym_5424_){
_start:
{
lean_object* v___x_5425_; lean_object* v___x_5426_; 
v___x_5425_ = l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(v_sym_5423_, v_asciiSym_5424_);
v___x_5426_ = l_Lean_Parser_tokenWithAntiquot(v___x_5425_);
return v___x_5426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol(lean_object* v_sym_5427_, lean_object* v_asciiSym_5428_, uint8_t v_preserveForPP_5429_){
_start:
{
lean_object* v___x_5430_; 
v___x_5430_ = l_Lean_Parser_unicodeSymbol___redArg(v_sym_5427_, v_asciiSym_5428_);
return v___x_5430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol___boxed(lean_object* v_sym_5431_, lean_object* v_asciiSym_5432_, lean_object* v_preserveForPP_5433_){
_start:
{
uint8_t v_preserveForPP_boxed_5434_; lean_object* v_res_5435_; 
v_preserveForPP_boxed_5434_ = lean_unbox(v_preserveForPP_5433_);
v_res_5435_ = l_Lean_Parser_unicodeSymbol(v_sym_5431_, v_asciiSym_5432_, v_preserveForPP_boxed_5434_);
return v_res_5435_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__0(void){
_start:
{
lean_object* v___x_5436_; lean_object* v___x_5437_; 
v___x_5436_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__4));
v___x_5437_ = l_Lean_Parser_symbol(v___x_5436_);
return v___x_5437_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__1(void){
_start:
{
lean_object* v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; 
v___x_5438_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__0, &l_Lean_Parser_mkAntiquot___closed__0_once, _init_l_Lean_Parser_mkAntiquot___closed__0);
v___x_5439_ = lean_box(0);
v___x_5440_ = l_Lean_Parser_setExpected(v___x_5439_, v___x_5438_);
return v___x_5440_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__2(void){
_start:
{
lean_object* v___x_5441_; lean_object* v___x_5442_; 
v___x_5441_ = ((lean_object*)(l_Lean_Parser_chFn___closed__1));
v___x_5442_ = l_Lean_Parser_checkNoWsBefore(v___x_5441_);
return v___x_5442_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__3(void){
_start:
{
lean_object* v___x_5443_; lean_object* v___x_5444_; lean_object* v___x_5445_; 
v___x_5443_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__0, &l_Lean_Parser_mkAntiquot___closed__0_once, _init_l_Lean_Parser_mkAntiquot___closed__0);
v___x_5444_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__2, &l_Lean_Parser_mkAntiquot___closed__2_once, _init_l_Lean_Parser_mkAntiquot___closed__2);
v___x_5445_ = l_Lean_Parser_andthen(v___x_5444_, v___x_5443_);
return v___x_5445_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__4(void){
_start:
{
lean_object* v___x_5446_; lean_object* v___x_5447_; 
v___x_5446_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__3, &l_Lean_Parser_mkAntiquot___closed__3_once, _init_l_Lean_Parser_mkAntiquot___closed__3);
v___x_5447_ = l_Lean_Parser_manyNoAntiquot(v___x_5446_);
return v___x_5447_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__6(void){
_start:
{
lean_object* v___x_5449_; lean_object* v___x_5450_; 
v___x_5449_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__5));
v___x_5450_ = l_Lean_Parser_checkNoWsBefore(v___x_5449_);
return v___x_5450_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__13(void){
_start:
{
lean_object* v___x_5459_; lean_object* v___x_5460_; 
v___x_5459_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__12));
v___x_5460_ = l_Lean_Parser_symbol(v___x_5459_);
return v___x_5460_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__14(void){
_start:
{
lean_object* v___x_5461_; lean_object* v___x_5462_; lean_object* v___x_5463_; 
v___x_5461_ = ((lean_object*)(l_Lean_Parser_pushNone));
v___x_5462_ = ((lean_object*)(l_Lean_Parser_checkNoImmediateColon));
v___x_5463_ = l_Lean_Parser_andthen(v___x_5462_, v___x_5461_);
return v___x_5463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquot(lean_object* v_name_5467_, lean_object* v_kind_5468_, uint8_t v_anonymous_5469_, uint8_t v_isPseudoKind_5470_){
_start:
{
lean_object* v___y_5472_; lean_object* v___y_5473_; lean_object* v___y_5486_; 
if (v_isPseudoKind_5470_ == 0)
{
lean_object* v___x_5504_; 
v___x_5504_ = lean_box(0);
v___y_5486_ = v___x_5504_;
goto v___jp_5485_;
}
else
{
lean_object* v___x_5505_; 
v___x_5505_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__16));
v___y_5486_ = v___x_5505_;
goto v___jp_5485_;
}
v___jp_5471_:
{
lean_object* v___x_5474_; lean_object* v___x_5475_; lean_object* v___x_5476_; lean_object* v___x_5477_; lean_object* v___x_5478_; lean_object* v___x_5479_; lean_object* v___x_5480_; lean_object* v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; 
v___x_5474_ = l_Lean_Parser_maxPrec;
v___x_5475_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__1, &l_Lean_Parser_mkAntiquot___closed__1_once, _init_l_Lean_Parser_mkAntiquot___closed__1);
v___x_5476_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__4, &l_Lean_Parser_mkAntiquot___closed__4_once, _init_l_Lean_Parser_mkAntiquot___closed__4);
v___x_5477_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__6, &l_Lean_Parser_mkAntiquot___closed__6_once, _init_l_Lean_Parser_mkAntiquot___closed__6);
v___x_5478_ = l_Lean_Parser_antiquotExpr;
v___x_5479_ = l_Lean_Parser_andthen(v___x_5478_, v___y_5473_);
v___x_5480_ = l_Lean_Parser_andthen(v___x_5477_, v___x_5479_);
v___x_5481_ = l_Lean_Parser_andthen(v___x_5476_, v___x_5480_);
v___x_5482_ = l_Lean_Parser_andthen(v___x_5475_, v___x_5481_);
v___x_5483_ = l_Lean_Parser_atomic(v___x_5482_);
v___x_5484_ = l_Lean_Parser_leadingNode(v___y_5472_, v___x_5474_, v___x_5483_);
return v___x_5484_;
}
v___jp_5485_:
{
lean_object* v___x_5487_; lean_object* v___x_5488_; lean_object* v_kind_5489_; lean_object* v___x_5490_; lean_object* v___x_5491_; lean_object* v___x_5492_; lean_object* v___x_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; lean_object* v___x_5496_; uint8_t v___x_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; lean_object* v___x_5500_; lean_object* v_nameP_5501_; 
lean_inc(v___y_5486_);
v___x_5487_ = l_Lean_Name_append(v_kind_5468_, v___y_5486_);
v___x_5488_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__8));
v_kind_5489_ = l_Lean_Name_append(v___x_5487_, v___x_5488_);
v___x_5490_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__10));
v___x_5491_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__11));
v___x_5492_ = lean_string_append(v___x_5491_, v_name_5467_);
v___x_5493_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_5494_ = lean_string_append(v___x_5492_, v___x_5493_);
v___x_5495_ = l_Lean_Parser_checkNoWsBefore(v___x_5494_);
v___x_5496_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__13, &l_Lean_Parser_mkAntiquot___closed__13_once, _init_l_Lean_Parser_mkAntiquot___closed__13);
v___x_5497_ = 0;
v___x_5498_ = l_Lean_Parser_nonReservedSymbol(v_name_5467_, v___x_5497_);
v___x_5499_ = l_Lean_Parser_andthen(v___x_5496_, v___x_5498_);
v___x_5500_ = l_Lean_Parser_andthen(v___x_5495_, v___x_5499_);
v_nameP_5501_ = l_Lean_Parser_node(v___x_5490_, v___x_5500_);
if (v_anonymous_5469_ == 0)
{
v___y_5472_ = v_kind_5489_;
v___y_5473_ = v_nameP_5501_;
goto v___jp_5471_;
}
else
{
lean_object* v___x_5502_; lean_object* v___x_5503_; 
v___x_5502_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__14, &l_Lean_Parser_mkAntiquot___closed__14_once, _init_l_Lean_Parser_mkAntiquot___closed__14);
v___x_5503_ = l_Lean_Parser_orelse(v_nameP_5501_, v___x_5502_);
v___y_5472_ = v_kind_5489_;
v___y_5473_ = v___x_5503_;
goto v___jp_5471_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquot___boxed(lean_object* v_name_5506_, lean_object* v_kind_5507_, lean_object* v_anonymous_5508_, lean_object* v_isPseudoKind_5509_){
_start:
{
uint8_t v_anonymous_boxed_5510_; uint8_t v_isPseudoKind_boxed_5511_; lean_object* v_res_5512_; 
v_anonymous_boxed_5510_ = lean_unbox(v_anonymous_5508_);
v_isPseudoKind_boxed_5511_ = lean_unbox(v_isPseudoKind_5509_);
v_res_5512_ = l_Lean_Parser_mkAntiquot(v_name_5506_, v_kind_5507_, v_anonymous_boxed_5510_, v_isPseudoKind_boxed_5511_);
return v_res_5512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1(){
_start:
{
lean_object* v___x_5520_; lean_object* v___x_5521_; lean_object* v___x_5522_; 
v___x_5520_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1));
v___x_5521_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__2));
v___x_5522_ = l_Lean_addBuiltinDocString(v___x_5520_, v___x_5521_);
return v___x_5522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___boxed(lean_object* v_a_5523_){
_start:
{
lean_object* v_res_5524_; 
v_res_5524_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1();
return v_res_5524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotFn(lean_object* v_antiquotP_5525_, lean_object* v_p_5526_, uint8_t v_antiquotBehavior_5527_, lean_object* v_c_5528_, lean_object* v_s_5529_){
_start:
{
lean_object* v_toInputContext_5530_; lean_object* v_pos_5531_; lean_object* v_inputString_5532_; uint32_t v___x_5533_; uint32_t v___x_5534_; uint8_t v___x_5535_; 
v_toInputContext_5530_ = lean_ctor_get(v_c_5528_, 0);
v_pos_5531_ = lean_ctor_get(v_s_5529_, 2);
v_inputString_5532_ = lean_ctor_get(v_toInputContext_5530_, 0);
v___x_5533_ = lean_string_utf8_get(v_inputString_5532_, v_pos_5531_);
v___x_5534_ = 36;
v___x_5535_ = lean_uint32_dec_eq(v___x_5533_, v___x_5534_);
if (v___x_5535_ == 0)
{
lean_object* v___x_5536_; 
lean_dec_ref(v_antiquotP_5525_);
v___x_5536_ = lean_apply_2(v_p_5526_, v_c_5528_, v_s_5529_);
return v___x_5536_;
}
else
{
lean_object* v___x_5537_; 
v___x_5537_ = l_Lean_Parser_orelseFnCore(v_antiquotP_5525_, v_p_5526_, v_antiquotBehavior_5527_, v_c_5528_, v_s_5529_);
return v___x_5537_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotFn___boxed(lean_object* v_antiquotP_5538_, lean_object* v_p_5539_, lean_object* v_antiquotBehavior_5540_, lean_object* v_c_5541_, lean_object* v_s_5542_){
_start:
{
uint8_t v_antiquotBehavior_boxed_5543_; lean_object* v_res_5544_; 
v_antiquotBehavior_boxed_5543_ = lean_unbox(v_antiquotBehavior_5540_);
v_res_5544_ = l_Lean_Parser_withAntiquotFn(v_antiquotP_5538_, v_p_5539_, v_antiquotBehavior_boxed_5543_, v_c_5541_, v_s_5542_);
return v_res_5544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquot(lean_object* v_antiquotP_5545_, lean_object* v_p_5546_){
_start:
{
lean_object* v_info_5547_; lean_object* v_fn_5548_; lean_object* v_info_5549_; lean_object* v_fn_5550_; lean_object* v___x_5552_; uint8_t v_isShared_5553_; uint8_t v_isSharedCheck_5561_; 
v_info_5547_ = lean_ctor_get(v_antiquotP_5545_, 0);
lean_inc_ref(v_info_5547_);
v_fn_5548_ = lean_ctor_get(v_antiquotP_5545_, 1);
lean_inc_ref(v_fn_5548_);
lean_dec_ref(v_antiquotP_5545_);
v_info_5549_ = lean_ctor_get(v_p_5546_, 0);
v_fn_5550_ = lean_ctor_get(v_p_5546_, 1);
v_isSharedCheck_5561_ = !lean_is_exclusive(v_p_5546_);
if (v_isSharedCheck_5561_ == 0)
{
v___x_5552_ = v_p_5546_;
v_isShared_5553_ = v_isSharedCheck_5561_;
goto v_resetjp_5551_;
}
else
{
lean_inc(v_fn_5550_);
lean_inc(v_info_5549_);
lean_dec(v_p_5546_);
v___x_5552_ = lean_box(0);
v_isShared_5553_ = v_isSharedCheck_5561_;
goto v_resetjp_5551_;
}
v_resetjp_5551_:
{
lean_object* v___x_5554_; uint8_t v___x_5555_; lean_object* v___x_5556_; lean_object* v___x_5557_; lean_object* v___x_5559_; 
v___x_5554_ = l_Lean_Parser_orelseInfo(v_info_5547_, v_info_5549_);
v___x_5555_ = 1;
v___x_5556_ = lean_box(v___x_5555_);
v___x_5557_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotFn___boxed), 5, 3);
lean_closure_set(v___x_5557_, 0, v_fn_5548_);
lean_closure_set(v___x_5557_, 1, v_fn_5550_);
lean_closure_set(v___x_5557_, 2, v___x_5556_);
if (v_isShared_5553_ == 0)
{
lean_ctor_set(v___x_5552_, 1, v___x_5557_);
lean_ctor_set(v___x_5552_, 0, v___x_5554_);
v___x_5559_ = v___x_5552_;
goto v_reusejp_5558_;
}
else
{
lean_object* v_reuseFailAlloc_5560_; 
v_reuseFailAlloc_5560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5560_, 0, v___x_5554_);
lean_ctor_set(v_reuseFailAlloc_5560_, 1, v___x_5557_);
v___x_5559_ = v_reuseFailAlloc_5560_;
goto v_reusejp_5558_;
}
v_reusejp_5558_:
{
return v___x_5559_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1(){
_start:
{
lean_object* v___x_5569_; lean_object* v___x_5570_; lean_object* v___x_5571_; 
v___x_5569_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1));
v___x_5570_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__2));
v___x_5571_ = l_Lean_addBuiltinDocString(v___x_5569_, v___x_5570_);
return v___x_5571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___boxed(lean_object* v_a_5572_){
_start:
{
lean_object* v_res_5573_; 
v_res_5573_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1();
return v_res_5573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotAcceptLhs(lean_object* v_antiquotP_5574_, lean_object* v_p_5575_){
_start:
{
lean_object* v_info_5576_; lean_object* v_fn_5577_; lean_object* v_info_5578_; lean_object* v_fn_5579_; lean_object* v___x_5581_; uint8_t v_isShared_5582_; uint8_t v_isSharedCheck_5590_; 
v_info_5576_ = lean_ctor_get(v_antiquotP_5574_, 0);
lean_inc_ref(v_info_5576_);
v_fn_5577_ = lean_ctor_get(v_antiquotP_5574_, 1);
lean_inc_ref(v_fn_5577_);
lean_dec_ref(v_antiquotP_5574_);
v_info_5578_ = lean_ctor_get(v_p_5575_, 0);
v_fn_5579_ = lean_ctor_get(v_p_5575_, 1);
v_isSharedCheck_5590_ = !lean_is_exclusive(v_p_5575_);
if (v_isSharedCheck_5590_ == 0)
{
v___x_5581_ = v_p_5575_;
v_isShared_5582_ = v_isSharedCheck_5590_;
goto v_resetjp_5580_;
}
else
{
lean_inc(v_fn_5579_);
lean_inc(v_info_5578_);
lean_dec(v_p_5575_);
v___x_5581_ = lean_box(0);
v_isShared_5582_ = v_isSharedCheck_5590_;
goto v_resetjp_5580_;
}
v_resetjp_5580_:
{
lean_object* v___x_5583_; uint8_t v___x_5584_; lean_object* v___x_5585_; lean_object* v___x_5586_; lean_object* v___x_5588_; 
v___x_5583_ = l_Lean_Parser_orelseInfo(v_info_5576_, v_info_5578_);
v___x_5584_ = 0;
v___x_5585_ = lean_box(v___x_5584_);
v___x_5586_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotFn___boxed), 5, 3);
lean_closure_set(v___x_5586_, 0, v_fn_5577_);
lean_closure_set(v___x_5586_, 1, v_fn_5579_);
lean_closure_set(v___x_5586_, 2, v___x_5585_);
if (v_isShared_5582_ == 0)
{
lean_ctor_set(v___x_5581_, 1, v___x_5586_);
lean_ctor_set(v___x_5581_, 0, v___x_5583_);
v___x_5588_ = v___x_5581_;
goto v_reusejp_5587_;
}
else
{
lean_object* v_reuseFailAlloc_5589_; 
v_reuseFailAlloc_5589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5589_, 0, v___x_5583_);
lean_ctor_set(v_reuseFailAlloc_5589_, 1, v___x_5586_);
v___x_5588_ = v_reuseFailAlloc_5589_;
goto v_reusejp_5587_;
}
v_reusejp_5587_:
{
return v___x_5588_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1(){
_start:
{
lean_object* v___x_5598_; lean_object* v___x_5599_; lean_object* v___x_5600_; 
v___x_5598_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1));
v___x_5599_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__2));
v___x_5600_ = l_Lean_addBuiltinDocString(v___x_5598_, v___x_5599_);
return v___x_5600_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___boxed(lean_object* v_a_5601_){
_start:
{
lean_object* v_res_5602_; 
v_res_5602_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1();
return v_res_5602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutInfo(lean_object* v_p_5603_){
_start:
{
lean_object* v_fn_5604_; lean_object* v___x_5606_; uint8_t v_isShared_5607_; uint8_t v_isSharedCheck_5612_; 
v_fn_5604_ = lean_ctor_get(v_p_5603_, 1);
v_isSharedCheck_5612_ = !lean_is_exclusive(v_p_5603_);
if (v_isSharedCheck_5612_ == 0)
{
lean_object* v_unused_5613_; 
v_unused_5613_ = lean_ctor_get(v_p_5603_, 0);
lean_dec(v_unused_5613_);
v___x_5606_ = v_p_5603_;
v_isShared_5607_ = v_isSharedCheck_5612_;
goto v_resetjp_5605_;
}
else
{
lean_inc(v_fn_5604_);
lean_dec(v_p_5603_);
v___x_5606_ = lean_box(0);
v_isShared_5607_ = v_isSharedCheck_5612_;
goto v_resetjp_5605_;
}
v_resetjp_5605_:
{
lean_object* v___x_5608_; lean_object* v___x_5610_; 
v___x_5608_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
if (v_isShared_5607_ == 0)
{
lean_ctor_set(v___x_5606_, 0, v___x_5608_);
v___x_5610_ = v___x_5606_;
goto v_reusejp_5609_;
}
else
{
lean_object* v_reuseFailAlloc_5611_; 
v_reuseFailAlloc_5611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5611_, 0, v___x_5608_);
lean_ctor_set(v_reuseFailAlloc_5611_, 1, v_fn_5604_);
v___x_5610_ = v_reuseFailAlloc_5611_;
goto v_reusejp_5609_;
}
v_reusejp_5609_:
{
return v___x_5610_;
}
}
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquotSplice___closed__2(void){
_start:
{
lean_object* v___x_5617_; lean_object* v___x_5618_; 
v___x_5617_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__1));
v___x_5618_ = l_Lean_Parser_symbol(v___x_5617_);
return v___x_5618_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquotSplice___closed__3(void){
_start:
{
lean_object* v___x_5619_; lean_object* v___x_5620_; 
v___x_5619_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__2));
v___x_5620_ = l_Lean_Parser_symbol(v___x_5619_);
return v___x_5620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquotSplice(lean_object* v_kind_5621_, lean_object* v_p_5622_, lean_object* v_suffix_5623_){
_start:
{
lean_object* v___x_5624_; lean_object* v_kind_5625_; lean_object* v___x_5626_; lean_object* v___x_5627_; lean_object* v___x_5628_; lean_object* v___x_5629_; lean_object* v___x_5630_; lean_object* v___x_5631_; lean_object* v___x_5632_; lean_object* v___x_5633_; lean_object* v___x_5634_; lean_object* v___x_5635_; lean_object* v___x_5636_; lean_object* v___x_5637_; lean_object* v___x_5638_; lean_object* v___x_5639_; lean_object* v___x_5640_; lean_object* v___x_5641_; 
v___x_5624_ = ((lean_object*)(l_Lean_Parser_mkAntiquotSplice___closed__1));
v_kind_5625_ = l_Lean_Name_append(v_kind_5621_, v___x_5624_);
v___x_5626_ = l_Lean_Parser_maxPrec;
v___x_5627_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__1, &l_Lean_Parser_mkAntiquot___closed__1_once, _init_l_Lean_Parser_mkAntiquot___closed__1);
v___x_5628_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__4, &l_Lean_Parser_mkAntiquot___closed__4_once, _init_l_Lean_Parser_mkAntiquot___closed__4);
v___x_5629_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__6, &l_Lean_Parser_mkAntiquot___closed__6_once, _init_l_Lean_Parser_mkAntiquot___closed__6);
v___x_5630_ = lean_obj_once(&l_Lean_Parser_mkAntiquotSplice___closed__2, &l_Lean_Parser_mkAntiquotSplice___closed__2_once, _init_l_Lean_Parser_mkAntiquotSplice___closed__2);
v___x_5631_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_5632_ = l_Lean_Parser_node(v___x_5631_, v_p_5622_);
v___x_5633_ = lean_obj_once(&l_Lean_Parser_mkAntiquotSplice___closed__3, &l_Lean_Parser_mkAntiquotSplice___closed__3_once, _init_l_Lean_Parser_mkAntiquotSplice___closed__3);
v___x_5634_ = l_Lean_Parser_andthen(v___x_5633_, v_suffix_5623_);
v___x_5635_ = l_Lean_Parser_andthen(v___x_5632_, v___x_5634_);
v___x_5636_ = l_Lean_Parser_andthen(v___x_5630_, v___x_5635_);
v___x_5637_ = l_Lean_Parser_andthen(v___x_5629_, v___x_5636_);
v___x_5638_ = l_Lean_Parser_andthen(v___x_5628_, v___x_5637_);
v___x_5639_ = l_Lean_Parser_andthen(v___x_5627_, v___x_5638_);
v___x_5640_ = l_Lean_Parser_atomic(v___x_5639_);
v___x_5641_ = l_Lean_Parser_leadingNode(v_kind_5625_, v___x_5626_, v___x_5640_);
return v___x_5641_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1(){
_start:
{
lean_object* v___x_5649_; lean_object* v___x_5650_; lean_object* v___x_5651_; 
v___x_5649_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1));
v___x_5650_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__2));
v___x_5651_ = l_Lean_addBuiltinDocString(v___x_5649_, v___x_5650_);
return v___x_5651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___boxed(lean_object* v_a_5652_){
_start:
{
lean_object* v_res_5653_; 
v_res_5653_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1();
return v_res_5653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn(lean_object* v_kind_5657_, lean_object* v_suffix_5658_, lean_object* v_c_5659_, lean_object* v_s_5660_){
_start:
{
lean_object* v_pos_5661_; lean_object* v_iniSz_5662_; lean_object* v_s_5663_; lean_object* v_stxStack_5664_; lean_object* v_errorMsg_5665_; lean_object* v___x_5666_; uint8_t v___x_5667_; 
v_pos_5661_ = lean_ctor_get(v_s_5660_, 2);
lean_inc(v_pos_5661_);
v_iniSz_5662_ = l_Lean_Parser_ParserState_stackSize(v_s_5660_);
v_s_5663_ = lean_apply_2(v_suffix_5658_, v_c_5659_, v_s_5660_);
v_stxStack_5664_ = lean_ctor_get(v_s_5663_, 0);
lean_inc_ref(v_stxStack_5664_);
v_errorMsg_5665_ = lean_ctor_get(v_s_5663_, 4);
lean_inc(v_errorMsg_5665_);
v___x_5666_ = lean_box(0);
v___x_5667_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5665_, v___x_5666_);
lean_dec(v_errorMsg_5665_);
if (v___x_5667_ == 0)
{
lean_object* v___x_5668_; 
lean_dec_ref(v_stxStack_5664_);
lean_dec(v_kind_5657_);
v___x_5668_ = l_Lean_Parser_ParserState_restore(v_s_5663_, v_iniSz_5662_, v_pos_5661_);
lean_dec(v_iniSz_5662_);
return v___x_5668_;
}
else
{
lean_object* v___x_5669_; lean_object* v___x_5670_; lean_object* v___x_5671_; lean_object* v___x_5672_; lean_object* v___x_5673_; lean_object* v___x_5674_; 
lean_dec(v_iniSz_5662_);
lean_dec(v_pos_5661_);
v___x_5669_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__1));
v___x_5670_ = l_Lean_Name_append(v_kind_5657_, v___x_5669_);
v___x_5671_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5664_);
lean_dec_ref(v_stxStack_5664_);
v___x_5672_ = lean_unsigned_to_nat(2u);
v___x_5673_ = lean_nat_sub(v___x_5671_, v___x_5672_);
lean_dec(v___x_5671_);
v___x_5674_ = l_Lean_Parser_ParserState_mkNode(v_s_5663_, v___x_5670_, v___x_5673_);
lean_dec(v___x_5673_);
return v___x_5674_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSuffixSplice___lam__0(lean_object* v_fn_5675_, lean_object* v_kind_5676_, lean_object* v_fn_5677_, lean_object* v_c_5678_, lean_object* v_s_5679_){
_start:
{
lean_object* v_s_5680_; lean_object* v_stxStack_5681_; lean_object* v_errorMsg_5682_; lean_object* v___x_5683_; uint8_t v___x_5684_; 
lean_inc_ref(v_c_5678_);
v_s_5680_ = lean_apply_2(v_fn_5675_, v_c_5678_, v_s_5679_);
v_stxStack_5681_ = lean_ctor_get(v_s_5680_, 0);
lean_inc_ref(v_stxStack_5681_);
v_errorMsg_5682_ = lean_ctor_get(v_s_5680_, 4);
lean_inc(v_errorMsg_5682_);
v___x_5683_ = lean_box(0);
v___x_5684_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5682_, v___x_5683_);
lean_dec(v_errorMsg_5682_);
if (v___x_5684_ == 0)
{
lean_dec_ref(v_stxStack_5681_);
lean_dec_ref(v_c_5678_);
lean_dec_ref(v_fn_5677_);
lean_dec(v_kind_5676_);
return v_s_5680_;
}
else
{
lean_object* v___x_5685_; uint8_t v___x_5686_; 
v___x_5685_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5681_);
lean_dec_ref(v_stxStack_5681_);
v___x_5686_ = l_Lean_Syntax_isAntiquots(v___x_5685_);
if (v___x_5686_ == 0)
{
lean_dec_ref(v_c_5678_);
lean_dec_ref(v_fn_5677_);
lean_dec(v_kind_5676_);
return v_s_5680_;
}
else
{
lean_object* v___x_5687_; 
v___x_5687_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn(v_kind_5676_, v_fn_5677_, v_c_5678_, v_s_5680_);
return v___x_5687_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSuffixSplice(lean_object* v_kind_5688_, lean_object* v_p_5689_, lean_object* v_suffix_5690_){
_start:
{
lean_object* v_info_5691_; lean_object* v_fn_5692_; lean_object* v_info_5693_; lean_object* v_fn_5694_; lean_object* v___x_5696_; uint8_t v_isShared_5697_; uint8_t v_isSharedCheck_5703_; 
v_info_5691_ = lean_ctor_get(v_p_5689_, 0);
lean_inc_ref(v_info_5691_);
v_fn_5692_ = lean_ctor_get(v_p_5689_, 1);
lean_inc_ref(v_fn_5692_);
lean_dec_ref(v_p_5689_);
v_info_5693_ = lean_ctor_get(v_suffix_5690_, 0);
v_fn_5694_ = lean_ctor_get(v_suffix_5690_, 1);
v_isSharedCheck_5703_ = !lean_is_exclusive(v_suffix_5690_);
if (v_isSharedCheck_5703_ == 0)
{
v___x_5696_ = v_suffix_5690_;
v_isShared_5697_ = v_isSharedCheck_5703_;
goto v_resetjp_5695_;
}
else
{
lean_inc(v_fn_5694_);
lean_inc(v_info_5693_);
lean_dec(v_suffix_5690_);
v___x_5696_ = lean_box(0);
v_isShared_5697_ = v_isSharedCheck_5703_;
goto v_resetjp_5695_;
}
v_resetjp_5695_:
{
lean_object* v___f_5698_; lean_object* v___x_5699_; lean_object* v___x_5701_; 
v___f_5698_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotSuffixSplice___lam__0), 5, 3);
lean_closure_set(v___f_5698_, 0, v_fn_5692_);
lean_closure_set(v___f_5698_, 1, v_kind_5688_);
lean_closure_set(v___f_5698_, 2, v_fn_5694_);
v___x_5699_ = l_Lean_Parser_andthenInfo(v_info_5691_, v_info_5693_);
if (v_isShared_5697_ == 0)
{
lean_ctor_set(v___x_5696_, 1, v___f_5698_);
lean_ctor_set(v___x_5696_, 0, v___x_5699_);
v___x_5701_ = v___x_5696_;
goto v_reusejp_5700_;
}
else
{
lean_object* v_reuseFailAlloc_5702_; 
v_reuseFailAlloc_5702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5702_, 0, v___x_5699_);
lean_ctor_set(v_reuseFailAlloc_5702_, 1, v___f_5698_);
v___x_5701_ = v_reuseFailAlloc_5702_;
goto v_reusejp_5700_;
}
v_reusejp_5700_:
{
return v___x_5701_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1(){
_start:
{
lean_object* v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; 
v___x_5711_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1));
v___x_5712_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__2));
v___x_5713_ = l_Lean_addBuiltinDocString(v___x_5711_, v___x_5712_);
return v___x_5713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___boxed(lean_object* v_a_5714_){
_start:
{
lean_object* v_res_5715_; 
v_res_5715_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1();
return v_res_5715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSpliceAndSuffix(lean_object* v_kind_5716_, lean_object* v_p_5717_, lean_object* v_suffix_5718_){
_start:
{
lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5721_; lean_object* v___x_5722_; 
lean_inc_ref(v_p_5717_);
v___x_5719_ = l_Lean_Parser_withoutInfo(v_p_5717_);
lean_inc_ref(v_suffix_5718_);
lean_inc(v_kind_5716_);
v___x_5720_ = l_Lean_Parser_mkAntiquotSplice(v_kind_5716_, v___x_5719_, v_suffix_5718_);
v___x_5721_ = l_Lean_Parser_withAntiquotSuffixSplice(v_kind_5716_, v_p_5717_, v_suffix_5718_);
v___x_5722_ = l_Lean_Parser_withAntiquot(v___x_5720_, v___x_5721_);
return v___x_5722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeWithAntiquot(lean_object* v_name_5723_, lean_object* v_kind_5724_, lean_object* v_p_5725_, uint8_t v_anonymous_5726_){
_start:
{
uint8_t v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; 
v___x_5727_ = 0;
lean_inc(v_kind_5724_);
v___x_5728_ = l_Lean_Parser_mkAntiquot(v_name_5723_, v_kind_5724_, v_anonymous_5726_, v___x_5727_);
v___x_5729_ = l_Lean_Parser_node(v_kind_5724_, v_p_5725_);
v___x_5730_ = l_Lean_Parser_withAntiquot(v___x_5728_, v___x_5729_);
return v___x_5730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeWithAntiquot___boxed(lean_object* v_name_5731_, lean_object* v_kind_5732_, lean_object* v_p_5733_, lean_object* v_anonymous_5734_){
_start:
{
uint8_t v_anonymous_boxed_5735_; lean_object* v_res_5736_; 
v_anonymous_boxed_5735_ = lean_unbox(v_anonymous_5734_);
v_res_5736_ = l_Lean_Parser_nodeWithAntiquot(v_name_5731_, v_kind_5732_, v_p_5733_, v_anonymous_boxed_5735_);
return v_res_5736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByElemParser(lean_object* v_p_5741_, lean_object* v_sep_5742_){
_start:
{
lean_object* v___x_5743_; lean_object* v___x_5744_; lean_object* v___x_5745_; lean_object* v___x_5746_; lean_object* v_str_5747_; lean_object* v_startInclusive_5748_; lean_object* v_endExclusive_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; 
v___x_5743_ = lean_unsigned_to_nat(0u);
v___x_5744_ = lean_string_utf8_byte_size(v_sep_5742_);
v___x_5745_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5745_, 0, v_sep_5742_);
lean_ctor_set(v___x_5745_, 1, v___x_5743_);
lean_ctor_set(v___x_5745_, 2, v___x_5744_);
v___x_5746_ = l_String_Slice_trimAscii(v___x_5745_);
v_str_5747_ = lean_ctor_get(v___x_5746_, 0);
lean_inc_ref(v_str_5747_);
v_startInclusive_5748_ = lean_ctor_get(v___x_5746_, 1);
lean_inc(v_startInclusive_5748_);
v_endExclusive_5749_ = lean_ctor_get(v___x_5746_, 2);
lean_inc(v_endExclusive_5749_);
lean_dec_ref(v___x_5746_);
v___x_5750_ = ((lean_object*)(l_Lean_Parser_sepByElemParser___closed__1));
v___x_5751_ = lean_string_utf8_extract_fast(v_str_5747_, v_startInclusive_5748_, v_endExclusive_5749_);
lean_dec(v_endExclusive_5749_);
lean_dec(v_startInclusive_5748_);
lean_dec_ref(v_str_5747_);
v___x_5752_ = ((lean_object*)(l_Lean_Parser_sepByElemParser___closed__2));
v___x_5753_ = lean_string_append(v___x_5751_, v___x_5752_);
v___x_5754_ = l_Lean_Parser_symbol(v___x_5753_);
v___x_5755_ = l_Lean_Parser_withAntiquotSpliceAndSuffix(v___x_5750_, v_p_5741_, v___x_5754_);
return v___x_5755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy(lean_object* v_p_5756_, lean_object* v_sep_5757_, lean_object* v_psep_5758_, uint8_t v_allowTrailingSep_5759_){
_start:
{
lean_object* v___x_5760_; lean_object* v___x_5761_; 
v___x_5760_ = l_Lean_Parser_sepByElemParser(v_p_5756_, v_sep_5757_);
v___x_5761_ = l_Lean_Parser_sepByNoAntiquot(v___x_5760_, v_psep_5758_, v_allowTrailingSep_5759_);
return v___x_5761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy___boxed(lean_object* v_p_5762_, lean_object* v_sep_5763_, lean_object* v_psep_5764_, lean_object* v_allowTrailingSep_5765_){
_start:
{
uint8_t v_allowTrailingSep_boxed_5766_; lean_object* v_res_5767_; 
v_allowTrailingSep_boxed_5766_ = lean_unbox(v_allowTrailingSep_5765_);
v_res_5767_ = l_Lean_Parser_sepBy(v_p_5762_, v_sep_5763_, v_psep_5764_, v_allowTrailingSep_boxed_5766_);
return v_res_5767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1(lean_object* v_p_5768_, lean_object* v_sep_5769_, lean_object* v_psep_5770_, uint8_t v_allowTrailingSep_5771_){
_start:
{
lean_object* v___x_5772_; lean_object* v___x_5773_; 
v___x_5772_ = l_Lean_Parser_sepByElemParser(v_p_5768_, v_sep_5769_);
v___x_5773_ = l_Lean_Parser_sepBy1NoAntiquot(v___x_5772_, v_psep_5770_, v_allowTrailingSep_5771_);
return v___x_5773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1___boxed(lean_object* v_p_5774_, lean_object* v_sep_5775_, lean_object* v_psep_5776_, lean_object* v_allowTrailingSep_5777_){
_start:
{
uint8_t v_allowTrailingSep_boxed_5778_; lean_object* v_res_5779_; 
v_allowTrailingSep_boxed_5778_ = lean_unbox(v_allowTrailingSep_5777_);
v_res_5779_ = l_Lean_Parser_sepBy1(v_p_5774_, v_sep_5775_, v_psep_5776_, v_allowTrailingSep_boxed_5778_);
return v_res_5779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(lean_object* v_s_5780_, lean_object* v_iniSz_5781_){
_start:
{
lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; uint8_t v___x_5785_; 
v___x_5782_ = l_Lean_Parser_ParserState_stackSize(v_s_5780_);
v___x_5783_ = lean_unsigned_to_nat(1u);
v___x_5784_ = lean_nat_add(v_iniSz_5781_, v___x_5783_);
v___x_5785_ = lean_nat_dec_eq(v___x_5782_, v___x_5784_);
lean_dec(v___x_5784_);
lean_dec(v___x_5782_);
if (v___x_5785_ == 0)
{
lean_object* v___x_5786_; lean_object* v___x_5787_; 
v___x_5786_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_5787_ = l_Lean_Parser_ParserState_mkNode(v_s_5780_, v___x_5786_, v_iniSz_5781_);
return v___x_5787_;
}
else
{
return v_s_5780_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult___boxed(lean_object* v_s_5788_, lean_object* v_iniSz_5789_){
_start:
{
lean_object* v_res_5790_; 
v_res_5790_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(v_s_5788_, v_iniSz_5789_);
lean_dec(v_iniSz_5789_);
return v_res_5790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParserAux(lean_object* v_kind_5791_, lean_object* v_tables_5792_, uint8_t v_behavior_5793_, lean_object* v_c_5794_, lean_object* v_s_5795_){
_start:
{
lean_object* v_leadingTable_5796_; lean_object* v_leadingParsers_5797_; lean_object* v_iniSz_5798_; lean_object* v___x_5799_; lean_object* v_fst_5800_; lean_object* v_snd_5801_; lean_object* v___x_5803_; uint8_t v_isShared_5804_; uint8_t v_isSharedCheck_5822_; 
v_leadingTable_5796_ = lean_ctor_get(v_tables_5792_, 0);
lean_inc(v_leadingTable_5796_);
v_leadingParsers_5797_ = lean_ctor_get(v_tables_5792_, 1);
lean_inc(v_leadingParsers_5797_);
lean_dec_ref(v_tables_5792_);
v_iniSz_5798_ = l_Lean_Parser_ParserState_stackSize(v_s_5795_);
lean_inc_ref(v_c_5794_);
v___x_5799_ = l_Lean_Parser_indexed___redArg(v_leadingTable_5796_, v_c_5794_, v_s_5795_, v_behavior_5793_);
lean_dec(v_leadingTable_5796_);
v_fst_5800_ = lean_ctor_get(v___x_5799_, 0);
v_snd_5801_ = lean_ctor_get(v___x_5799_, 1);
v_isSharedCheck_5822_ = !lean_is_exclusive(v___x_5799_);
if (v_isSharedCheck_5822_ == 0)
{
v___x_5803_ = v___x_5799_;
v_isShared_5804_ = v_isSharedCheck_5822_;
goto v_resetjp_5802_;
}
else
{
lean_inc(v_snd_5801_);
lean_inc(v_fst_5800_);
lean_dec(v___x_5799_);
v___x_5803_ = lean_box(0);
v_isShared_5804_ = v_isSharedCheck_5822_;
goto v_resetjp_5802_;
}
v_resetjp_5802_:
{
lean_object* v_errorMsg_5805_; lean_object* v___x_5806_; uint8_t v___x_5807_; 
v_errorMsg_5805_ = lean_ctor_get(v_fst_5800_, 4);
v___x_5806_ = lean_box(0);
v___x_5807_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5805_, v___x_5806_);
if (v___x_5807_ == 0)
{
lean_del_object(v___x_5803_);
lean_dec(v_snd_5801_);
lean_dec(v_iniSz_5798_);
lean_dec(v_leadingParsers_5797_);
lean_dec_ref(v_c_5794_);
lean_dec(v_kind_5791_);
return v_fst_5800_;
}
else
{
lean_object* v_ps_5808_; uint8_t v___x_5809_; 
v_ps_5808_ = l_List_appendTR___redArg(v_leadingParsers_5797_, v_snd_5801_);
v___x_5809_ = l_List_isEmpty___redArg(v_ps_5808_);
if (v___x_5809_ == 0)
{
lean_object* v_s_5810_; lean_object* v___x_5811_; 
lean_del_object(v___x_5803_);
lean_dec(v_kind_5791_);
v_s_5810_ = l_Lean_Parser_longestMatchFn(v___x_5806_, v_ps_5808_, v_c_5794_, v_fst_5800_);
v___x_5811_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(v_s_5810_, v_iniSz_5798_);
lean_dec(v_iniSz_5798_);
return v___x_5811_;
}
else
{
lean_object* v___x_5812_; lean_object* v___x_5813_; lean_object* v___x_5815_; 
lean_dec(v_ps_5808_);
lean_dec(v_iniSz_5798_);
v___x_5812_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_5791_, v___x_5809_);
v___x_5813_ = lean_box(0);
lean_inc_ref(v___x_5812_);
if (v_isShared_5804_ == 0)
{
lean_ctor_set_tag(v___x_5803_, 1);
lean_ctor_set(v___x_5803_, 1, v___x_5813_);
lean_ctor_set(v___x_5803_, 0, v___x_5812_);
v___x_5815_ = v___x_5803_;
goto v_reusejp_5814_;
}
else
{
lean_object* v_reuseFailAlloc_5821_; 
v_reuseFailAlloc_5821_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5821_, 0, v___x_5812_);
lean_ctor_set(v_reuseFailAlloc_5821_, 1, v___x_5813_);
v___x_5815_ = v_reuseFailAlloc_5821_;
goto v_reusejp_5814_;
}
v_reusejp_5814_:
{
lean_object* v_s_5816_; lean_object* v_errorMsg_5817_; uint8_t v___x_5818_; 
v_s_5816_ = l_Lean_Parser_tokenFn(v___x_5815_, v_c_5794_, v_fst_5800_);
v_errorMsg_5817_ = lean_ctor_get(v_s_5816_, 4);
v___x_5818_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5817_, v___x_5806_);
if (v___x_5818_ == 0)
{
lean_dec_ref(v___x_5812_);
return v_s_5816_;
}
else
{
lean_object* v___x_5819_; lean_object* v___x_5820_; 
v___x_5819_ = lean_unsigned_to_nat(0u);
v___x_5820_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_5816_, v___x_5812_, v___x_5819_);
return v___x_5820_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParserAux___boxed(lean_object* v_kind_5823_, lean_object* v_tables_5824_, lean_object* v_behavior_5825_, lean_object* v_c_5826_, lean_object* v_s_5827_){
_start:
{
uint8_t v_behavior_boxed_5828_; lean_object* v_res_5829_; 
v_behavior_boxed_5828_ = lean_unbox(v_behavior_5825_);
v_res_5829_ = l_Lean_Parser_leadingParserAux(v_kind_5823_, v_tables_5824_, v_behavior_boxed_5828_, v_c_5826_, v_s_5827_);
return v_res_5829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParser(lean_object* v_kind_5830_, lean_object* v_tables_5831_, uint8_t v_behavior_5832_, lean_object* v_antiquotParser_5833_, lean_object* v_a_5834_, lean_object* v_a_5835_){
_start:
{
lean_object* v___x_5836_; lean_object* v___x_5837_; uint8_t v___x_5838_; lean_object* v___x_5839_; 
v___x_5836_ = lean_box(v_behavior_5832_);
v___x_5837_ = lean_alloc_closure((void*)(l_Lean_Parser_leadingParserAux___boxed), 5, 3);
lean_closure_set(v___x_5837_, 0, v_kind_5830_);
lean_closure_set(v___x_5837_, 1, v_tables_5831_);
lean_closure_set(v___x_5837_, 2, v___x_5836_);
v___x_5838_ = 0;
v___x_5839_ = l_Lean_Parser_withAntiquotFn(v_antiquotParser_5833_, v___x_5837_, v___x_5838_, v_a_5834_, v_a_5835_);
return v___x_5839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParser___boxed(lean_object* v_kind_5840_, lean_object* v_tables_5841_, lean_object* v_behavior_5842_, lean_object* v_antiquotParser_5843_, lean_object* v_a_5844_, lean_object* v_a_5845_){
_start:
{
uint8_t v_behavior_boxed_5846_; lean_object* v_res_5847_; 
v_behavior_boxed_5846_ = lean_unbox(v_behavior_5842_);
v_res_5847_ = l_Lean_Parser_leadingParser(v_kind_5840_, v_tables_5841_, v_behavior_boxed_5846_, v_antiquotParser_5843_, v_a_5844_, v_a_5845_);
return v_res_5847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingLoopStep(lean_object* v_tables_5848_, lean_object* v_left_5849_, lean_object* v_ps_5850_, lean_object* v_c_5851_, lean_object* v_s_5852_){
_start:
{
lean_object* v_trailingParsers_5853_; lean_object* v___x_5854_; lean_object* v___x_5855_; lean_object* v___x_5856_; 
v_trailingParsers_5853_ = lean_ctor_get(v_tables_5848_, 3);
lean_inc(v_trailingParsers_5853_);
lean_dec_ref(v_tables_5848_);
v___x_5854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5854_, 0, v_left_5849_);
v___x_5855_ = l_List_appendTR___redArg(v_ps_5850_, v_trailingParsers_5853_);
v___x_5856_ = l_Lean_Parser_longestMatchFn(v___x_5854_, v___x_5855_, v_c_5851_, v_s_5852_);
return v___x_5856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingLoop(lean_object* v_tables_5857_, lean_object* v_c_5858_, lean_object* v_s_5859_){
_start:
{
lean_object* v_pos_5860_; lean_object* v_trailingTable_5861_; lean_object* v_trailingParsers_5862_; lean_object* v_iniSz_5863_; uint8_t v___x_5864_; lean_object* v___x_5865_; lean_object* v_fst_5866_; lean_object* v_snd_5867_; lean_object* v_stxStack_5868_; lean_object* v_errorMsg_5869_; lean_object* v___x_5884_; uint8_t v___x_5885_; 
v_pos_5860_ = lean_ctor_get(v_s_5859_, 2);
lean_inc(v_pos_5860_);
v_trailingTable_5861_ = lean_ctor_get(v_tables_5857_, 2);
v_trailingParsers_5862_ = lean_ctor_get(v_tables_5857_, 3);
v_iniSz_5863_ = l_Lean_Parser_ParserState_stackSize(v_s_5859_);
v___x_5864_ = 0;
lean_inc_ref(v_c_5858_);
v___x_5865_ = l_Lean_Parser_indexed___redArg(v_trailingTable_5861_, v_c_5858_, v_s_5859_, v___x_5864_);
v_fst_5866_ = lean_ctor_get(v___x_5865_, 0);
lean_inc(v_fst_5866_);
v_snd_5867_ = lean_ctor_get(v___x_5865_, 1);
lean_inc(v_snd_5867_);
lean_dec_ref(v___x_5865_);
v_stxStack_5868_ = lean_ctor_get(v_fst_5866_, 0);
v_errorMsg_5869_ = lean_ctor_get(v_fst_5866_, 4);
v___x_5884_ = lean_box(0);
v___x_5885_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5869_, v___x_5884_);
if (v___x_5885_ == 0)
{
lean_object* v___x_5886_; 
lean_dec(v_snd_5867_);
lean_dec_ref(v_c_5858_);
lean_dec_ref(v_tables_5857_);
v___x_5886_ = l_Lean_Parser_ParserState_restore(v_fst_5866_, v_iniSz_5863_, v_pos_5860_);
lean_dec(v_iniSz_5863_);
return v___x_5886_;
}
else
{
uint8_t v___x_5887_; 
v___x_5887_ = l_List_isEmpty___redArg(v_snd_5867_);
if (v___x_5887_ == 0)
{
goto v___jp_5870_;
}
else
{
uint8_t v___x_5888_; 
v___x_5888_ = l_List_isEmpty___redArg(v_trailingParsers_5862_);
if (v___x_5888_ == 0)
{
goto v___jp_5870_;
}
else
{
lean_dec(v_snd_5867_);
lean_dec(v_iniSz_5863_);
lean_dec(v_pos_5860_);
lean_dec_ref(v_c_5858_);
lean_dec_ref(v_tables_5857_);
return v_fst_5866_;
}
}
}
v___jp_5870_:
{
lean_object* v_left_5871_; lean_object* v_s_5872_; lean_object* v_s_5873_; lean_object* v_pos_5874_; lean_object* v_errorMsg_5875_; lean_object* v___x_5876_; uint8_t v___x_5877_; 
v_left_5871_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5868_);
v_s_5872_ = l_Lean_Parser_ParserState_popSyntax(v_fst_5866_);
lean_inc_ref(v_c_5858_);
lean_inc(v_left_5871_);
lean_inc_ref(v_tables_5857_);
v_s_5873_ = l_Lean_Parser_trailingLoopStep(v_tables_5857_, v_left_5871_, v_snd_5867_, v_c_5858_, v_s_5872_);
v_pos_5874_ = lean_ctor_get(v_s_5873_, 2);
v_errorMsg_5875_ = lean_ctor_get(v_s_5873_, 4);
v___x_5876_ = lean_box(0);
v___x_5877_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5875_, v___x_5876_);
if (v___x_5877_ == 0)
{
uint8_t v_decide_5878_; 
lean_dec_ref(v_c_5858_);
lean_dec_ref(v_tables_5857_);
v_decide_5878_ = lean_nat_dec_eq(v_pos_5874_, v_pos_5860_);
if (v_decide_5878_ == 0)
{
lean_dec(v_left_5871_);
lean_dec(v_iniSz_5863_);
lean_dec(v_pos_5860_);
return v_s_5873_;
}
else
{
lean_object* v___x_5879_; lean_object* v___x_5880_; lean_object* v___x_5881_; lean_object* v___x_5882_; 
v___x_5879_ = lean_unsigned_to_nat(1u);
v___x_5880_ = lean_nat_sub(v_iniSz_5863_, v___x_5879_);
lean_dec(v_iniSz_5863_);
v___x_5881_ = l_Lean_Parser_ParserState_restore(v_s_5873_, v___x_5880_, v_pos_5860_);
lean_dec(v___x_5880_);
v___x_5882_ = l_Lean_Parser_ParserState_pushSyntax(v___x_5881_, v_left_5871_);
return v___x_5882_;
}
}
else
{
lean_dec(v_left_5871_);
lean_dec(v_iniSz_5863_);
lean_dec(v_pos_5860_);
v_s_5859_ = v_s_5873_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_prattParser(lean_object* v_kind_5889_, lean_object* v_tables_5890_, uint8_t v_behavior_5891_, lean_object* v_antiquotParser_5892_, lean_object* v_c_5893_, lean_object* v_s_5894_){
_start:
{
lean_object* v_s_5895_; lean_object* v_errorMsg_5896_; lean_object* v___x_5897_; uint8_t v___x_5898_; 
lean_inc_ref(v_c_5893_);
lean_inc_ref(v_tables_5890_);
v_s_5895_ = l_Lean_Parser_leadingParser(v_kind_5889_, v_tables_5890_, v_behavior_5891_, v_antiquotParser_5892_, v_c_5893_, v_s_5894_);
v_errorMsg_5896_ = lean_ctor_get(v_s_5895_, 4);
v___x_5897_ = lean_box(0);
v___x_5898_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5896_, v___x_5897_);
if (v___x_5898_ == 0)
{
lean_dec_ref(v_c_5893_);
lean_dec_ref(v_tables_5890_);
return v_s_5895_;
}
else
{
lean_object* v___x_5899_; 
v___x_5899_ = l_Lean_Parser_trailingLoop(v_tables_5890_, v_c_5893_, v_s_5895_);
return v___x_5899_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_prattParser___boxed(lean_object* v_kind_5900_, lean_object* v_tables_5901_, lean_object* v_behavior_5902_, lean_object* v_antiquotParser_5903_, lean_object* v_c_5904_, lean_object* v_s_5905_){
_start:
{
uint8_t v_behavior_boxed_5906_; lean_object* v_res_5907_; 
v_behavior_boxed_5906_ = lean_unbox(v_behavior_5902_);
v_res_5907_ = l_Lean_Parser_prattParser(v_kind_5900_, v_tables_5901_, v_behavior_boxed_5906_, v_antiquotParser_5903_, v_c_5904_, v_s_5905_);
return v_res_5907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_fieldIdxFn(lean_object* v_c_5912_, lean_object* v_s_5913_){
_start:
{
lean_object* v_toInputContext_5914_; lean_object* v_pos_5915_; lean_object* v_inputString_5916_; lean_object* v_initStackSz_5917_; uint32_t v_curr_5922_; uint32_t v___x_5923_; uint8_t v___x_5924_; 
v_toInputContext_5914_ = lean_ctor_get(v_c_5912_, 0);
v_pos_5915_ = lean_ctor_get(v_s_5913_, 2);
lean_inc(v_pos_5915_);
v_inputString_5916_ = lean_ctor_get(v_toInputContext_5914_, 0);
v_initStackSz_5917_ = l_Lean_Parser_ParserState_stackSize(v_s_5913_);
v_curr_5922_ = lean_string_utf8_get(v_inputString_5916_, v_pos_5915_);
v___x_5923_ = 48;
v___x_5924_ = lean_uint32_dec_le(v___x_5923_, v_curr_5922_);
if (v___x_5924_ == 0)
{
lean_dec_ref(v_c_5912_);
goto v___jp_5918_;
}
else
{
uint32_t v___x_5925_; uint8_t v___x_5926_; 
v___x_5925_ = 57;
v___x_5926_ = lean_uint32_dec_le(v_curr_5922_, v___x_5925_);
if (v___x_5926_ == 0)
{
lean_dec_ref(v_c_5912_);
goto v___jp_5918_;
}
else
{
uint8_t v___x_5927_; 
v___x_5927_ = lean_uint32_dec_eq(v_curr_5922_, v___x_5923_);
if (v___x_5927_ == 0)
{
lean_object* v___f_5928_; lean_object* v_s_5929_; lean_object* v___x_5930_; lean_object* v___x_5931_; 
lean_dec(v_initStackSz_5917_);
v___f_5928_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v_s_5929_ = l_Lean_Parser_takeWhileFn(v___f_5928_, v_c_5912_, v_s_5913_);
v___x_5930_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__2));
v___x_5931_ = l_Lean_Parser_mkNodeToken(v___x_5930_, v_pos_5915_, v___x_5926_, v_c_5912_, v_s_5929_);
return v___x_5931_;
}
else
{
lean_dec_ref(v_c_5912_);
goto v___jp_5918_;
}
}
}
v___jp_5918_:
{
lean_object* v___x_5919_; lean_object* v___x_5920_; lean_object* v___x_5921_; 
v___x_5919_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__0));
v___x_5920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5920_, 0, v_initStackSz_5917_);
v___x_5921_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_5913_, v___x_5919_, v_pos_5915_, v___x_5920_);
lean_dec_ref_known(v___x_5920_, 1);
return v___x_5921_;
}
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__0(void){
_start:
{
uint8_t v___x_5932_; uint8_t v___x_5933_; lean_object* v___x_5934_; lean_object* v___x_5935_; lean_object* v___x_5936_; 
v___x_5932_ = 0;
v___x_5933_ = 1;
v___x_5934_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__2));
v___x_5935_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__1));
v___x_5936_ = l_Lean_Parser_mkAntiquot(v___x_5935_, v___x_5934_, v___x_5933_, v___x_5932_);
return v___x_5936_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__1(void){
_start:
{
lean_object* v___x_5937_; lean_object* v___x_5938_; 
v___x_5937_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__1));
v___x_5938_ = l_Lean_Parser_mkAtomicInfo(v___x_5937_);
return v___x_5938_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__2(void){
_start:
{
lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; 
v___x_5939_ = lean_alloc_closure((void*)(l_Lean_Parser_fieldIdxFn), 2, 0);
v___x_5940_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__1, &l_Lean_Parser_fieldIdx___closed__1_once, _init_l_Lean_Parser_fieldIdx___closed__1);
v___x_5941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5941_, 0, v___x_5940_);
lean_ctor_set(v___x_5941_, 1, v___x_5939_);
return v___x_5941_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__3(void){
_start:
{
lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; 
v___x_5942_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__2, &l_Lean_Parser_fieldIdx___closed__2_once, _init_l_Lean_Parser_fieldIdx___closed__2);
v___x_5943_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__0, &l_Lean_Parser_fieldIdx___closed__0_once, _init_l_Lean_Parser_fieldIdx___closed__0);
v___x_5944_ = l_Lean_Parser_withAntiquot(v___x_5943_, v___x_5942_);
return v___x_5944_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx(void){
_start:
{
lean_object* v___x_5945_; 
v___x_5945_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__3, &l_Lean_Parser_fieldIdx___closed__3_once, _init_l_Lean_Parser_fieldIdx___closed__3);
return v___x_5945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_skip___lam__0(lean_object* v_x_5946_, lean_object* v_s_5947_){
_start:
{
lean_inc_ref(v_s_5947_);
return v_s_5947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_skip___lam__0___boxed(lean_object* v_x_5948_, lean_object* v_s_5949_){
_start:
{
lean_object* v_res_5950_; 
v_res_5950_ = l_Lean_Parser_skip___lam__0(v_x_5948_, v_s_5949_);
lean_dec_ref(v_s_5949_);
lean_dec_ref(v_x_5948_);
return v_res_5950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___redArg(lean_object* v_inst_5956_, lean_object* v_s_5957_, lean_object* v_f_5958_, lean_object* v_b_5959_){
_start:
{
lean_object* v_toApplicative_5960_; lean_object* v_toPure_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; uint8_t v___x_5965_; 
v_toApplicative_5960_ = lean_ctor_get(v_inst_5956_, 0);
v_toPure_5961_ = lean_ctor_get(v_toApplicative_5960_, 1);
v___x_5962_ = l_Lean_Syntax_getArgs(v_s_5957_);
v___x_5963_ = lean_unsigned_to_nat(0u);
v___x_5964_ = lean_array_get_size(v___x_5962_);
v___x_5965_ = lean_nat_dec_lt(v___x_5963_, v___x_5964_);
if (v___x_5965_ == 0)
{
lean_object* v___x_5966_; 
lean_inc(v_toPure_5961_);
lean_dec_ref(v___x_5962_);
lean_dec(v_f_5958_);
lean_dec_ref(v_inst_5956_);
v___x_5966_ = lean_apply_2(v_toPure_5961_, lean_box(0), v_b_5959_);
return v___x_5966_;
}
else
{
lean_object* v___x_5967_; size_t v___x_5968_; size_t v___x_5969_; lean_object* v___x_5970_; 
v___x_5967_ = lean_alloc_closure((void*)(l_flip), 6, 4);
lean_closure_set(v___x_5967_, 0, lean_box(0));
lean_closure_set(v___x_5967_, 1, lean_box(0));
lean_closure_set(v___x_5967_, 2, lean_box(0));
lean_closure_set(v___x_5967_, 3, v_f_5958_);
v___x_5968_ = ((size_t)0ULL);
v___x_5969_ = lean_usize_of_nat(v___x_5964_);
v___x_5970_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_5956_, v___x_5967_, v___x_5962_, v___x_5968_, v___x_5969_, v_b_5959_);
return v___x_5970_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___redArg___boxed(lean_object* v_inst_5971_, lean_object* v_s_5972_, lean_object* v_f_5973_, lean_object* v_b_5974_){
_start:
{
lean_object* v_res_5975_; 
v_res_5975_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_5971_, v_s_5972_, v_f_5973_, v_b_5974_);
lean_dec(v_s_5972_);
return v_res_5975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM(lean_object* v_m_5976_, lean_object* v_inst_5977_, lean_object* v_00_u03b2_5978_, lean_object* v_s_5979_, lean_object* v_f_5980_, lean_object* v_b_5981_){
_start:
{
lean_object* v___x_5982_; 
v___x_5982_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_5977_, v_s_5979_, v_f_5980_, v_b_5981_);
return v___x_5982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___boxed(lean_object* v_m_5983_, lean_object* v_inst_5984_, lean_object* v_00_u03b2_5985_, lean_object* v_s_5986_, lean_object* v_f_5987_, lean_object* v_b_5988_){
_start:
{
lean_object* v_res_5989_; 
v_res_5989_ = l_Lean_Syntax_foldArgsM(v_m_5983_, v_inst_5984_, v_00_u03b2_5985_, v_s_5986_, v_f_5987_, v_b_5988_);
lean_dec(v_s_5986_);
return v_res_5989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg___lam__0(lean_object* v_f_5990_, lean_object* v_x1_5991_, lean_object* v_x2_5992_){
_start:
{
lean_object* v___x_5993_; 
v___x_5993_ = lean_apply_2(v_f_5990_, v_x1_5991_, v_x2_5992_);
return v___x_5993_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(lean_object* v_f_5994_, lean_object* v_as_5995_, size_t v_i_5996_, size_t v_stop_5997_, lean_object* v_b_5998_){
_start:
{
uint8_t v___x_5999_; 
v___x_5999_ = lean_usize_dec_eq(v_i_5996_, v_stop_5997_);
if (v___x_5999_ == 0)
{
lean_object* v___x_6000_; lean_object* v___x_6001_; size_t v___x_6002_; size_t v___x_6003_; 
v___x_6000_ = lean_array_uget_borrowed(v_as_5995_, v_i_5996_);
lean_inc(v_f_5994_);
lean_inc(v___x_6000_);
v___x_6001_ = lean_apply_2(v_f_5994_, v___x_6000_, v_b_5998_);
v___x_6002_ = ((size_t)1ULL);
v___x_6003_ = lean_usize_add(v_i_5996_, v___x_6002_);
v_i_5996_ = v___x_6003_;
v_b_5998_ = v___x_6001_;
goto _start;
}
else
{
lean_dec(v_f_5994_);
return v_b_5998_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg___boxed(lean_object* v_f_6005_, lean_object* v_as_6006_, lean_object* v_i_6007_, lean_object* v_stop_6008_, lean_object* v_b_6009_){
_start:
{
size_t v_i_boxed_6010_; size_t v_stop_boxed_6011_; lean_object* v_res_6012_; 
v_i_boxed_6010_ = lean_unbox_usize(v_i_6007_);
lean_dec(v_i_6007_);
v_stop_boxed_6011_ = lean_unbox_usize(v_stop_6008_);
lean_dec(v_stop_6008_);
v_res_6012_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6005_, v_as_6006_, v_i_boxed_6010_, v_stop_boxed_6011_, v_b_6009_);
lean_dec_ref(v_as_6006_);
return v_res_6012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(lean_object* v_s_6013_, lean_object* v_f_6014_, lean_object* v_b_6015_){
_start:
{
lean_object* v___x_6016_; lean_object* v___x_6017_; lean_object* v___x_6018_; uint8_t v___x_6019_; 
v___x_6016_ = l_Lean_Syntax_getArgs(v_s_6013_);
v___x_6017_ = lean_unsigned_to_nat(0u);
v___x_6018_ = lean_array_get_size(v___x_6016_);
v___x_6019_ = lean_nat_dec_lt(v___x_6017_, v___x_6018_);
if (v___x_6019_ == 0)
{
lean_dec_ref(v___x_6016_);
lean_dec(v_f_6014_);
return v_b_6015_;
}
else
{
size_t v___x_6020_; size_t v___x_6021_; lean_object* v___x_6022_; 
v___x_6020_ = ((size_t)0ULL);
v___x_6021_ = lean_usize_of_nat(v___x_6018_);
v___x_6022_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6014_, v___x_6016_, v___x_6020_, v___x_6021_, v_b_6015_);
lean_dec_ref(v___x_6016_);
return v___x_6022_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg___boxed(lean_object* v_s_6023_, lean_object* v_f_6024_, lean_object* v_b_6025_){
_start:
{
lean_object* v_res_6026_; 
v_res_6026_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6023_, v_f_6024_, v_b_6025_);
lean_dec(v_s_6023_);
return v_res_6026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg(lean_object* v_s_6027_, lean_object* v_f_6028_, lean_object* v_b_6029_){
_start:
{
lean_object* v___f_6030_; lean_object* v___x_6031_; 
v___f_6030_ = lean_alloc_closure((void*)(l_Lean_Syntax_foldArgs___redArg___lam__0), 3, 1);
lean_closure_set(v___f_6030_, 0, v_f_6028_);
v___x_6031_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6027_, v___f_6030_, v_b_6029_);
return v___x_6031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg___boxed(lean_object* v_s_6032_, lean_object* v_f_6033_, lean_object* v_b_6034_){
_start:
{
lean_object* v_res_6035_; 
v_res_6035_ = l_Lean_Syntax_foldArgs___redArg(v_s_6032_, v_f_6033_, v_b_6034_);
lean_dec(v_s_6032_);
return v_res_6035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs(lean_object* v_00_u03b2_6036_, lean_object* v_s_6037_, lean_object* v_f_6038_, lean_object* v_b_6039_){
_start:
{
lean_object* v___x_6040_; 
v___x_6040_ = l_Lean_Syntax_foldArgs___redArg(v_s_6037_, v_f_6038_, v_b_6039_);
return v___x_6040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___boxed(lean_object* v_00_u03b2_6041_, lean_object* v_s_6042_, lean_object* v_f_6043_, lean_object* v_b_6044_){
_start:
{
lean_object* v_res_6045_; 
v_res_6045_ = l_Lean_Syntax_foldArgs(v_00_u03b2_6041_, v_s_6042_, v_f_6043_, v_b_6044_);
lean_dec(v_s_6042_);
return v_res_6045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0(lean_object* v_00_u03b2_6046_, lean_object* v_s_6047_, lean_object* v_f_6048_, lean_object* v_b_6049_){
_start:
{
lean_object* v___x_6050_; 
v___x_6050_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6047_, v_f_6048_, v_b_6049_);
return v___x_6050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___boxed(lean_object* v_00_u03b2_6051_, lean_object* v_s_6052_, lean_object* v_f_6053_, lean_object* v_b_6054_){
_start:
{
lean_object* v_res_6055_; 
v_res_6055_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0(v_00_u03b2_6051_, v_s_6052_, v_f_6053_, v_b_6054_);
lean_dec(v_s_6052_);
return v_res_6055_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0(lean_object* v_00_u03b2_6056_, lean_object* v_f_6057_, lean_object* v_as_6058_, size_t v_i_6059_, size_t v_stop_6060_, lean_object* v_b_6061_){
_start:
{
lean_object* v___x_6062_; 
v___x_6062_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6057_, v_as_6058_, v_i_6059_, v_stop_6060_, v_b_6061_);
return v___x_6062_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___boxed(lean_object* v_00_u03b2_6063_, lean_object* v_f_6064_, lean_object* v_as_6065_, lean_object* v_i_6066_, lean_object* v_stop_6067_, lean_object* v_b_6068_){
_start:
{
size_t v_i_boxed_6069_; size_t v_stop_boxed_6070_; lean_object* v_res_6071_; 
v_i_boxed_6069_ = lean_unbox_usize(v_i_6066_);
lean_dec(v_i_6066_);
v_stop_boxed_6070_ = lean_unbox_usize(v_stop_6067_);
lean_dec(v_stop_6067_);
v_res_6071_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0(v_00_u03b2_6063_, v_f_6064_, v_as_6065_, v_i_boxed_6069_, v_stop_boxed_6070_, v_b_6068_);
lean_dec_ref(v_as_6065_);
return v_res_6071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg___lam__0(lean_object* v_f_6072_, lean_object* v_s_6073_, lean_object* v_x_6074_){
_start:
{
lean_object* v___x_6075_; 
v___x_6075_ = lean_apply_1(v_f_6072_, v_s_6073_);
return v___x_6075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg(lean_object* v_inst_6076_, lean_object* v_s_6077_, lean_object* v_f_6078_){
_start:
{
lean_object* v___f_6079_; lean_object* v___x_6080_; lean_object* v___x_6081_; 
v___f_6079_ = lean_alloc_closure((void*)(l_Lean_Syntax_forArgsM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_6079_, 0, v_f_6078_);
v___x_6080_ = lean_box(0);
v___x_6081_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_6076_, v_s_6077_, v___f_6079_, v___x_6080_);
return v___x_6081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg___boxed(lean_object* v_inst_6082_, lean_object* v_s_6083_, lean_object* v_f_6084_){
_start:
{
lean_object* v_res_6085_; 
v_res_6085_ = l_Lean_Syntax_forArgsM___redArg(v_inst_6082_, v_s_6083_, v_f_6084_);
lean_dec(v_s_6083_);
return v_res_6085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM(lean_object* v_m_6086_, lean_object* v_inst_6087_, lean_object* v_s_6088_, lean_object* v_f_6089_){
_start:
{
lean_object* v___x_6090_; 
v___x_6090_ = l_Lean_Syntax_forArgsM___redArg(v_inst_6087_, v_s_6088_, v_f_6089_);
return v___x_6090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___boxed(lean_object* v_m_6091_, lean_object* v_inst_6092_, lean_object* v_s_6093_, lean_object* v_f_6094_){
_start:
{
lean_object* v_res_6095_; 
v_res_6095_ = l_Lean_Syntax_forArgsM(v_m_6091_, v_inst_6092_, v_s_6093_, v_f_6094_);
lean_dec(v_s_6093_);
return v_res_6095_;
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
