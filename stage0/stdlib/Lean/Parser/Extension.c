// Lean compiler output
// Module: Lean.Parser.Extension
// Imports: public import Lean.Parser.Basic public import Lean.ScopedEnvExtension import Lean.BuiltinDocAttr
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
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_get_x21(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkUnexpectedError(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_Data_Trie_find_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Data_Trie_insert___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Data_Trie_empty___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxNodeKindSet_insert(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_List_eraseDupsBy___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Parser_TokenMap_insert___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_leadingNode(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_trailingNode(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_symbol(lean_object*);
lean_object* l_Lean_Parser_nonReservedSymbol(lean_object*, uint8_t);
lean_object* l_Lean_Parser_categoryParser(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_nodeWithAntiquot(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_withCache(lean_object*, lean_object*);
lean_object* l_Lean_Parser_sepBy(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_sepBy1(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_unicodeSymbol___redArg(lean_object*, lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerScopedEnvExtension___redArg(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_Parser_ParserState_stackSize(lean_object*);
uint8_t l_Lean_Parser_instBEqError_beq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Parser_categoryParserFn(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Parser_adaptUncacheableContextFn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Attribute_Builtin_getPrio(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
struct lean_results_1 l_Lean_registerBuiltinAttribute(lean_object*);
struct lean_results_1 l_Lean_registerAttributeImplBuilder(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_back(lean_object*);
lean_object* l_Lean_Syntax_isStrLit_x3f(lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Name_hash___override___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Parser_mkAntiquot(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Parser_prattParser(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Attribute_Builtin_ensureNoArgs(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l___private_Lean_ToExpr_0__Lean_Name_toExprAux(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_declareBuiltin(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_initializing();
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName(lean_object*);
lean_object* l_Lean_Parser_whitespace(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lean_Parser_categoryParserFnRef;
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
struct lean_results_1 l_Lean_declareBuiltinDocStringAndRanges(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t l_Lean_instBEqAttributeKind_beq(uint8_t, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_ofString(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_String_crlfToLf(lean_object*);
lean_object* l_Lean_FileMap_ofPosition(lean_object*, lean_object*);
uint8_t lean_internal_is_stage0(lean_object*);
extern lean_object* l_Lean_Parser_SyntaxStack_empty;
lean_object* l_Lean_Parser_initCacheForInput(lean_object*);
lean_object* l_Lean_Parser_adaptCacheableContextFn(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerAttributeOfBuilder(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_andthenFn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserFn_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_allErrors(lean_object*);
lean_object* l_Lean_Parser_ParserState_toErrorMsg(lean_object*, lean_object*);
uint8_t l_Lean_Parser_InputContext_atEnd(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkError(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_builtinTokenTable;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_builtinSyntaxNodeKindSetRef;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinNodeKind(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinNodeKind___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(59, 66, 148, 42, 181, 100, 85, 166)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "scientific"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(219, 104, 254, 176, 65, 57, 101, 179)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "char"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(43, 243, 213, 66, 253, 140, 152, 232)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__12_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "byteStr"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__12_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__12_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__12_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(170, 72, 254, 84, 252, 92, 86, 27)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__14_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__14_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__14_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__14_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__16_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fieldIdx"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__16_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__16_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__16_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(243, 141, 165, 29, 238, 211, 61, 163)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hexnum"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(152, 252, 51, 178, 203, 245, 189, 159)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "interpolatedStrKind"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(239, 118, 32, 248, 73, 51, 110, 198)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_builtinParserCategoriesRef;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "parser category `"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` has already been defined"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__1 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_const_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_unary_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_unary_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_binary_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_binary_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_token_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_token_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_kind_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_kind_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_category_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_category_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_parser_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_parser_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__0 = (const lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__0_value;
static const lean_ctor_object l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__0_value)}};
static const lean_object* l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__1 = (const lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default = (const lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry = (const lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_token_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_token_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_kind_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_kind_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_category_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_category_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_parser_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_parser_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Parser_ParserExtension_instInhabitedEntry_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__0_value)}};
static const lean_object* l_Lean_Parser_ParserExtension_instInhabitedEntry_default___closed__0 = (const lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedEntry_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_ParserExtension_instInhabitedEntry_default = (const lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedEntry_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_ParserExtension_instInhabitedEntry = (const lean_object*)&l_Lean_Parser_ParserExtension_instInhabitedEntry_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_toOLeanEntry(lean_object*);
static lean_once_cell_t l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_instInhabitedState_default;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_instInhabitedState;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid empty symbol"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__0_value)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__1 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_throwUnknownParserCategory___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "unknown parser category `"};
static const lean_object* l_Lean_Parser_throwUnknownParserCategory___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_throwUnknownParserCategory___redArg___closed__0_value;
static const lean_string_object l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1 = (const lean_object*)&l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_throwUnknownParserCategory___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_throwUnknownParserCategory___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_throwUnknownParserCategory(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_throwUnknownParserCategory___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_getCategory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_getCategory___closed__0 = (const lean_object*)&l_Lean_Parser_getCategory___closed__0_value;
static const lean_closure_object l_Lean_Parser_getCategory___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_getCategory___closed__1 = (const lean_object*)&l_Lean_Parser_getCategory___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_getCategory(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getCategory___boxed(lean_object*, lean_object*);
static const lean_closure_object l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2___closed__0 = (const lean_object*)&l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Parser_addLeadingParser_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Parser_addLeadingParser_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addLeadingParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addLeadingParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addTrailingParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addTrailingParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addParser(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addParserTokens(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addParserTokens___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "invalid builtin parser `"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`, "};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_ParserExtension_addEntryImpl_spec__0(lean_object*);
static const lean_string_object l_Lean_Parser_ParserExtension_addEntryImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Parser.Extension"};
static const lean_object* l_Lean_Parser_ParserExtension_addEntryImpl___closed__0 = (const lean_object*)&l_Lean_Parser_ParserExtension_addEntryImpl___closed__0_value;
static const lean_string_object l_Lean_Parser_ParserExtension_addEntryImpl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Parser.ParserExtension.addEntryImpl"};
static const lean_object* l_Lean_Parser_ParserExtension_addEntryImpl___closed__1 = (const lean_object*)&l_Lean_Parser_ParserExtension_addEntryImpl___closed__1_value;
static const lean_string_object l_Lean_Parser_ParserExtension_addEntryImpl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "ParserExtension.addEntryImpl: "};
static const lean_object* l_Lean_Parser_ParserExtension_addEntryImpl___closed__2 = (const lean_object*)&l_Lean_Parser_ParserExtension_addEntryImpl___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_addEntryImpl(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_registerAliasCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "aliases can only be registered during initialization"};
static const lean_object* l_Lean_Parser_registerAliasCore___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_registerAliasCore___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Parser_registerAliasCore___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerAliasCore___redArg___closed__1;
static const lean_string_object l_Lean_Parser_registerAliasCore___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "alias `"};
static const lean_object* l_Lean_Parser_registerAliasCore___redArg___closed__2 = (const lean_object*)&l_Lean_Parser_registerAliasCore___redArg___closed__2_value;
static const lean_string_object l_Lean_Parser_registerAliasCore___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` has already been declared"};
static const lean_object* l_Lean_Parser_registerAliasCore___redArg___closed__3 = (const lean_object*)&l_Lean_Parser_registerAliasCore___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerAliasCore___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerAliasCore(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getAlias___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_AliasTable_getConst___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "parser `"};
static const lean_object* l_Lean_Parser_AliasTable_getConst___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_AliasTable_getConst___redArg___closed__0_value;
static const lean_string_object l_Lean_Parser_AliasTable_getConst___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "` was not found"};
static const lean_object* l_Lean_Parser_AliasTable_getConst___redArg___closed__1 = (const lean_object*)&l_Lean_Parser_AliasTable_getConst___redArg___closed__1_value;
static const lean_string_object l_Lean_Parser_AliasTable_getConst___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "` is not a constant, it takes one argument"};
static const lean_object* l_Lean_Parser_AliasTable_getConst___redArg___closed__2 = (const lean_object*)&l_Lean_Parser_AliasTable_getConst___redArg___closed__2_value;
static const lean_string_object l_Lean_Parser_AliasTable_getConst___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "` is not a constant, it takes two arguments"};
static const lean_object* l_Lean_Parser_AliasTable_getConst___redArg___closed__3 = (const lean_object*)&l_Lean_Parser_AliasTable_getConst___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getConst___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getConst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_AliasTable_getUnary___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "` does not take one argument"};
static const lean_object* l_Lean_Parser_AliasTable_getUnary___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_AliasTable_getUnary___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getUnary___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getUnary(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_AliasTable_getBinary___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "` does not take two arguments"};
static const lean_object* l_Lean_Parser_AliasTable_getBinary___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_AliasTable_getBinary___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getBinary___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getBinary(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getConstAlias___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getConstAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getUnaryAlias___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getUnaryAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getBinaryAlias___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getBinaryAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserAliasesRef;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserAlias2kindRef;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserAliases2infoRef;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Parser_getParserAliasInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Parser_getParserAliasInfo___closed__0 = (const lean_object*)&l_Lean_Parser_getParserAliasInfo___closed__0_value;
static const lean_ctor_object l_Lean_Parser_getParserAliasInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_getParserAliasInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Parser_getParserAliasInfo___closed__1 = (const lean_object*)&l_Lean_Parser_getParserAliasInfo___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getParserAliasInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getParserAliasInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerAlias(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeParserParserAliasValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_Parser_instCoeParserParserAliasValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instCoeParserParserAliasValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instCoeParserParserAliasValue___closed__0 = (const lean_object*)&l_Lean_Parser_instCoeParserParserAliasValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instCoeParserParserAliasValue = (const lean_object*)&l_Lean_Parser_instCoeParserParserAliasValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeForallParserParserAliasValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_Parser_instCoeForallParserParserAliasValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instCoeForallParserParserAliasValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instCoeForallParserParserAliasValue___closed__0 = (const lean_object*)&l_Lean_Parser_instCoeForallParserParserAliasValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instCoeForallParserParserAliasValue = (const lean_object*)&l_Lean_Parser_instCoeForallParserParserAliasValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeForallParserForallParserAliasValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_Parser_instCoeForallParserForallParserAliasValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instCoeForallParserForallParserAliasValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instCoeForallParserForallParserAliasValue___closed__0 = (const lean_object*)&l_Lean_Parser_instCoeForallParserForallParserAliasValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instCoeForallParserForallParserAliasValue = (const lean_object*)&l_Lean_Parser_instCoeForallParserForallParserAliasValue___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_isParserAlias(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_isParserAlias___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getSyntaxKindOfParserAlias_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxKindOfParserAlias_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_ensureUnaryParserAlias(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ensureUnaryParserAlias___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_ensureBinaryParserAlias(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ensureBinaryParserAlias___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_ensureConstantParserAlias(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ensureConstantParserAlias___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_mkParserOfConstantUnsafe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unexpected parser type at `"};
static const lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___closed__0 = (const lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__0_value;
static const lean_string_object l_Lean_Parser_mkParserOfConstantUnsafe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "` (`ParserDescr`, `TrailingParserDescr`, `Parser` or `TrailingParser` expected)"};
static const lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___closed__1 = (const lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__1_value;
static const lean_string_object l_Lean_Parser_mkParserOfConstantUnsafe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___closed__2 = (const lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__2_value;
static const lean_string_object l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___closed__3 = (const lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value;
static const lean_string_object l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___closed__4 = (const lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value;
static const lean_string_object l_Lean_Parser_mkParserOfConstantUnsafe___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "TrailingParser"};
static const lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___closed__5 = (const lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__5_value;
static const lean_string_object l_Lean_Parser_mkParserOfConstantUnsafe___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ParserDescr"};
static const lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___closed__6 = (const lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__6_value;
static const lean_string_object l_Lean_Parser_mkParserOfConstantUnsafe___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "TrailingParserDescr"};
static const lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___closed__7 = (const lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserOfConstantUnsafe(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_compileParserDescrCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescrCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_compileParserDescr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserOfConstantCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserOfConstantCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserOfConstant(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstant___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserAttributeHooks;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerParserAttributeHook(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserAttributeHook___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_runParserAttributeHooks(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_runParserAttributeHooks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 58, 155, 4, 51, 160, 88)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Extension"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(137, 52, 234, 177, 21, 192, 22, 198)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(76, 45, 242, 72, 67, 202, 5, 30)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(205, 229, 28, 218, 19, 105, 170, 35)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(128, 61, 201, 18, 105, 219, 240, 138)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__12_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(77, 138, 216, 176, 146, 185, 210, 47)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__12_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__12_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__14_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__12_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(144, 125, 145, 169, 32, 215, 69, 54)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__14_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__14_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__14_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(105, 155, 228, 215, 194, 242, 73, 58)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__16_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(244, 229, 229, 196, 152, 62, 92, 225)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__16_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__16_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__16_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(154, 168, 69, 111, 155, 198, 82, 16)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__24_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "run_builtin_parser_attribute_hooks"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__24_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__24_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__25_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__24_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(129, 253, 249, 46, 168, 175, 6, 195)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__25_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__25_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__26_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__25_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__26_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__26_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__27_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "explicitly run hooks normally activated by builtin parser attributes"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__27_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__27_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "run_parser_attribute_hooks"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(40, 66, 27, 152, 146, 188, 80, 181)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "explicitly run hooks normally activated by parser attributes"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "failed to load parser `"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`: "};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object*);
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "parserExtension"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(174, 242, 71, 245, 68, 132, 173, 111)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_ParserExtension_Entry_toOLeanEntry, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_ParserExtension_addEntryImpl, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserExtension;
LEAN_EXPORT lean_object* l_Lean_Parser_getParserCategory_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getParserCategory_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_isParserCategory(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_isParserCategory___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Parser_getSyntaxNodeKindCategories___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___closed__0 = (const lean_object*)&l_Lean_Parser_getSyntaxNodeKindCategories___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addParserCategory(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_addParserCategory___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_leadingIdentBehavior(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_leadingIdentBehavior___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Parser_evalParserConst_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_evalParserConst___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_evalParserConst(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "internal"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "parseQuotWithCurrentStage"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(177, 49, 45, 44, 152, 148, 209, 41)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(208, 253, 75, 217, 201, 67, 21, 43)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "(Lean bootstrapping) use parsers from the current stage inside quotations"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(197, 200, 93, 246, 219, 188, 139, 219)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(180, 175, 65, 251, 248, 238, 117, 156)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_internal_parseQuotWithCurrentStage;
static const lean_string_object l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_evalInsideQuot___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "interpreter"};
static const lean_object* l_Lean_Parser_evalInsideQuot___lam__0___closed__0 = (const lean_object*)&l_Lean_Parser_evalInsideQuot___lam__0___closed__0_value;
static const lean_string_object l_Lean_Parser_evalInsideQuot___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "prefer_native"};
static const lean_object* l_Lean_Parser_evalInsideQuot___lam__0___closed__1 = (const lean_object*)&l_Lean_Parser_evalInsideQuot___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Parser_evalInsideQuot___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_evalInsideQuot___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 89, 165, 10, 241, 76, 182, 215)}};
static const lean_ctor_object l_Lean_Parser_evalInsideQuot___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_evalInsideQuot___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_Parser_evalInsideQuot___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(9, 111, 178, 130, 77, 52, 174, 36)}};
static const lean_object* l_Lean_Parser_evalInsideQuot___lam__0___closed__2 = (const lean_object*)&l_Lean_Parser_evalInsideQuot___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addBuiltinParser(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addBuiltinLeadingParser(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinLeadingParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addBuiltinTrailingParser(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinTrailingParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkCategoryAntiquotParser(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkCategoryAntiquotParserFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnImpl___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_categoryParserFnImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "syntax"};
static const lean_object* l_Lean_Parser_categoryParserFnImpl___closed__0 = (const lean_object*)&l_Lean_Parser_categoryParserFnImpl___closed__0_value;
static const lean_ctor_object l_Lean_Parser_categoryParserFnImpl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_categoryParserFnImpl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 107, 139, 89, 122, 253, 8, 100)}};
static const lean_object* l_Lean_Parser_categoryParserFnImpl___closed__1 = (const lean_object*)&l_Lean_Parser_categoryParserFnImpl___closed__1_value;
static const lean_string_object l_Lean_Parser_categoryParserFnImpl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "unknown parser category '"};
static const lean_object* l_Lean_Parser_categoryParserFnImpl___closed__2 = (const lean_object*)&l_Lean_Parser_categoryParserFnImpl___closed__2_value;
static const lean_string_object l_Lean_Parser_categoryParserFnImpl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Parser_categoryParserFnImpl___closed__3 = (const lean_object*)&l_Lean_Parser_categoryParserFnImpl___closed__3_value;
static const lean_string_object l_Lean_Parser_categoryParserFnImpl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "stx"};
static const lean_object* l_Lean_Parser_categoryParserFnImpl___closed__4 = (const lean_object*)&l_Lean_Parser_categoryParserFnImpl___closed__4_value;
static const lean_ctor_object l_Lean_Parser_categoryParserFnImpl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_categoryParserFnImpl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(89, 124, 230, 186, 154, 11, 21, 78)}};
static const lean_object* l_Lean_Parser_categoryParserFnImpl___closed__5 = (const lean_object*)&l_Lean_Parser_categoryParserFnImpl___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnImpl(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_categoryParserFnImpl, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addToken(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addToken___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addSyntaxNodeKind(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_isValidSyntaxNodeKind___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_Parser_isValidSyntaxNodeKind___closed__0;
LEAN_EXPORT uint8_t l_Lean_Parser_isValidSyntaxNodeKind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_isValidSyntaxNodeKind___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_getSyntaxNodeKinds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_getSyntaxNodeKinds___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_getSyntaxNodeKinds___closed__0 = (const lean_object*)&l_Lean_Parser_getSyntaxNodeKinds___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getTokenTable(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getTokenTable___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_mkInputContext___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__0 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__0_value;
static const lean_string_object l_Lean_Parser_mkInputContext___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__1 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__1_value;
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__2_value_aux_2),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__2 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__2_value;
static const lean_array_object l_Lean_Parser_mkInputContext___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__3 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__3_value;
static const lean_string_object l_Lean_Parser_mkInputContext___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__4 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__4_value;
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__5_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__5_value_aux_1),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__5_value_aux_2),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__5 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__5_value;
static const lean_string_object l_Lean_Parser_mkInputContext___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__6 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__6_value;
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__7 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__7_value;
static const lean_string_object l_Lean_Parser_mkInputContext___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__8 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__8_value;
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__9_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__9_value_aux_1),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__9_value_aux_2),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(50, 13, 241, 145, 67, 153, 105, 177)}};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__9 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__9_value;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__10;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__11;
static const lean_string_object l_Lean_Parser_mkInputContext___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__12 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__12_value;
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__13_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__13_value_aux_1),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__13_value_aux_2),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__13 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__13_value;
static const lean_ctor_object l_Lean_Parser_mkInputContext___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__7_value),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__3_value)}};
static const lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__14 = (const lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__14_value;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__15;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__16;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__17;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__18;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__19;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__20;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__21;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__22;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__23;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__24;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__25;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__26;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__27;
static lean_once_cell_t l_Lean_Parser_mkInputContext___auto__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkInputContext___auto__1___closed__28;
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___auto__1;
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Parser_mkParserState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_mkParserState___closed__0 = (const lean_object*)&l_Lean_Parser_mkParserState___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserState(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserState___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_runParserCategory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_whitespace, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_runParserCategory___closed__0 = (const lean_object*)&l_Lean_Parser_runParserCategory___closed__0_value;
static const lean_string_object l_Lean_Parser_runParserCategory___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "end of input"};
static const lean_object* l_Lean_Parser_runParserCategory___closed__1 = (const lean_object*)&l_Lean_Parser_runParserCategory___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_runParserCategory(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_runParserCategory___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_declareBuiltinParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_declareBuiltinParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_declareLeadingBuiltinParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "addBuiltinLeadingParser"};
static const lean_object* l_Lean_Parser_declareLeadingBuiltinParser___closed__0 = (const lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__0_value;
static const lean_ctor_object l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value_aux_1),((lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 143, 237, 9, 185, 72, 31, 190)}};
static const lean_object* l_Lean_Parser_declareLeadingBuiltinParser___closed__1 = (const lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_declareLeadingBuiltinParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_declareLeadingBuiltinParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_declareTrailingBuiltinParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "addBuiltinTrailingParser"};
static const lean_object* l_Lean_Parser_declareTrailingBuiltinParser___closed__0 = (const lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__0_value;
static const lean_ctor_object l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value_aux_1),((lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 81, 8, 5, 195, 158, 30, 32)}};
static const lean_object* l_Lean_Parser_declareTrailingBuiltinParser___closed__1 = (const lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_declareTrailingBuiltinParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_declareTrailingBuiltinParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_getParserPriority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "Invalid parser attribute: No argument or numeral expected"};
static const lean_object* l_Lean_Parser_getParserPriority___closed__0 = (const lean_object*)&l_Lean_Parser_getParserPriority___closed__0_value;
static const lean_ctor_object l_Lean_Parser_getParserPriority___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_getParserPriority___closed__0_value)}};
static const lean_object* l_Lean_Parser_getParserPriority___closed__1 = (const lean_object*)&l_Lean_Parser_getParserPriority___closed__1_value;
static const lean_string_object l_Lean_Parser_getParserPriority___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "Invalid parser attribute: Numeral expected, but found `"};
static const lean_object* l_Lean_Parser_getParserPriority___closed__2 = (const lean_object*)&l_Lean_Parser_getParserPriority___closed__2_value;
static const lean_ctor_object l_Lean_Parser_getParserPriority___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_getParserPriority___closed__3 = (const lean_object*)&l_Lean_Parser_getParserPriority___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getParserPriority(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getParserPriority___boxed(lean_object*);
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Invalid attribute scope: Attribute `["};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "]` must be global, not `"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "global"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__5 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__5_value;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "local"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__6 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__6_value;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "scoped"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__7 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 99, .m_capacity = 99, .m_length = 98, .m_data = "Unexpected type for parser declaration: Parsers must have type `Parser` or `TrailingParser`, but `"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__0_value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` has type"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__2 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__2_value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__0 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__0_value;
static const lean_ctor_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Parser_mkInputContext___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1_value;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3;
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__4 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__4_value;
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "declName"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__5 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__5_value;
static const lean_ctor_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6_value_aux_1),((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6_value_aux_2),((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(113, 211, 58, 33, 138, 196, 138, 106)}};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6_value;
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "decl_name%"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__7 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__7_value;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18;
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___auto__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinParserAttribute___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinParserAttribute___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "`declName` should be in Lean.Parser.Category"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___closed__0 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___closed__0_value;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___closed__1;
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Category"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___closed__2 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___closed__2_value;
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Builtin parser"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___closed__3 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinParserAttribute(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "invalid parser `"};
static const lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__0 = (const lean_object*)&l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__0_value;
static lean_once_cell_t l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1;
static lean_once_cell_t l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl___auto__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserAttributeImpl___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_mkParserAttributeImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "parser"};
static const lean_object* l_Lean_Parser_mkParserAttributeImpl___closed__0 = (const lean_object*)&l_Lean_Parser_mkParserAttributeImpl___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinDynamicParserAttribute___auto__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinDynamicParserAttribute(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinDynamicParserAttribute___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "invalid parser attribute implementation builder arguments"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "parserAttr"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(126, 245, 154, 169, 111, 55, 1, 167)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserCategory___auto__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerParserCategory(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserCategory___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "builtin_term_parser"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(47, 207, 87, 145, 239, 20, 239, 169)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value_aux_1),((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___closed__2_value),LEAN_SCALAR_PTR_LITERAL(36, 45, 52, 71, 90, 26, 52, 161)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(208, 211, 65, 28, 248, 161, 130, 58)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),((lean_object*)(((size_t)(346849000) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(211, 245, 159, 105, 210, 84, 228, 140)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(136, 27, 163, 230, 210, 150, 171, 72)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(12, 94, 18, 83, 183, 97, 76, 247)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(53, 114, 123, 211, 41, 25, 101, 118)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "term_parser"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(97, 63, 227, 232, 74, 240, 13, 112)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "builtin_command_parser"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(84, 82, 248, 24, 98, 200, 69, 241)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "command"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value_aux_1),((lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___closed__2_value),LEAN_SCALAR_PTR_LITERAL(36, 45, 52, 71, 90, 26, 52, 161)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(46, 37, 169, 7, 189, 210, 168, 21)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "command_parser"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(87, 48, 168, 200, 51, 243, 130, 78)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(29, 69, 134, 125, 237, 175, 69, 70)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_commandParser(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_withOpenDeclFnCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Parser_withOpenDeclFnCore___closed__0 = (const lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__0_value;
static const lean_string_object l_Lean_Parser_withOpenDeclFnCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "openSimple"};
static const lean_object* l_Lean_Parser_withOpenDeclFnCore___closed__1 = (const lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__1_value;
static const lean_ctor_object l_Lean_Parser_withOpenDeclFnCore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_withOpenDeclFnCore___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__2_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_withOpenDeclFnCore___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__2_value_aux_1),((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Parser_withOpenDeclFnCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__2_value_aux_2),((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(171, 238, 134, 92, 162, 110, 43, 67)}};
static const lean_object* l_Lean_Parser_withOpenDeclFnCore___closed__2 = (const lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__2_value;
static const lean_string_object l_Lean_Parser_withOpenDeclFnCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "openScoped"};
static const lean_object* l_Lean_Parser_withOpenDeclFnCore___closed__3 = (const lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__3_value;
static const lean_ctor_object l_Lean_Parser_withOpenDeclFnCore___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_withOpenDeclFnCore___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__4_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_withOpenDeclFnCore___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__4_value_aux_1),((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Parser_withOpenDeclFnCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__4_value_aux_2),((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__3_value),LEAN_SCALAR_PTR_LITERAL(55, 166, 237, 23, 37, 47, 5, 133)}};
static const lean_object* l_Lean_Parser_withOpenDeclFnCore___closed__4 = (const lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDeclFnCore(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_withOpenFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "open"};
static const lean_object* l_Lean_Parser_withOpenFn___closed__0 = (const lean_object*)&l_Lean_Parser_withOpenFn___closed__0_value;
static const lean_ctor_object l_Lean_Parser_withOpenFn___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_withOpenFn___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenFn___closed__1_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_withOpenFn___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenFn___closed__1_value_aux_1),((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Parser_withOpenFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withOpenFn___closed__1_value_aux_2),((lean_object*)&l_Lean_Parser_withOpenFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 8, 226, 43, 107, 167, 95, 157)}};
static const lean_object* l_Lean_Parser_withOpenFn___closed__1 = (const lean_object*)&l_Lean_Parser_withOpenFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withOpen(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDeclFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDecl(lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__1 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__1_value)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__2 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__3 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_withSetOptionFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "set_option"};
static const lean_object* l_Lean_Parser_withSetOptionFn___closed__0 = (const lean_object*)&l_Lean_Parser_withSetOptionFn___closed__0_value;
static const lean_ctor_object l_Lean_Parser_withSetOptionFn___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_withSetOptionFn___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withSetOptionFn___closed__1_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_withSetOptionFn___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withSetOptionFn___closed__1_value_aux_1),((lean_object*)&l_Lean_Parser_withOpenDeclFnCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Parser_withSetOptionFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withSetOptionFn___closed__1_value_aux_2),((lean_object*)&l_Lean_Parser_withSetOptionFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 223, 149, 245, 150, 86, 134, 198)}};
static const lean_object* l_Lean_Parser_withSetOptionFn___closed__1 = (const lean_object*)&l_Lean_Parser_withSetOptionFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOption(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionValueFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionValue(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "aliasExtension"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(10, 155, 76, 129, 210, 58, 191, 8)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_aliasExtension;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_category_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_category_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_parser_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_parser_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_alias_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_alias_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_resolveParserName(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_resolveParserName___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_resolveParserName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_resolveParserName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_parserOfStackFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ambiguous parser name "};
static const lean_object* l_Lean_Parser_parserOfStackFn___closed__0 = (const lean_object*)&l_Lean_Parser_parserOfStackFn___closed__0_value;
static const lean_string_object l_Lean_Parser_parserOfStackFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "unknown parser "};
static const lean_object* l_Lean_Parser_parserOfStackFn___closed__1 = (const lean_object*)&l_Lean_Parser_parserOfStackFn___closed__1_value;
static const lean_string_object l_Lean_Parser_parserOfStackFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "expected parser to return exactly one syntax object"};
static const lean_object* l_Lean_Parser_parserOfStackFn___closed__2 = (const lean_object*)&l_Lean_Parser_parserOfStackFn___closed__2_value;
static const lean_string_object l_Lean_Parser_parserOfStackFn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "parser alias "};
static const lean_object* l_Lean_Parser_parserOfStackFn___closed__3 = (const lean_object*)&l_Lean_Parser_parserOfStackFn___closed__3_value;
static const lean_string_object l_Lean_Parser_parserOfStackFn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = ", must not take parameters"};
static const lean_object* l_Lean_Parser_parserOfStackFn___closed__4 = (const lean_object*)&l_Lean_Parser_parserOfStackFn___closed__4_value;
static const lean_string_object l_Lean_Parser_parserOfStackFn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 103, .m_capacity = 103, .m_length = 102, .m_data = "failed to determine parser using syntax stack, the specified element on the stack is not an identifier"};
static const lean_object* l_Lean_Parser_parserOfStackFn___closed__5 = (const lean_object*)&l_Lean_Parser_parserOfStackFn___closed__5_value;
static const lean_string_object l_Lean_Parser_parserOfStackFn___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "failed to determine parser using syntax stack, stack is too small"};
static const lean_object* l_Lean_Parser_parserOfStackFn___closed__6 = (const lean_object*)&l_Lean_Parser_parserOfStackFn___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__2___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_parserOfStack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_parserOfStack___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_parserOfStack___closed__0 = (const lean_object*)&l_Lean_Parser_parserOfStack___closed__0_value;
static const lean_closure_object l_Lean_Parser_parserOfStack___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_parserOfStack___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_parserOfStack___closed__1 = (const lean_object*)&l_Lean_Parser_parserOfStack___closed__1_value;
static const lean_ctor_object l_Lean_Parser_parserOfStack___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_parserOfStack___closed__0_value),((lean_object*)&l_Lean_Parser_parserOfStack___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Parser_parserOfStack___closed__2 = (const lean_object*)&l_Lean_Parser_parserOfStack___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack(lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_Data_Trie_empty___redArg();
return v___x_1_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; uint8_t v_tag_5_; 
v___x_3_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_);
v___x_4_ = lean_st_mk_ref(v___x_3_);
v_tag_5_ = 0;
struct lean_results_1 _res = {v___x_4_, v_tag_5_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2____boxed(lean_object* v_a_6_){
_start:
{
lean_object* v_res_7_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_();
v_res_7_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7_, 0, _res.v0);
}
return v_res_7_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_8_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_10_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
return v___x_10_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v_tag_14_; 
v___x_12_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_13_ = lean_st_mk_ref(v___x_12_);
v_tag_14_ = 0;
struct lean_results_1 _res = {v___x_13_, v_tag_14_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2____boxed(lean_object* v_a_15_){
_start:
{
lean_object* v_res_16_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_();
v_res_16_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_16_, 0, _res.v0);
}
return v_res_16_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinNodeKind(lean_object* v_k_17_){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v_tag_23_; 
v___x_19_ = l_Lean_Parser_builtinSyntaxNodeKindSetRef;
v___x_20_ = lean_st_ref_take(v___x_19_);
v___x_21_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v___x_20_, v_k_17_);
v___x_22_ = lean_st_ref_put(v___x_19_, v___x_21_);
v_tag_23_ = 0;
struct lean_results_1 _res = {v___x_22_, v_tag_23_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinNodeKind___boxed(lean_object* v_k_24_, lean_object* v_a_25_){
_start:
{
lean_object* v_res_26_; 
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v_k_24_);
v_res_26_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_26_, 0, _res.v0);
}
return v_res_26_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_61_; lean_object* v___y_62_; uint8_t v___y_63_; lean_object* v___x_64_; lean_object* v___y_65_; uint8_t v___y_66_; lean_object* v___x_67_; lean_object* v___y_68_; uint8_t v___y_69_; lean_object* v___x_70_; lean_object* v___y_71_; uint8_t v___y_72_; lean_object* v___x_73_; lean_object* v___y_74_; uint8_t v___y_75_; lean_object* v___x_76_; lean_object* v___y_77_; uint8_t v___y_78_; lean_object* v___x_79_; lean_object* v___y_80_; uint8_t v___y_81_; lean_object* v___x_82_; lean_object* v___y_83_; uint8_t v___y_84_; lean_object* v___x_85_; lean_object* v___y_86_; uint8_t v___y_87_; lean_object* v___x_88_; lean_object* v___y_89_; uint8_t v___y_90_; lean_object* v___x_91_; 
v___x_61_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_61_);
v___y_62_ = _res.v0;
v___y_63_ = _res.v1;
}
lean_dec(v___y_62_);
v___x_64_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_64_);
v___y_65_ = _res.v0;
v___y_66_ = _res.v1;
}
lean_dec(v___y_65_);
v___x_67_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_67_);
v___y_68_ = _res.v0;
v___y_69_ = _res.v1;
}
lean_dec(v___y_68_);
v___x_70_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_70_);
v___y_71_ = _res.v0;
v___y_72_ = _res.v1;
}
lean_dec(v___y_71_);
v___x_73_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_73_);
v___y_74_ = _res.v0;
v___y_75_ = _res.v1;
}
lean_dec(v___y_74_);
v___x_76_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_76_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
lean_dec(v___y_77_);
v___x_79_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_79_);
v___y_80_ = _res.v0;
v___y_81_ = _res.v1;
}
lean_dec(v___y_80_);
v___x_82_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_82_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
lean_dec(v___y_83_);
v___x_85_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_85_);
v___y_86_ = _res.v0;
v___y_87_ = _res.v1;
}
lean_dec(v___y_86_);
v___x_88_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinNodeKind(v___x_88_);
v___y_89_ = _res.v0;
v___y_90_ = _res.v1;
}
lean_dec(v___y_89_);
v___x_91_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
return l_Lean_Parser_registerBuiltinNodeKind(v___x_91_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2____boxed(lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_();
v_res_95_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_95_, 0, _res.v0);
}
return v_res_95_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_97_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
return v___x_97_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v_tag_101_; 
v___x_99_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_);
v___x_100_ = lean_st_mk_ref(v___x_99_);
v_tag_101_ = 0;
struct lean_results_1 _res = {v___x_100_, v_tag_101_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2____boxed(lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_();
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(lean_object* v_catName_106_){
_start:
{
lean_object* v___x_107_; uint8_t v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; uint8_t v_tag_113_; 
v___x_107_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__0));
v___x_108_ = 1;
v___x_109_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_catName_106_, v___x_108_);
v___x_110_ = lean_string_append(v___x_107_, v___x_109_);
lean_dec_ref(v___x_109_);
v___x_111_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__1));
v___x_112_ = lean_string_append(v___x_110_, v___x_111_);
v_tag_113_ = 0;
struct lean_results_1 _res = {v___x_112_, v_tag_113_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___boxed(lean_object* v_catName_114_){
_start:
{
lean_object* v_res_115_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(v_catName_114_);
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
return v_res_115_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined(lean_object* v_00_u03b1_116_, lean_object* v_catName_117_){
_start:
{
return l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(v_catName_117_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___boxed(lean_object* v_00_u03b1_120_, lean_object* v_catName_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined(v_00_u03b1_120_, v_catName_121_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_123_, lean_object* v_x_124_, lean_object* v_x_125_, lean_object* v_x_126_){
_start:
{
lean_object* v_ks_127_; lean_object* v_vs_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_152_; 
v_ks_127_ = lean_ctor_get(v_x_123_, 0);
v_vs_128_ = lean_ctor_get(v_x_123_, 1);
v_isSharedCheck_152_ = !lean_is_exclusive(v_x_123_);
if (v_isSharedCheck_152_ == 0)
{
v___x_130_ = v_x_123_;
v_isShared_131_ = v_isSharedCheck_152_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_vs_128_);
lean_inc(v_ks_127_);
lean_dec(v_x_123_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_152_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_132_; uint8_t v___x_133_; 
v___x_132_ = lean_array_get_size(v_ks_127_);
v___x_133_ = lean_nat_dec_lt(v_x_124_, v___x_132_);
if (v___x_133_ == 0)
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_137_; 
lean_dec(v_x_124_);
v___x_134_ = lean_array_push(v_ks_127_, v_x_125_);
v___x_135_ = lean_array_push(v_vs_128_, v_x_126_);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 1, v___x_135_);
lean_ctor_set(v___x_130_, 0, v___x_134_);
v___x_137_ = v___x_130_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v___x_134_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v___x_135_);
v___x_137_ = v_reuseFailAlloc_138_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
return v___x_137_;
}
}
else
{
lean_object* v_k_x27_139_; uint8_t v___x_140_; 
v_k_x27_139_ = lean_array_fget_borrowed(v_ks_127_, v_x_124_);
v___x_140_ = lean_name_eq(v_x_125_, v_k_x27_139_);
if (v___x_140_ == 0)
{
lean_object* v___x_142_; 
if (v_isShared_131_ == 0)
{
v___x_142_ = v___x_130_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_ks_127_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v_vs_128_);
v___x_142_ = v_reuseFailAlloc_146_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = lean_unsigned_to_nat(1u);
v___x_144_ = lean_nat_add(v_x_124_, v___x_143_);
lean_dec(v_x_124_);
v_x_123_ = v___x_142_;
v_x_124_ = v___x_144_;
goto _start;
}
}
else
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_150_; 
v___x_147_ = lean_array_fset(v_ks_127_, v_x_124_, v_x_125_);
v___x_148_ = lean_array_fset(v_vs_128_, v_x_124_, v_x_126_);
lean_dec(v_x_124_);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 1, v___x_148_);
lean_ctor_set(v___x_130_, 0, v___x_147_);
v___x_150_ = v___x_130_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v___x_148_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4___redArg(lean_object* v_n_153_, lean_object* v_k_154_, lean_object* v_v_155_){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_156_ = lean_unsigned_to_nat(0u);
v___x_157_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5___redArg(v_n_153_, v___x_156_, v_k_154_, v_v_155_);
return v___x_157_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(lean_object* v_x_159_, size_t v_x_160_, size_t v_x_161_, lean_object* v_x_162_, lean_object* v_x_163_){
_start:
{
if (lean_ptr_tag(v_x_159_) == 0)
{
lean_object* v_es_164_; size_t v___x_165_; size_t v___x_166_; lean_object* v_j_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v_es_164_ = lean_ctor_get(v_x_159_, 0);
v___x_165_ = ((size_t)31ULL);
v___x_166_ = lean_usize_land(v_x_160_, v___x_165_);
v_j_167_ = lean_usize_to_nat(v___x_166_);
v___x_168_ = lean_array_get_size(v_es_164_);
v___x_169_ = lean_nat_dec_lt(v_j_167_, v___x_168_);
if (v___x_169_ == 0)
{
lean_dec(v_j_167_);
lean_dec(v_x_163_);
lean_dec(v_x_162_);
return v_x_159_;
}
else
{
lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_209_; 
lean_inc_ref(v_es_164_);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_159_);
if (v_isSharedCheck_209_ == 0)
{
lean_object* v_unused_210_; 
v_unused_210_ = lean_ctor_get(v_x_159_, 0);
lean_dec(v_unused_210_);
v___x_171_ = v_x_159_;
v_isShared_172_ = v_isSharedCheck_209_;
goto v_resetjp_170_;
}
else
{
lean_dec(v_x_159_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_209_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v_xs_173_; lean_object* v_v_174_; lean_object* v___x_175_; lean_object* v_xs_x27_176_; lean_object* v___y_178_; 
v_xs_173_ = lean_ensure_exclusive_array(v_es_164_);
v_v_174_ = lean_array_fget_borrowed(v_xs_173_, v_j_167_);
v___x_175_ = lean_box(0);
v_xs_x27_176_ = lean_array_fset_exclusive_no_dec(v_xs_173_, v_j_167_, v___x_175_);
switch(lean_obj_tag(v_v_174_))
{
case 0:
{
lean_object* v_key_183_; lean_object* v_val_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_194_; 
v_key_183_ = lean_ctor_get(v_v_174_, 0);
v_val_184_ = lean_ctor_get(v_v_174_, 1);
v_isSharedCheck_194_ = !lean_is_exclusive(v_v_174_);
if (v_isSharedCheck_194_ == 0)
{
v___x_186_ = v_v_174_;
v_isShared_187_ = v_isSharedCheck_194_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_val_184_);
lean_inc(v_key_183_);
lean_dec(v_v_174_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_194_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
uint8_t v___x_188_; 
v___x_188_ = lean_name_eq(v_x_162_, v_key_183_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___x_190_; 
lean_del_object(v___x_186_);
v___x_189_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_183_, v_val_184_, v_x_162_, v_x_163_);
v___x_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
v___y_178_ = v___x_190_;
goto v___jp_177_;
}
else
{
lean_object* v___x_192_; 
lean_dec(v_val_184_);
lean_dec(v_key_183_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 1, v_x_163_);
lean_ctor_set(v___x_186_, 0, v_x_162_);
v___x_192_ = v___x_186_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_x_162_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_x_163_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
v___y_178_ = v___x_192_;
goto v___jp_177_;
}
}
}
}
case 1:
{
lean_object* v_node_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_207_; 
v_node_195_ = lean_ctor_get(v_v_174_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v_v_174_);
if (v_isSharedCheck_207_ == 0)
{
v___x_197_ = v_v_174_;
v_isShared_198_ = v_isSharedCheck_207_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_node_195_);
lean_dec(v_v_174_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_207_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
size_t v___x_199_; size_t v___x_200_; size_t v___x_201_; size_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_199_ = ((size_t)5ULL);
v___x_200_ = lean_usize_shift_right(v_x_160_, v___x_199_);
v___x_201_ = ((size_t)1ULL);
v___x_202_ = lean_usize_add(v_x_161_, v___x_201_);
v___x_203_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_node_195_, v___x_200_, v___x_202_, v_x_162_, v_x_163_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 0, v___x_203_);
v___x_205_ = v___x_197_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
v___y_178_ = v___x_205_;
goto v___jp_177_;
}
}
}
case 2:
{
lean_object* v___x_208_; 
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v_x_162_);
lean_ctor_set(v___x_208_, 1, v_x_163_);
v___y_178_ = v___x_208_;
goto v___jp_177_;
}
default: LEAN_UNREACHABLE();
}
v___jp_177_:
{
lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_179_ = lean_array_fset(v_xs_x27_176_, v_j_167_, v___y_178_);
lean_dec(v_j_167_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 0, v___x_179_);
v___x_181_ = v___x_171_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_179_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
return v___x_181_;
}
}
}
}
}
else
{
lean_object* v_ks_211_; lean_object* v_vs_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_230_; 
v_ks_211_ = lean_ctor_get(v_x_159_, 0);
v_vs_212_ = lean_ctor_get(v_x_159_, 1);
v_isSharedCheck_230_ = !lean_is_exclusive(v_x_159_);
if (v_isSharedCheck_230_ == 0)
{
v___x_214_ = v_x_159_;
v_isShared_215_ = v_isSharedCheck_230_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_vs_212_);
lean_inc(v_ks_211_);
lean_dec(v_x_159_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_230_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_217_; 
if (v_isShared_215_ == 0)
{
v___x_217_ = v___x_214_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_ks_211_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_vs_212_);
v___x_217_ = v_reuseFailAlloc_229_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v_newNode_218_; size_t v___x_219_; uint8_t v___x_220_; 
v_newNode_218_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4___redArg(v___x_217_, v_x_162_, v_x_163_);
v___x_219_ = ((size_t)7ULL);
v___x_220_ = lean_usize_dec_le(v___x_219_, v_x_161_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_221_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_218_);
v___x_222_ = lean_unsigned_to_nat(4u);
v___x_223_ = lean_nat_dec_lt(v___x_221_, v___x_222_);
lean_dec(v___x_221_);
if (v___x_223_ == 0)
{
lean_object* v_ks_224_; lean_object* v_vs_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v_ks_224_ = lean_ctor_get(v_newNode_218_, 0);
lean_inc_ref(v_ks_224_);
v_vs_225_ = lean_ctor_get(v_newNode_218_, 1);
lean_inc_ref(v_vs_225_);
lean_dec_ref(v_newNode_218_);
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0);
v___x_228_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(v_x_161_, v_ks_224_, v_vs_225_, v___x_226_, v___x_227_);
lean_dec_ref(v_vs_225_);
lean_dec_ref(v_ks_224_);
return v___x_228_;
}
else
{
return v_newNode_218_;
}
}
else
{
return v_newNode_218_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(size_t v_depth_231_, lean_object* v_keys_232_, lean_object* v_vals_233_, lean_object* v_i_234_, lean_object* v_entries_235_){
_start:
{
lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_236_ = lean_array_get_size(v_keys_232_);
v___x_237_ = lean_nat_dec_lt(v_i_234_, v___x_236_);
if (v___x_237_ == 0)
{
lean_dec(v_i_234_);
return v_entries_235_;
}
else
{
lean_object* v_k_238_; lean_object* v_v_239_; uint64_t v___y_241_; 
v_k_238_ = lean_array_fget_borrowed(v_keys_232_, v_i_234_);
v_v_239_ = lean_array_fget_borrowed(v_vals_233_, v_i_234_);
if (lean_obj_tag(v_k_238_) == 0)
{
uint64_t v___x_252_; 
v___x_252_ = 1723ULL;
v___y_241_ = v___x_252_;
goto v___jp_240_;
}
else
{
uint64_t v_hash_253_; 
v_hash_253_ = lean_ctor_get_uint64(v_k_238_, sizeof(void*)*2);
v___y_241_ = v_hash_253_;
goto v___jp_240_;
}
v___jp_240_:
{
size_t v_h_242_; size_t v___x_243_; lean_object* v___x_244_; size_t v___x_245_; size_t v___x_246_; size_t v___x_247_; size_t v_h_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v_h_242_ = lean_uint64_to_usize(v___y_241_);
v___x_243_ = ((size_t)5ULL);
v___x_244_ = lean_unsigned_to_nat(1u);
v___x_245_ = ((size_t)1ULL);
v___x_246_ = lean_usize_sub(v_depth_231_, v___x_245_);
v___x_247_ = lean_usize_mul(v___x_243_, v___x_246_);
v_h_248_ = lean_usize_shift_right(v_h_242_, v___x_247_);
v___x_249_ = lean_nat_add(v_i_234_, v___x_244_);
lean_dec(v_i_234_);
lean_inc(v_v_239_);
lean_inc(v_k_238_);
v___x_250_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_entries_235_, v_h_248_, v_depth_231_, v_k_238_, v_v_239_);
v_i_234_ = v___x_249_;
v_entries_235_ = v___x_250_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_254_, lean_object* v_keys_255_, lean_object* v_vals_256_, lean_object* v_i_257_, lean_object* v_entries_258_){
_start:
{
size_t v_depth_boxed_259_; lean_object* v_res_260_; 
v_depth_boxed_259_ = lean_unbox_usize(v_depth_254_);
lean_dec(v_depth_254_);
v_res_260_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(v_depth_boxed_259_, v_keys_255_, v_vals_256_, v_i_257_, v_entries_258_);
lean_dec_ref(v_vals_256_);
lean_dec_ref(v_keys_255_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___boxed(lean_object* v_x_261_, lean_object* v_x_262_, lean_object* v_x_263_, lean_object* v_x_264_, lean_object* v_x_265_){
_start:
{
size_t v_x_510__boxed_266_; size_t v_x_511__boxed_267_; lean_object* v_res_268_; 
v_x_510__boxed_266_ = lean_unbox_usize(v_x_262_);
lean_dec(v_x_262_);
v_x_511__boxed_267_ = lean_unbox_usize(v_x_263_);
lean_dec(v_x_263_);
v_res_268_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_x_261_, v_x_510__boxed_266_, v_x_511__boxed_267_, v_x_264_, v_x_265_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(lean_object* v_x_269_, lean_object* v_x_270_, lean_object* v_x_271_){
_start:
{
uint64_t v___y_273_; 
if (lean_obj_tag(v_x_270_) == 0)
{
uint64_t v___x_277_; 
v___x_277_ = 1723ULL;
v___y_273_ = v___x_277_;
goto v___jp_272_;
}
else
{
uint64_t v_hash_278_; 
v_hash_278_ = lean_ctor_get_uint64(v_x_270_, sizeof(void*)*2);
v___y_273_ = v_hash_278_;
goto v___jp_272_;
}
v___jp_272_:
{
size_t v___x_274_; size_t v___x_275_; lean_object* v___x_276_; 
v___x_274_ = lean_uint64_to_usize(v___y_273_);
v___x_275_ = ((size_t)1ULL);
v___x_276_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_x_269_, v___x_274_, v___x_275_, v_x_270_, v_x_271_);
return v___x_276_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_279_, lean_object* v_k_280_, uint8_t v_miss_281_, size_t v_i_282_){
_start:
{
size_t v___x_283_; uint8_t v___x_284_; 
v___x_283_ = lean_array_size(v_keys_279_);
v___x_284_ = lean_usize_dec_lt(v_i_282_, v___x_283_);
if (v___x_284_ == 0)
{
return v_miss_281_;
}
else
{
lean_object* v_key_285_; uint8_t v___x_286_; 
v_key_285_ = lean_array_uget_borrowed(v_keys_279_, v_i_282_);
v___x_286_ = lean_name_eq(v_k_280_, v_key_285_);
if (v___x_286_ == 0)
{
size_t v___x_287_; size_t v___x_288_; 
v___x_287_ = ((size_t)1ULL);
v___x_288_ = lean_usize_add(v_i_282_, v___x_287_);
v_i_282_ = v___x_288_;
goto _start;
}
else
{
return v___x_286_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_290_, lean_object* v_k_291_, lean_object* v_miss_292_, lean_object* v_i_293_){
_start:
{
uint8_t v_miss_boxed_294_; size_t v_i_boxed_295_; uint8_t v_res_296_; lean_object* v_r_297_; 
v_miss_boxed_294_ = lean_unbox(v_miss_292_);
v_i_boxed_295_ = lean_unbox_usize(v_i_293_);
lean_dec(v_i_293_);
v_res_296_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(v_keys_290_, v_k_291_, v_miss_boxed_294_, v_i_boxed_295_);
lean_dec(v_k_291_);
lean_dec_ref(v_keys_290_);
v_r_297_ = lean_box(v_res_296_);
return v_r_297_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(lean_object* v_x_298_, size_t v_x_299_, lean_object* v_x_300_){
_start:
{
if (lean_ptr_tag(v_x_298_) == 0)
{
lean_object* v_es_301_; lean_object* v___x_302_; size_t v___x_303_; size_t v___x_304_; lean_object* v_j_305_; lean_object* v___x_306_; 
v_es_301_ = lean_ctor_get(v_x_298_, 0);
v___x_302_ = lean_box(2);
v___x_303_ = ((size_t)31ULL);
v___x_304_ = lean_usize_land(v_x_299_, v___x_303_);
v_j_305_ = lean_usize_to_nat(v___x_304_);
v___x_306_ = lean_array_get_borrowed(v___x_302_, v_es_301_, v_j_305_);
lean_dec(v_j_305_);
switch(lean_obj_tag(v___x_306_))
{
case 0:
{
lean_object* v_key_307_; uint8_t v___x_308_; 
v_key_307_ = lean_ctor_get(v___x_306_, 0);
v___x_308_ = lean_name_eq(v_x_300_, v_key_307_);
return v___x_308_;
}
case 1:
{
lean_object* v_node_309_; size_t v___x_310_; size_t v___x_311_; 
v_node_309_ = lean_ctor_get(v___x_306_, 0);
v___x_310_ = ((size_t)5ULL);
v___x_311_ = lean_usize_shift_right(v_x_299_, v___x_310_);
v_x_298_ = v_node_309_;
v_x_299_ = v___x_311_;
goto _start;
}
case 2:
{
uint8_t v___x_313_; 
v___x_313_ = 0;
return v___x_313_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_314_; uint8_t v___x_315_; size_t v_i_316_; uint8_t v___x_317_; 
v_ks_314_ = lean_ctor_get(v_x_298_, 0);
v___x_315_ = 0;
v_i_316_ = ((size_t)0ULL);
v___x_317_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(v_ks_314_, v_x_300_, v___x_315_, v_i_316_);
return v___x_317_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg___boxed(lean_object* v_x_318_, lean_object* v_x_319_, lean_object* v_x_320_){
_start:
{
size_t v_x_696__boxed_321_; uint8_t v_res_322_; lean_object* v_r_323_; 
v_x_696__boxed_321_ = lean_unbox_usize(v_x_319_);
lean_dec(v_x_319_);
v_res_322_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(v_x_318_, v_x_696__boxed_321_, v_x_320_);
lean_dec(v_x_320_);
lean_dec_ref(v_x_318_);
v_r_323_ = lean_box(v_res_322_);
return v_r_323_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(lean_object* v_x_324_, lean_object* v_x_325_){
_start:
{
uint64_t v___y_327_; 
if (lean_obj_tag(v_x_325_) == 0)
{
uint64_t v___x_330_; 
v___x_330_ = 1723ULL;
v___y_327_ = v___x_330_;
goto v___jp_326_;
}
else
{
uint64_t v_hash_331_; 
v_hash_331_ = lean_ctor_get_uint64(v_x_325_, sizeof(void*)*2);
v___y_327_ = v_hash_331_;
goto v___jp_326_;
}
v___jp_326_:
{
size_t v___x_328_; uint8_t v___x_329_; 
v___x_328_ = lean_uint64_to_usize(v___y_327_);
v___x_329_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(v_x_324_, v___x_328_, v_x_325_);
return v___x_329_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg___boxed(lean_object* v_x_332_, lean_object* v_x_333_){
_start:
{
uint8_t v_res_334_; lean_object* v_r_335_; 
v_res_334_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_x_332_, v_x_333_);
lean_dec(v_x_333_);
lean_dec_ref(v_x_332_);
v_r_335_ = lean_box(v_res_334_);
return v_r_335_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore(lean_object* v_categories_336_, lean_object* v_catName_337_, lean_object* v_initial_338_){
_start:
{
uint8_t v___x_339_; 
v___x_339_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_categories_336_, v_catName_337_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; uint8_t v_tag_341_; 
v___x_340_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_336_, v_catName_337_, v_initial_338_);
v_tag_341_ = 1;
struct lean_results_1 _res = {v___x_340_, v_tag_341_};
return _res;
}
else
{
lean_dec_ref(v_initial_338_);
lean_dec_ref(v_categories_336_);
return l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(v_catName_337_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore___boxed(lean_object* v_categories_344_, lean_object* v_catName_345_, lean_object* v_initial_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore(v_categories_344_, v_catName_345_, v_initial_346_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
return v_res_347_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0(lean_object* v_00_u03b2_348_, lean_object* v_x_349_, lean_object* v_x_350_){
_start:
{
uint8_t v___x_351_; 
v___x_351_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_x_349_, v_x_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___boxed(lean_object* v_00_u03b2_352_, lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
uint8_t v_res_355_; lean_object* v_r_356_; 
v_res_355_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0(v_00_u03b2_352_, v_x_353_, v_x_354_);
lean_dec(v_x_354_);
lean_dec_ref(v_x_353_);
v_r_356_ = lean_box(v_res_355_);
return v_r_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1(lean_object* v_00_u03b2_357_, lean_object* v_x_358_, lean_object* v_x_359_, lean_object* v_x_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_x_358_, v_x_359_, v_x_360_);
return v___x_361_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0(lean_object* v_00_u03b2_362_, lean_object* v_x_363_, size_t v_x_364_, lean_object* v_x_365_){
_start:
{
uint8_t v___x_366_; 
v___x_366_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(v_x_363_, v_x_364_, v_x_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___boxed(lean_object* v_00_u03b2_367_, lean_object* v_x_368_, lean_object* v_x_369_, lean_object* v_x_370_){
_start:
{
size_t v_x_782__boxed_371_; uint8_t v_res_372_; lean_object* v_r_373_; 
v_x_782__boxed_371_ = lean_unbox_usize(v_x_369_);
lean_dec(v_x_369_);
v_res_372_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0(v_00_u03b2_367_, v_x_368_, v_x_782__boxed_371_, v_x_370_);
lean_dec(v_x_370_);
lean_dec_ref(v_x_368_);
v_r_373_ = lean_box(v_res_372_);
return v_r_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2(lean_object* v_00_u03b2_374_, lean_object* v_x_375_, size_t v_x_376_, size_t v_x_377_, lean_object* v_x_378_, lean_object* v_x_379_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_x_375_, v_x_376_, v_x_377_, v_x_378_, v_x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___boxed(lean_object* v_00_u03b2_381_, lean_object* v_x_382_, lean_object* v_x_383_, lean_object* v_x_384_, lean_object* v_x_385_, lean_object* v_x_386_){
_start:
{
size_t v_x_793__boxed_387_; size_t v_x_794__boxed_388_; lean_object* v_res_389_; 
v_x_793__boxed_387_ = lean_unbox_usize(v_x_383_);
lean_dec(v_x_383_);
v_x_794__boxed_388_ = lean_unbox_usize(v_x_384_);
lean_dec(v_x_384_);
v_res_389_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2(v_00_u03b2_381_, v_x_382_, v_x_793__boxed_387_, v_x_794__boxed_388_, v_x_385_, v_x_386_);
return v_res_389_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_390_, lean_object* v_keys_391_, lean_object* v_vals_392_, lean_object* v_heq_393_, lean_object* v_k_394_, uint8_t v_miss_395_, size_t v_i_396_){
_start:
{
uint8_t v___x_397_; 
v___x_397_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(v_keys_391_, v_k_394_, v_miss_395_, v_i_396_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_398_, lean_object* v_keys_399_, lean_object* v_vals_400_, lean_object* v_heq_401_, lean_object* v_k_402_, lean_object* v_miss_403_, lean_object* v_i_404_){
_start:
{
uint8_t v_miss_boxed_405_; size_t v_i_boxed_406_; uint8_t v_res_407_; lean_object* v_r_408_; 
v_miss_boxed_405_ = lean_unbox(v_miss_403_);
v_i_boxed_406_ = lean_unbox_usize(v_i_404_);
lean_dec(v_i_404_);
v_res_407_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1(v_00_u03b2_398_, v_keys_399_, v_vals_400_, v_heq_401_, v_k_402_, v_miss_boxed_405_, v_i_boxed_406_);
lean_dec(v_k_402_);
lean_dec_ref(v_vals_400_);
lean_dec_ref(v_keys_399_);
v_r_408_ = lean_box(v_res_407_);
return v_r_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_409_, lean_object* v_n_410_, lean_object* v_k_411_, lean_object* v_v_412_){
_start:
{
lean_object* v___x_413_; 
v___x_413_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4___redArg(v_n_410_, v_k_411_, v_v_412_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_414_, size_t v_depth_415_, lean_object* v_keys_416_, lean_object* v_vals_417_, lean_object* v_heq_418_, lean_object* v_i_419_, lean_object* v_entries_420_){
_start:
{
lean_object* v___x_421_; 
v___x_421_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(v_depth_415_, v_keys_416_, v_vals_417_, v_i_419_, v_entries_420_);
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_422_, lean_object* v_depth_423_, lean_object* v_keys_424_, lean_object* v_vals_425_, lean_object* v_heq_426_, lean_object* v_i_427_, lean_object* v_entries_428_){
_start:
{
size_t v_depth_boxed_429_; lean_object* v_res_430_; 
v_depth_boxed_429_ = lean_unbox_usize(v_depth_423_);
lean_dec(v_depth_423_);
v_res_430_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5(v_00_u03b2_422_, v_depth_boxed_429_, v_keys_424_, v_vals_425_, v_heq_426_, v_i_427_, v_entries_428_);
lean_dec_ref(v_vals_425_);
lean_dec_ref(v_keys_424_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_431_, lean_object* v_x_432_, lean_object* v_x_433_, lean_object* v_x_434_, lean_object* v_x_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5___redArg(v_x_432_, v_x_433_, v_x_434_, v_x_435_);
return v___x_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(lean_object* v_e_437_){
_start:
{
if (lean_ptr_tag(v_e_437_) == 0)
{
lean_object* v_a_439_; lean_object* v___x_440_; uint8_t v_tag_441_; 
v_a_439_ = lean_ctor_get(v_e_437_, 0);
lean_inc(v_a_439_);
lean_dec_ref_known(v_e_437_, 1);
v___x_440_ = lean_mk_io_user_error(v_a_439_);
v_tag_441_ = 1;
struct lean_results_1 _res = {v___x_440_, v_tag_441_};
return _res;
}
else
{
lean_object* v_a_442_; uint8_t v_tag_443_; 
v_a_442_ = lean_ctor_get(v_e_437_, 0);
lean_inc(v_a_442_);
lean_dec_ref_known(v_e_437_, 1);
v_tag_443_ = 0;
struct lean_results_1 _res = {v_a_442_, v_tag_443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg___boxed(lean_object* v_e_444_, lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v_e_444_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0(lean_object* v_00_u03b1_447_, lean_object* v_e_448_){
_start:
{
return l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v_e_448_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___boxed(lean_object* v_00_u03b1_452_, lean_object* v_e_453_, lean_object* v_a_454_){
_start:
{
lean_object* v_res_455_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0(v_00_u03b1_452_, v_e_453_);
v_res_455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_455_, 0, _res.v0);
}
return v_res_455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory(lean_object* v_catName_459_, lean_object* v_declName_460_, uint8_t v_behavior_461_){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___y_469_; uint8_t v___y_470_; 
v___x_463_ = l_Lean_Parser_builtinParserCategoriesRef;
v___x_464_ = lean_st_ref_get(v___x_463_);
v___x_465_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_466_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0));
v___x_467_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_467_, 0, v_declName_460_);
lean_ctor_set(v___x_467_, 1, v___x_465_);
lean_ctor_set(v___x_467_, 2, v___x_466_);
lean_ctor_set_uint8(v___x_467_, sizeof(void*)*3, v_behavior_461_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore(v___x_464_, v_catName_459_, v___x_467_);
v___x_468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_468_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_468_);
v___y_469_ = _res.v0;
v___y_470_ = _res.v1;
}
if (v___y_470_ == 0)
{
lean_object* v___x_471_; lean_object* v___x_472_; uint8_t v_tag_473_; 
v___x_471_ = lean_box(0);
v___x_472_ = lean_st_ref_swap(v___x_463_, v___y_469_);
lean_dec(v___x_472_);
v_tag_473_ = 0;
struct lean_results_1 _res = {v___x_471_, v_tag_473_};
return _res;
}
else
{
uint8_t v_tag_474_; 
v_tag_474_ = 1;
struct lean_results_1 _res = {v___y_469_, v_tag_474_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___boxed(lean_object* v_catName_475_, lean_object* v_declName_476_, lean_object* v_behavior_477_, lean_object* v_a_478_){
_start:
{
uint8_t v_behavior_boxed_479_; lean_object* v_res_480_; 
v_behavior_boxed_479_ = lean_unbox(v_behavior_477_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory(v_catName_475_, v_declName_476_, v_behavior_boxed_479_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___redArg(lean_object* v_x_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = lean_obj_tag_nat(v_x_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___redArg___boxed(lean_object* v_x_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Lean_Parser_AliasValue_ctorIdx___impl___redArg(v_x_483_);
lean_dec_ref(v_x_483_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl(lean_object* v_00_u03b1_485_, lean_object* v_x_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = lean_obj_tag_nat(v_x_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___boxed(lean_object* v_00_u03b1_488_, lean_object* v_x_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l_Lean_Parser_AliasValue_ctorIdx___impl(v_00_u03b1_488_, v_x_489_);
lean_dec_ref(v_x_489_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim___redArg(lean_object* v_t_491_, lean_object* v_k_492_){
_start:
{
lean_object* v_p_493_; lean_object* v___x_494_; 
v_p_493_ = lean_ctor_get(v_t_491_, 0);
lean_inc(v_p_493_);
lean_dec_ref(v_t_491_);
v___x_494_ = lean_apply_1(v_k_492_, v_p_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim(lean_object* v_00_u03b1_495_, lean_object* v_motive_496_, lean_object* v_ctorIdx_497_, lean_object* v_t_498_, lean_object* v_h_499_, lean_object* v_k_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_498_, v_k_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim___boxed(lean_object* v_00_u03b1_502_, lean_object* v_motive_503_, lean_object* v_ctorIdx_504_, lean_object* v_t_505_, lean_object* v_h_506_, lean_object* v_k_507_){
_start:
{
lean_object* v_res_508_; 
v_res_508_ = l_Lean_Parser_AliasValue_ctorElim(v_00_u03b1_502_, v_motive_503_, v_ctorIdx_504_, v_t_505_, v_h_506_, v_k_507_);
lean_dec(v_ctorIdx_504_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_const_elim___redArg(lean_object* v_t_509_, lean_object* v_const_510_){
_start:
{
lean_object* v___x_511_; 
v___x_511_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_509_, v_const_510_);
return v___x_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_const_elim(lean_object* v_00_u03b1_512_, lean_object* v_motive_513_, lean_object* v_t_514_, lean_object* v_h_515_, lean_object* v_const_516_){
_start:
{
lean_object* v___x_517_; 
v___x_517_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_514_, v_const_516_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_unary_elim___redArg(lean_object* v_t_518_, lean_object* v_unary_519_){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_518_, v_unary_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_unary_elim(lean_object* v_00_u03b1_521_, lean_object* v_motive_522_, lean_object* v_t_523_, lean_object* v_h_524_, lean_object* v_unary_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_523_, v_unary_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_binary_elim___redArg(lean_object* v_t_527_, lean_object* v_binary_528_){
_start:
{
lean_object* v___x_529_; 
v___x_529_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_527_, v_binary_528_);
return v___x_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_binary_elim(lean_object* v_00_u03b1_530_, lean_object* v_motive_531_, lean_object* v_t_532_, lean_object* v_h_533_, lean_object* v_binary_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_532_, v_binary_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorIdx___impl(lean_object* v_x_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = lean_obj_tag_nat(v_x_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorIdx___impl___boxed(lean_object* v_x_538_){
_start:
{
lean_object* v_res_539_; 
v_res_539_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorIdx___impl(v_x_538_);
lean_dec_ref(v_x_538_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(lean_object* v_t_540_, lean_object* v_k_541_){
_start:
{
switch(lean_ptr_tag(v_t_540_))
{
case 0:
{
lean_object* v_val_542_; lean_object* v___x_543_; 
v_val_542_ = lean_ctor_get(v_t_540_, 0);
lean_inc_ref(v_val_542_);
lean_dec_ref_known(v_t_540_, 1);
v___x_543_ = lean_apply_1(v_k_541_, v_val_542_);
return v___x_543_;
}
case 1:
{
lean_object* v_val_544_; lean_object* v___x_545_; 
v_val_544_ = lean_ctor_get(v_t_540_, 0);
lean_inc(v_val_544_);
lean_dec_ref_known(v_t_540_, 1);
v___x_545_ = lean_apply_1(v_k_541_, v_val_544_);
return v___x_545_;
}
case 2:
{
lean_object* v_catName_546_; lean_object* v_declName_547_; uint8_t v_behavior_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v_catName_546_ = lean_ctor_get(v_t_540_, 0);
lean_inc(v_catName_546_);
v_declName_547_ = lean_ctor_get(v_t_540_, 1);
lean_inc(v_declName_547_);
v_behavior_548_ = lean_ctor_get_uint8(v_t_540_, sizeof(void*)*2);
lean_dec_ref_known(v_t_540_, 2);
v___x_549_ = lean_box(v_behavior_548_);
v___x_550_ = lean_apply_3(v_k_541_, v_catName_546_, v_declName_547_, v___x_549_);
return v___x_550_;
}
case 3:
{
lean_object* v_catName_551_; lean_object* v_declName_552_; uint8_t v_leading_553_; lean_object* v_firstTokens_554_; lean_object* v_prio_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v_catName_551_ = lean_ctor_get(v_t_540_, 0);
lean_inc(v_catName_551_);
v_declName_552_ = lean_ctor_get(v_t_540_, 1);
lean_inc(v_declName_552_);
v_leading_553_ = lean_ctor_get_uint8(v_t_540_, sizeof(void*)*4);
v_firstTokens_554_ = lean_ctor_get(v_t_540_, 2);
lean_inc(v_firstTokens_554_);
v_prio_555_ = lean_ctor_get(v_t_540_, 3);
lean_inc(v_prio_555_);
lean_dec_ref_known(v_t_540_, 4);
v___x_556_ = lean_box(v_leading_553_);
v___x_557_ = lean_apply_5(v_k_541_, v_catName_551_, v_declName_552_, v___x_556_, v_firstTokens_554_, v_prio_555_);
return v___x_557_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim(lean_object* v_motive_558_, lean_object* v_ctorIdx_559_, lean_object* v_t_560_, lean_object* v_h_561_, lean_object* v_k_562_){
_start:
{
lean_object* v___x_563_; 
v___x_563_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_560_, v_k_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___boxed(lean_object* v_motive_564_, lean_object* v_ctorIdx_565_, lean_object* v_t_566_, lean_object* v_h_567_, lean_object* v_k_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim(v_motive_564_, v_ctorIdx_565_, v_t_566_, v_h_567_, v_k_568_);
lean_dec(v_ctorIdx_565_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_token_elim___redArg(lean_object* v_t_570_, lean_object* v_token_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_570_, v_token_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_token_elim(lean_object* v_motive_573_, lean_object* v_t_574_, lean_object* v_h_575_, lean_object* v_token_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_574_, v_token_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_kind_elim___redArg(lean_object* v_t_578_, lean_object* v_kind_579_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_578_, v_kind_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_kind_elim(lean_object* v_motive_581_, lean_object* v_t_582_, lean_object* v_h_583_, lean_object* v_kind_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_582_, v_kind_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_category_elim___redArg(lean_object* v_t_586_, lean_object* v_category_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_586_, v_category_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_category_elim(lean_object* v_motive_589_, lean_object* v_t_590_, lean_object* v_h_591_, lean_object* v_category_592_){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_590_, v_category_592_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_parser_elim___redArg(lean_object* v_t_594_, lean_object* v_parser_595_){
_start:
{
lean_object* v___x_596_; 
v___x_596_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_594_, v_parser_595_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_parser_elim(lean_object* v_motive_597_, lean_object* v_t_598_, lean_object* v_h_599_, lean_object* v_parser_600_){
_start:
{
lean_object* v___x_601_; 
v___x_601_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_598_, v_parser_600_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorIdx___impl(lean_object* v_x_607_){
_start:
{
lean_object* v___x_608_; 
v___x_608_ = lean_obj_tag_nat(v_x_607_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorIdx___impl___boxed(lean_object* v_x_609_){
_start:
{
lean_object* v_res_610_; 
v_res_610_ = l_Lean_Parser_ParserExtension_Entry_ctorIdx___impl(v_x_609_);
lean_dec_ref(v_x_609_);
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(lean_object* v_t_611_, lean_object* v_k_612_){
_start:
{
switch(lean_ptr_tag(v_t_611_))
{
case 0:
{
lean_object* v_val_613_; lean_object* v___x_614_; 
v_val_613_ = lean_ctor_get(v_t_611_, 0);
lean_inc_ref(v_val_613_);
lean_dec_ref_known(v_t_611_, 1);
v___x_614_ = lean_apply_1(v_k_612_, v_val_613_);
return v___x_614_;
}
case 1:
{
lean_object* v_val_615_; lean_object* v___x_616_; 
v_val_615_ = lean_ctor_get(v_t_611_, 0);
lean_inc(v_val_615_);
lean_dec_ref_known(v_t_611_, 1);
v___x_616_ = lean_apply_1(v_k_612_, v_val_615_);
return v___x_616_;
}
case 2:
{
lean_object* v_catName_617_; lean_object* v_declName_618_; uint8_t v_behavior_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v_catName_617_ = lean_ctor_get(v_t_611_, 0);
lean_inc(v_catName_617_);
v_declName_618_ = lean_ctor_get(v_t_611_, 1);
lean_inc(v_declName_618_);
v_behavior_619_ = lean_ctor_get_uint8(v_t_611_, sizeof(void*)*2);
lean_dec_ref_known(v_t_611_, 2);
v___x_620_ = lean_box(v_behavior_619_);
v___x_621_ = lean_apply_3(v_k_612_, v_catName_617_, v_declName_618_, v___x_620_);
return v___x_621_;
}
case 3:
{
lean_object* v_catName_622_; lean_object* v_declName_623_; uint8_t v_leading_624_; lean_object* v_p_625_; lean_object* v_prio_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v_catName_622_ = lean_ctor_get(v_t_611_, 0);
lean_inc(v_catName_622_);
v_declName_623_ = lean_ctor_get(v_t_611_, 1);
lean_inc(v_declName_623_);
v_leading_624_ = lean_ctor_get_uint8(v_t_611_, sizeof(void*)*4);
v_p_625_ = lean_ctor_get(v_t_611_, 2);
lean_inc_ref(v_p_625_);
v_prio_626_ = lean_ctor_get(v_t_611_, 3);
lean_inc(v_prio_626_);
lean_dec_ref_known(v_t_611_, 4);
v___x_627_ = lean_box(v_leading_624_);
v___x_628_ = lean_apply_5(v_k_612_, v_catName_622_, v_declName_623_, v___x_627_, v_p_625_, v_prio_626_);
return v___x_628_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim(lean_object* v_motive_629_, lean_object* v_ctorIdx_630_, lean_object* v_t_631_, lean_object* v_h_632_, lean_object* v_k_633_){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_631_, v_k_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim___boxed(lean_object* v_motive_635_, lean_object* v_ctorIdx_636_, lean_object* v_t_637_, lean_object* v_h_638_, lean_object* v_k_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Lean_Parser_ParserExtension_Entry_ctorElim(v_motive_635_, v_ctorIdx_636_, v_t_637_, v_h_638_, v_k_639_);
lean_dec(v_ctorIdx_636_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_token_elim___redArg(lean_object* v_t_641_, lean_object* v_token_642_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_641_, v_token_642_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_token_elim(lean_object* v_motive_644_, lean_object* v_t_645_, lean_object* v_h_646_, lean_object* v_token_647_){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_645_, v_token_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_kind_elim___redArg(lean_object* v_t_649_, lean_object* v_kind_650_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_649_, v_kind_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_kind_elim(lean_object* v_motive_652_, lean_object* v_t_653_, lean_object* v_h_654_, lean_object* v_kind_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_653_, v_kind_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_category_elim___redArg(lean_object* v_t_657_, lean_object* v_category_658_){
_start:
{
lean_object* v___x_659_; 
v___x_659_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_657_, v_category_658_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_category_elim(lean_object* v_motive_660_, lean_object* v_t_661_, lean_object* v_h_662_, lean_object* v_category_663_){
_start:
{
lean_object* v___x_664_; 
v___x_664_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_661_, v_category_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_parser_elim___redArg(lean_object* v_t_665_, lean_object* v_parser_666_){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_665_, v_parser_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_parser_elim(lean_object* v_motive_668_, lean_object* v_t_669_, lean_object* v_h_670_, lean_object* v_parser_671_){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_669_, v_parser_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_toOLeanEntry(lean_object* v_x_677_){
_start:
{
switch(lean_ptr_tag(v_x_677_))
{
case 0:
{
lean_object* v_val_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_685_; 
v_val_678_ = lean_ctor_get(v_x_677_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v_x_677_);
if (v_isSharedCheck_685_ == 0)
{
v___x_680_ = v_x_677_;
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_val_678_);
lean_dec(v_x_677_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_683_; 
if (v_isShared_681_ == 0)
{
v___x_683_ = v___x_680_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_val_678_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
case 1:
{
lean_object* v_val_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_693_; 
v_val_686_ = lean_ctor_get(v_x_677_, 0);
v_isSharedCheck_693_ = !lean_is_exclusive(v_x_677_);
if (v_isSharedCheck_693_ == 0)
{
v___x_688_ = v_x_677_;
v_isShared_689_ = v_isSharedCheck_693_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_val_686_);
lean_dec(v_x_677_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_693_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v___x_691_; 
if (v_isShared_689_ == 0)
{
v___x_691_ = v___x_688_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v_val_686_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
case 2:
{
lean_object* v_catName_694_; lean_object* v_declName_695_; uint8_t v_behavior_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_703_; 
v_catName_694_ = lean_ctor_get(v_x_677_, 0);
v_declName_695_ = lean_ctor_get(v_x_677_, 1);
v_behavior_696_ = lean_ctor_get_uint8(v_x_677_, sizeof(void*)*2);
v_isSharedCheck_703_ = !lean_is_exclusive(v_x_677_);
if (v_isSharedCheck_703_ == 0)
{
v___x_698_ = v_x_677_;
v_isShared_699_ = v_isSharedCheck_703_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_declName_695_);
lean_inc(v_catName_694_);
lean_dec(v_x_677_);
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
v_reuseFailAlloc_702_ = lean_alloc_ctor(2, 2, 1);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v_catName_694_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_declName_695_);
lean_ctor_set_uint8(v_reuseFailAlloc_702_, sizeof(void*)*2, v_behavior_696_);
v___x_701_ = v_reuseFailAlloc_702_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
return v___x_701_;
}
}
}
case 3:
{
lean_object* v_p_704_; lean_object* v_info_705_; lean_object* v_catName_706_; lean_object* v_declName_707_; uint8_t v_leading_708_; lean_object* v_prio_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_717_; 
v_p_704_ = lean_ctor_get(v_x_677_, 2);
v_info_705_ = lean_ctor_get(v_p_704_, 0);
lean_inc_ref(v_info_705_);
v_catName_706_ = lean_ctor_get(v_x_677_, 0);
v_declName_707_ = lean_ctor_get(v_x_677_, 1);
v_leading_708_ = lean_ctor_get_uint8(v_x_677_, sizeof(void*)*4);
v_prio_709_ = lean_ctor_get(v_x_677_, 3);
v_isSharedCheck_717_ = !lean_is_exclusive(v_x_677_);
if (v_isSharedCheck_717_ == 0)
{
lean_object* v_unused_718_; 
v_unused_718_ = lean_ctor_get(v_x_677_, 2);
lean_dec(v_unused_718_);
v___x_711_ = v_x_677_;
v_isShared_712_ = v_isSharedCheck_717_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_prio_709_);
lean_inc(v_declName_707_);
lean_inc(v_catName_706_);
lean_dec(v_x_677_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_717_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v_firstTokens_713_; lean_object* v___x_715_; 
v_firstTokens_713_ = lean_ctor_get(v_info_705_, 2);
lean_inc(v_firstTokens_713_);
lean_dec_ref(v_info_705_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 2, v_firstTokens_713_);
v___x_715_ = v___x_711_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(3, 4, 1);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_catName_706_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v_declName_707_);
lean_ctor_set(v_reuseFailAlloc_716_, 2, v_firstTokens_713_);
lean_ctor_set(v_reuseFailAlloc_716_, 3, v_prio_709_);
lean_ctor_set_uint8(v_reuseFailAlloc_716_, sizeof(void*)*4, v_leading_708_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
static lean_object* _init_l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_719_ = lean_box(1);
v___x_720_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_721_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_);
v___x_722_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
lean_ctor_set(v___x_722_, 1, v___x_720_);
lean_ctor_set(v___x_722_, 2, v___x_720_);
lean_ctor_set(v___x_722_, 3, v___x_719_);
return v___x_722_;
}
}
static lean_object* _init_l_Lean_Parser_ParserExtension_instInhabitedState_default(void){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = lean_obj_once(&l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0, &l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0_once, _init_l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0);
return v___x_723_;
}
}
static lean_object* _init_l_Lean_Parser_ParserExtension_instInhabitedState(void){
_start:
{
lean_object* v___x_724_; 
v___x_724_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
return v___x_724_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(lean_object* v_tokens_728_, lean_object* v_tk_729_){
_start:
{
lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_730_ = ((lean_object*)(l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__0));
v___x_731_ = lean_string_dec_eq(v_tk_729_, v___x_730_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_Data_Trie_find_x3f___redArg(v_tokens_728_, v_tk_729_);
if (!lean_is_scalar(v___x_732_))
{
uint8_t v_tag_735_; 
lean_dec_ref_known(v___x_732_, 1);
lean_dec_ref(v_tk_729_);
v_tag_735_ = 1;
struct lean_results_1 _res = {v_tokens_728_, v_tag_735_};
return _res;
}
else
{
lean_object* v___x_733_; uint8_t v_tag_734_; 
lean_inc_ref(v_tk_729_);
v___x_733_ = l_Lean_Data_Trie_insert___redArg(v_tokens_728_, v_tk_729_, v_tk_729_);
lean_dec_ref(v_tk_729_);
v_tag_734_ = 1;
struct lean_results_1 _res = {v___x_733_, v_tag_734_};
return _res;
}
}
else
{
lean_object* v___x_736_; 
lean_dec_ref(v_tk_729_);
lean_dec_ref(v_tokens_728_);
v___x_736_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_736_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_736_);
lean_dec_ref(v___x_736_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___boxed(lean_object* v_tokens_737_, lean_object* v_tk_738_){
_start:
{
lean_object* v_res_739_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(v_tokens_737_, v_tk_738_);
v_res_739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_739_, 0, _res.v0);
}
return v_res_739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_throwUnknownParserCategory___redArg(lean_object* v_catName_742_){
_start:
{
lean_object* v___x_743_; uint8_t v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v_tag_749_; 
v___x_743_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__0));
v___x_744_ = 1;
v___x_745_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_catName_742_, v___x_744_);
v___x_746_ = lean_string_append(v___x_743_, v___x_745_);
lean_dec_ref(v___x_745_);
v___x_747_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1));
v___x_748_ = lean_string_append(v___x_746_, v___x_747_);
v_tag_749_ = 0;
struct lean_results_1 _res = {v___x_748_, v_tag_749_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_throwUnknownParserCategory___redArg___boxed(lean_object* v_catName_750_){
_start:
{
lean_object* v_res_751_; 
{
struct lean_results_1 _res = l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_750_);
v_res_751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_751_, 0, _res.v0);
}
return v_res_751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_throwUnknownParserCategory(lean_object* v_00_u03b1_752_, lean_object* v_catName_753_){
_start:
{
return l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_753_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_throwUnknownParserCategory___boxed(lean_object* v_00_u03b1_756_, lean_object* v_catName_757_){
_start:
{
lean_object* v_res_758_; 
{
struct lean_results_1 _res = l_Lean_Parser_throwUnknownParserCategory(v_00_u03b1_756_, v_catName_757_);
v_res_758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_758_, 0, _res.v0);
}
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getCategory(lean_object* v_categories_761_, lean_object* v_catName_762_){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_763_ = ((lean_object*)(l_Lean_Parser_getCategory___closed__0));
v___x_764_ = ((lean_object*)(l_Lean_Parser_getCategory___closed__1));
v___x_765_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_763_, v___x_764_, v_categories_761_, v_catName_762_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getCategory___boxed(lean_object* v_categories_766_, lean_object* v_catName_767_){
_start:
{
lean_object* v_res_768_; 
v_res_768_ = l_Lean_Parser_getCategory(v_categories_766_, v_catName_767_);
lean_dec_ref(v_categories_766_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2(lean_object* v_as_770_){
_start:
{
lean_object* v___f_771_; lean_object* v___x_772_; 
v___f_771_ = ((lean_object*)(l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2___closed__0));
v___x_772_ = l_List_eraseDupsBy___redArg(v___f_771_, v_as_770_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Parser_addLeadingParser_spec__3(lean_object* v_p_773_, lean_object* v_prio_774_, lean_object* v_x_775_, lean_object* v_x_776_){
_start:
{
if (!lean_is_scalar(v_x_776_))
{
lean_object* v_head_777_; lean_object* v_tail_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_798_; 
v_head_777_ = lean_ctor_get(v_x_776_, 0);
v_tail_778_ = lean_ctor_get(v_x_776_, 1);
v_isSharedCheck_798_ = !lean_is_exclusive(v_x_776_);
if (v_isSharedCheck_798_ == 0)
{
v___x_780_ = v_x_776_;
v_isShared_781_ = v_isSharedCheck_798_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_tail_778_);
lean_inc(v_head_777_);
lean_dec(v_x_776_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_798_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v_leadingTable_782_; lean_object* v_leadingParsers_783_; lean_object* v_trailingTable_784_; lean_object* v_trailingParsers_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_797_; 
v_leadingTable_782_ = lean_ctor_get(v_x_775_, 0);
v_leadingParsers_783_ = lean_ctor_get(v_x_775_, 1);
v_trailingTable_784_ = lean_ctor_get(v_x_775_, 2);
v_trailingParsers_785_ = lean_ctor_get(v_x_775_, 3);
v_isSharedCheck_797_ = !lean_is_exclusive(v_x_775_);
if (v_isSharedCheck_797_ == 0)
{
v___x_787_ = v_x_775_;
v_isShared_788_ = v_isSharedCheck_797_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_trailingParsers_785_);
lean_inc(v_trailingTable_784_);
lean_inc(v_leadingParsers_783_);
lean_inc(v_leadingTable_782_);
lean_dec(v_x_775_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_797_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v___x_790_; 
lean_inc(v_prio_774_);
lean_inc_ref(v_p_773_);
if (v_isShared_781_ == 0)
{
lean_ctor_set_tag(v___x_780_, 0);
lean_ctor_set(v___x_780_, 1, v_prio_774_);
lean_ctor_set(v___x_780_, 0, v_p_773_);
v___x_790_ = v___x_780_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_p_773_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_prio_774_);
v___x_790_ = v_reuseFailAlloc_796_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
lean_object* v___x_791_; lean_object* v___x_793_; 
v___x_791_ = l_Lean_Parser_TokenMap_insert___redArg(v_leadingTable_782_, v_head_777_, v___x_790_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v___x_791_);
v___x_793_ = v___x_787_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_leadingParsers_783_);
lean_ctor_set(v_reuseFailAlloc_795_, 2, v_trailingTable_784_);
lean_ctor_set(v_reuseFailAlloc_795_, 3, v_trailingParsers_785_);
v___x_793_ = v_reuseFailAlloc_795_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
v_x_775_ = v___x_793_;
v_x_776_ = v_tail_778_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_prio_774_);
lean_dec_ref(v_p_773_);
return v_x_775_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_799_, lean_object* v_vals_800_, lean_object* v_k_801_, lean_object* v_miss_802_, size_t v_i_803_){
_start:
{
size_t v___x_804_; uint8_t v___x_805_; 
v___x_804_ = lean_array_size(v_keys_799_);
v___x_805_ = lean_usize_dec_lt(v_i_803_, v___x_804_);
if (v___x_805_ == 0)
{
lean_inc(v_miss_802_);
return v_miss_802_;
}
else
{
lean_object* v_key_806_; uint8_t v___x_807_; 
v_key_806_ = lean_array_uget_borrowed(v_keys_799_, v_i_803_);
v___x_807_ = lean_name_eq(v_k_801_, v_key_806_);
if (v___x_807_ == 0)
{
size_t v___x_808_; size_t v___x_809_; 
v___x_808_ = ((size_t)1ULL);
v___x_809_ = lean_usize_add(v_i_803_, v___x_808_);
v_i_803_ = v___x_809_;
goto _start;
}
else
{
lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_811_ = lean_array_uget_borrowed(v_vals_800_, v_i_803_);
lean_inc(v___x_811_);
v___x_812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_812_, 0, v___x_811_);
return v___x_812_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_813_, lean_object* v_vals_814_, lean_object* v_k_815_, lean_object* v_miss_816_, lean_object* v_i_817_){
_start:
{
size_t v_i_boxed_818_; lean_object* v_res_819_; 
v_i_boxed_818_ = lean_unbox_usize(v_i_817_);
lean_dec(v_i_817_);
v_res_819_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___redArg(v_keys_813_, v_vals_814_, v_k_815_, v_miss_816_, v_i_boxed_818_);
lean_dec(v_miss_816_);
lean_dec(v_k_815_);
lean_dec_ref(v_vals_814_);
lean_dec_ref(v_keys_813_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___redArg(lean_object* v_x_820_, size_t v_x_821_, lean_object* v_x_822_){
_start:
{
if (lean_ptr_tag(v_x_820_) == 0)
{
lean_object* v_es_823_; lean_object* v___x_824_; size_t v___x_825_; size_t v___x_826_; lean_object* v_j_827_; lean_object* v___x_828_; 
v_es_823_ = lean_ctor_get(v_x_820_, 0);
v___x_824_ = lean_box(2);
v___x_825_ = ((size_t)31ULL);
v___x_826_ = lean_usize_land(v_x_821_, v___x_825_);
v_j_827_ = lean_usize_to_nat(v___x_826_);
v___x_828_ = lean_array_get_borrowed(v___x_824_, v_es_823_, v_j_827_);
lean_dec(v_j_827_);
switch(lean_obj_tag(v___x_828_))
{
case 0:
{
lean_object* v_key_829_; lean_object* v_val_830_; uint8_t v___x_831_; 
v_key_829_ = lean_ctor_get(v___x_828_, 0);
v_val_830_ = lean_ctor_get(v___x_828_, 1);
v___x_831_ = lean_name_eq(v_x_822_, v_key_829_);
if (v___x_831_ == 0)
{
lean_object* v___x_832_; 
v___x_832_ = lean_box(0);
return v___x_832_;
}
else
{
lean_object* v___x_833_; 
lean_inc(v_val_830_);
v___x_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_833_, 0, v_val_830_);
return v___x_833_;
}
}
case 1:
{
lean_object* v_node_834_; size_t v___x_835_; size_t v___x_836_; 
v_node_834_ = lean_ctor_get(v___x_828_, 0);
v___x_835_ = ((size_t)5ULL);
v___x_836_ = lean_usize_shift_right(v_x_821_, v___x_835_);
v_x_820_ = v_node_834_;
v_x_821_ = v___x_836_;
goto _start;
}
case 2:
{
lean_object* v___x_838_; 
v___x_838_ = lean_box(0);
return v___x_838_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_839_; lean_object* v_vs_840_; lean_object* v___x_841_; size_t v_i_842_; lean_object* v___x_843_; 
v_ks_839_ = lean_ctor_get(v_x_820_, 0);
v_vs_840_ = lean_ctor_get(v_x_820_, 1);
v___x_841_ = lean_box(0);
v_i_842_ = ((size_t)0ULL);
v___x_843_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___redArg(v_ks_839_, v_vs_840_, v_x_822_, v___x_841_, v_i_842_);
return v___x_843_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___redArg___boxed(lean_object* v_x_844_, lean_object* v_x_845_, lean_object* v_x_846_){
_start:
{
size_t v_x_421__boxed_847_; lean_object* v_res_848_; 
v_x_421__boxed_847_ = lean_unbox_usize(v_x_845_);
lean_dec(v_x_845_);
v_res_848_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___redArg(v_x_844_, v_x_421__boxed_847_, v_x_846_);
lean_dec(v_x_846_);
lean_dec_ref(v_x_844_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(lean_object* v_x_849_, lean_object* v_x_850_){
_start:
{
uint64_t v___y_852_; 
if (lean_obj_tag(v_x_850_) == 0)
{
uint64_t v___x_855_; 
v___x_855_ = 1723ULL;
v___y_852_ = v___x_855_;
goto v___jp_851_;
}
else
{
uint64_t v_hash_856_; 
v_hash_856_ = lean_ctor_get_uint64(v_x_850_, sizeof(void*)*2);
v___y_852_ = v_hash_856_;
goto v___jp_851_;
}
v___jp_851_:
{
size_t v___x_853_; lean_object* v___x_854_; 
v___x_853_ = lean_uint64_to_usize(v___y_852_);
v___x_854_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___redArg(v_x_849_, v___x_853_, v_x_850_);
return v___x_854_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg___boxed(lean_object* v_x_857_, lean_object* v_x_858_){
_start:
{
lean_object* v_res_859_; 
v_res_859_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_x_857_, v_x_858_);
lean_dec(v_x_858_);
lean_dec_ref(v_x_857_);
return v_res_859_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Parser_addLeadingParser_spec__1(lean_object* v_a_860_, lean_object* v_a_861_){
_start:
{
if (!lean_is_scalar(v_a_860_))
{
lean_object* v_head_863_; lean_object* v_tail_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_874_; 
v_head_863_ = lean_ctor_get(v_a_860_, 0);
v_tail_864_ = lean_ctor_get(v_a_860_, 1);
v_isSharedCheck_874_ = !lean_is_exclusive(v_a_860_);
if (v_isSharedCheck_874_ == 0)
{
v___x_866_ = v_a_860_;
v_isShared_867_ = v_isSharedCheck_874_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_tail_864_);
lean_inc(v_head_863_);
lean_dec(v_a_860_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_874_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_871_; 
v___x_868_ = lean_box(0);
v___x_869_ = l_Lean_Name_str___override(v___x_868_, v_head_863_);
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 1, v_a_861_);
lean_ctor_set(v___x_866_, 0, v___x_869_);
v___x_871_ = v___x_866_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_873_, 1, v_a_861_);
v___x_871_ = v_reuseFailAlloc_873_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
v_a_860_ = v_tail_864_;
v_a_861_ = v___x_871_;
goto _start;
}
}
}
else
{
lean_object* v___x_862_; 
v___x_862_ = l_List_reverse___redArg(v_a_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addLeadingParser(lean_object* v_categories_875_, lean_object* v_catName_876_, lean_object* v_declName_877_, lean_object* v_p_878_, lean_object* v_prio_879_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_875_, v_catName_876_);
if (!lean_is_scalar(v___x_880_))
{
lean_object* v_val_883_; lean_object* v_info_884_; lean_object* v_declName_885_; lean_object* v_kinds_886_; lean_object* v_tables_887_; uint8_t v_behavior_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_923_; 
v_val_883_ = lean_ctor_get(v___x_880_, 0);
lean_inc(v_val_883_);
lean_dec_ref_known(v___x_880_, 1);
v_info_884_ = lean_ctor_get(v_p_878_, 0);
v_declName_885_ = lean_ctor_get(v_val_883_, 0);
v_kinds_886_ = lean_ctor_get(v_val_883_, 1);
v_tables_887_ = lean_ctor_get(v_val_883_, 2);
v_behavior_888_ = lean_ctor_get_uint8(v_val_883_, sizeof(void*)*3);
v_isSharedCheck_923_ = !lean_is_exclusive(v_val_883_);
if (v_isSharedCheck_923_ == 0)
{
v___x_890_ = v_val_883_;
v_isShared_891_ = v_isSharedCheck_923_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_tables_887_);
lean_inc(v_kinds_886_);
lean_inc(v_declName_885_);
lean_dec(v_val_883_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_923_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v_firstTokens_892_; lean_object* v_kinds_893_; lean_object* v_tks_895_; 
v_firstTokens_892_ = lean_ctor_get(v_info_884_, 2);
v_kinds_893_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v_kinds_886_, v_declName_877_);
switch(lean_obj_tag(v_firstTokens_892_))
{
case 2:
{
lean_object* v_a_905_; 
v_a_905_ = lean_ctor_get(v_firstTokens_892_, 0);
lean_inc(v_a_905_);
v_tks_895_ = v_a_905_;
goto v___jp_894_;
}
case 3:
{
lean_object* v_a_906_; 
v_a_906_ = lean_ctor_get(v_firstTokens_892_, 0);
lean_inc(v_a_906_);
v_tks_895_ = v_a_906_;
goto v___jp_894_;
}
default: 
{
lean_object* v_leadingTable_907_; lean_object* v_leadingParsers_908_; lean_object* v_trailingTable_909_; lean_object* v_trailingParsers_910_; lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_922_; 
lean_del_object(v___x_890_);
v_leadingTable_907_ = lean_ctor_get(v_tables_887_, 0);
v_leadingParsers_908_ = lean_ctor_get(v_tables_887_, 1);
v_trailingTable_909_ = lean_ctor_get(v_tables_887_, 2);
v_trailingParsers_910_ = lean_ctor_get(v_tables_887_, 3);
v_isSharedCheck_922_ = !lean_is_exclusive(v_tables_887_);
if (v_isSharedCheck_922_ == 0)
{
v___x_912_ = v_tables_887_;
v_isShared_913_ = v_isSharedCheck_922_;
goto v_resetjp_911_;
}
else
{
lean_inc(v_trailingParsers_910_);
lean_inc(v_trailingTable_909_);
lean_inc(v_leadingParsers_908_);
lean_inc(v_leadingTable_907_);
lean_dec(v_tables_887_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_922_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v_tables_917_; 
v___x_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_914_, 0, v_p_878_);
lean_ctor_set(v___x_914_, 1, v_prio_879_);
v___x_915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
lean_ctor_set(v___x_915_, 1, v_leadingParsers_908_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 1, v___x_915_);
v_tables_917_ = v___x_912_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_leadingTable_907_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_trailingTable_909_);
lean_ctor_set(v_reuseFailAlloc_921_, 3, v_trailingParsers_910_);
v_tables_917_ = v_reuseFailAlloc_921_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
lean_object* v___x_918_; lean_object* v___x_919_; uint8_t v_tag_920_; 
v___x_918_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_918_, 0, v_declName_885_);
lean_ctor_set(v___x_918_, 1, v_kinds_893_);
lean_ctor_set(v___x_918_, 2, v_tables_917_);
lean_ctor_set_uint8(v___x_918_, sizeof(void*)*3, v_behavior_888_);
v___x_919_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_875_, v_catName_876_, v___x_918_);
v_tag_920_ = 1;
struct lean_results_1 _res = {v___x_919_, v_tag_920_};
return _res;
}
}
}
}
v___jp_894_:
{
lean_object* v___x_896_; lean_object* v_tks_897_; lean_object* v___x_898_; lean_object* v_tables_899_; lean_object* v___x_901_; 
v___x_896_ = lean_box(0);
v_tks_897_ = l_List_mapTR_loop___at___00Lean_Parser_addLeadingParser_spec__1(v_tks_895_, v___x_896_);
v___x_898_ = l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2(v_tks_897_);
v_tables_899_ = l_List_foldl___at___00Lean_Parser_addLeadingParser_spec__3(v_p_878_, v_prio_879_, v_tables_887_, v___x_898_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 2, v_tables_899_);
lean_ctor_set(v___x_890_, 1, v_kinds_893_);
v___x_901_ = v___x_890_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_declName_885_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v_kinds_893_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v_tables_899_);
lean_ctor_set_uint8(v_reuseFailAlloc_904_, sizeof(void*)*3, v_behavior_888_);
v___x_901_ = v_reuseFailAlloc_904_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
lean_object* v___x_902_; uint8_t v_tag_903_; 
v___x_902_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_875_, v_catName_876_, v___x_901_);
v_tag_903_ = 1;
struct lean_results_1 _res = {v___x_902_, v_tag_903_};
return _res;
}
}
}
}
else
{
lean_dec(v_prio_879_);
lean_dec_ref(v_p_878_);
lean_dec(v_declName_877_);
lean_dec_ref(v_categories_875_);
return l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_876_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addLeadingParser___boxed(lean_object* v_categories_924_, lean_object* v_catName_925_, lean_object* v_declName_926_, lean_object* v_p_927_, lean_object* v_prio_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l_Lean_Parser_addLeadingParser(v_categories_924_, v_catName_925_, v_declName_926_, v_p_927_, v_prio_928_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0(lean_object* v_00_u03b2_930_, lean_object* v_x_931_, lean_object* v_x_932_){
_start:
{
lean_object* v___x_933_; 
v___x_933_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_x_931_, v_x_932_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___boxed(lean_object* v_00_u03b2_934_, lean_object* v_x_935_, lean_object* v_x_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0(v_00_u03b2_934_, v_x_935_, v_x_936_);
lean_dec(v_x_936_);
lean_dec_ref(v_x_935_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0(lean_object* v_00_u03b2_938_, lean_object* v_x_939_, size_t v_x_940_, lean_object* v_x_941_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___redArg(v_x_939_, v_x_940_, v_x_941_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___boxed(lean_object* v_00_u03b2_943_, lean_object* v_x_944_, lean_object* v_x_945_, lean_object* v_x_946_){
_start:
{
size_t v_x_584__boxed_947_; lean_object* v_res_948_; 
v_x_584__boxed_947_ = lean_unbox_usize(v_x_945_);
lean_dec(v_x_945_);
v_res_948_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0(v_00_u03b2_943_, v_x_944_, v_x_584__boxed_947_, v_x_946_);
lean_dec(v_x_946_);
lean_dec_ref(v_x_944_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_949_, lean_object* v_keys_950_, lean_object* v_vals_951_, lean_object* v_heq_952_, lean_object* v_k_953_, lean_object* v_miss_954_, size_t v_i_955_){
_start:
{
lean_object* v___x_956_; 
v___x_956_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___redArg(v_keys_950_, v_vals_951_, v_k_953_, v_miss_954_, v_i_955_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_957_, lean_object* v_keys_958_, lean_object* v_vals_959_, lean_object* v_heq_960_, lean_object* v_k_961_, lean_object* v_miss_962_, lean_object* v_i_963_){
_start:
{
size_t v_i_boxed_964_; lean_object* v_res_965_; 
v_i_boxed_964_ = lean_unbox_usize(v_i_963_);
lean_dec(v_i_963_);
v_res_965_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2(v_00_u03b2_957_, v_keys_958_, v_vals_959_, v_heq_960_, v_k_961_, v_miss_962_, v_i_boxed_964_);
lean_dec(v_miss_962_);
lean_dec(v_k_961_);
lean_dec_ref(v_vals_959_);
lean_dec_ref(v_keys_958_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux_spec__0(lean_object* v_p_966_, lean_object* v_prio_967_, lean_object* v_x_968_, lean_object* v_x_969_){
_start:
{
if (!lean_is_scalar(v_x_969_))
{
lean_object* v_head_970_; lean_object* v_tail_971_; lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_991_; 
v_head_970_ = lean_ctor_get(v_x_969_, 0);
v_tail_971_ = lean_ctor_get(v_x_969_, 1);
v_isSharedCheck_991_ = !lean_is_exclusive(v_x_969_);
if (v_isSharedCheck_991_ == 0)
{
v___x_973_ = v_x_969_;
v_isShared_974_ = v_isSharedCheck_991_;
goto v_resetjp_972_;
}
else
{
lean_inc(v_tail_971_);
lean_inc(v_head_970_);
lean_dec(v_x_969_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_991_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v_leadingTable_975_; lean_object* v_leadingParsers_976_; lean_object* v_trailingTable_977_; lean_object* v_trailingParsers_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_990_; 
v_leadingTable_975_ = lean_ctor_get(v_x_968_, 0);
v_leadingParsers_976_ = lean_ctor_get(v_x_968_, 1);
v_trailingTable_977_ = lean_ctor_get(v_x_968_, 2);
v_trailingParsers_978_ = lean_ctor_get(v_x_968_, 3);
v_isSharedCheck_990_ = !lean_is_exclusive(v_x_968_);
if (v_isSharedCheck_990_ == 0)
{
v___x_980_ = v_x_968_;
v_isShared_981_ = v_isSharedCheck_990_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_trailingParsers_978_);
lean_inc(v_trailingTable_977_);
lean_inc(v_leadingParsers_976_);
lean_inc(v_leadingTable_975_);
lean_dec(v_x_968_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_990_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_983_; 
lean_inc(v_prio_967_);
lean_inc_ref(v_p_966_);
if (v_isShared_974_ == 0)
{
lean_ctor_set_tag(v___x_973_, 0);
lean_ctor_set(v___x_973_, 1, v_prio_967_);
lean_ctor_set(v___x_973_, 0, v_p_966_);
v___x_983_ = v___x_973_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v_p_966_);
lean_ctor_set(v_reuseFailAlloc_989_, 1, v_prio_967_);
v___x_983_ = v_reuseFailAlloc_989_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
lean_object* v___x_984_; lean_object* v___x_986_; 
v___x_984_ = l_Lean_Parser_TokenMap_insert___redArg(v_trailingTable_977_, v_head_970_, v___x_983_);
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 2, v___x_984_);
v___x_986_ = v___x_980_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_leadingTable_975_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v_leadingParsers_976_);
lean_ctor_set(v_reuseFailAlloc_988_, 2, v___x_984_);
lean_ctor_set(v_reuseFailAlloc_988_, 3, v_trailingParsers_978_);
v___x_986_ = v_reuseFailAlloc_988_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
v_x_968_ = v___x_986_;
v_x_969_ = v_tail_971_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_prio_967_);
lean_dec_ref(v_p_966_);
return v_x_968_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux(lean_object* v_tables_992_, lean_object* v_p_993_, lean_object* v_prio_994_){
_start:
{
lean_object* v_tks_996_; lean_object* v_info_1001_; lean_object* v_firstTokens_1002_; 
v_info_1001_ = lean_ctor_get(v_p_993_, 0);
v_firstTokens_1002_ = lean_ctor_get(v_info_1001_, 2);
switch(lean_obj_tag(v_firstTokens_1002_))
{
case 2:
{
lean_object* v_a_1003_; 
v_a_1003_ = lean_ctor_get(v_firstTokens_1002_, 0);
lean_inc(v_a_1003_);
v_tks_996_ = v_a_1003_;
goto v___jp_995_;
}
case 3:
{
lean_object* v_a_1004_; 
v_a_1004_ = lean_ctor_get(v_firstTokens_1002_, 0);
lean_inc(v_a_1004_);
v_tks_996_ = v_a_1004_;
goto v___jp_995_;
}
default: 
{
lean_object* v_leadingTable_1005_; lean_object* v_leadingParsers_1006_; lean_object* v_trailingTable_1007_; lean_object* v_trailingParsers_1008_; lean_object* v___x_1010_; uint8_t v_isShared_1011_; uint8_t v_isSharedCheck_1017_; 
v_leadingTable_1005_ = lean_ctor_get(v_tables_992_, 0);
v_leadingParsers_1006_ = lean_ctor_get(v_tables_992_, 1);
v_trailingTable_1007_ = lean_ctor_get(v_tables_992_, 2);
v_trailingParsers_1008_ = lean_ctor_get(v_tables_992_, 3);
v_isSharedCheck_1017_ = !lean_is_exclusive(v_tables_992_);
if (v_isSharedCheck_1017_ == 0)
{
v___x_1010_ = v_tables_992_;
v_isShared_1011_ = v_isSharedCheck_1017_;
goto v_resetjp_1009_;
}
else
{
lean_inc(v_trailingParsers_1008_);
lean_inc(v_trailingTable_1007_);
lean_inc(v_leadingParsers_1006_);
lean_inc(v_leadingTable_1005_);
lean_dec(v_tables_992_);
v___x_1010_ = lean_box(0);
v_isShared_1011_ = v_isSharedCheck_1017_;
goto v_resetjp_1009_;
}
v_resetjp_1009_:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1015_; 
v___x_1012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1012_, 0, v_p_993_);
lean_ctor_set(v___x_1012_, 1, v_prio_994_);
v___x_1013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
lean_ctor_set(v___x_1013_, 1, v_trailingParsers_1008_);
if (v_isShared_1011_ == 0)
{
lean_ctor_set(v___x_1010_, 3, v___x_1013_);
v___x_1015_ = v___x_1010_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_leadingTable_1005_);
lean_ctor_set(v_reuseFailAlloc_1016_, 1, v_leadingParsers_1006_);
lean_ctor_set(v_reuseFailAlloc_1016_, 2, v_trailingTable_1007_);
lean_ctor_set(v_reuseFailAlloc_1016_, 3, v___x_1013_);
v___x_1015_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
return v___x_1015_;
}
}
}
}
v___jp_995_:
{
lean_object* v___x_997_; lean_object* v_tks_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_997_ = lean_box(0);
v_tks_998_ = l_List_mapTR_loop___at___00Lean_Parser_addLeadingParser_spec__1(v_tks_996_, v___x_997_);
v___x_999_ = l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2(v_tks_998_);
v___x_1000_ = l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux_spec__0(v_p_993_, v_prio_994_, v_tables_992_, v___x_999_);
return v___x_1000_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addTrailingParser(lean_object* v_categories_1018_, lean_object* v_catName_1019_, lean_object* v_declName_1020_, lean_object* v_p_1021_, lean_object* v_prio_1022_){
_start:
{
lean_object* v___x_1023_; 
v___x_1023_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_1018_, v_catName_1019_);
if (!lean_is_scalar(v___x_1023_))
{
lean_object* v_val_1026_; lean_object* v_declName_1027_; lean_object* v_kinds_1028_; lean_object* v_tables_1029_; uint8_t v_behavior_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1041_; 
v_val_1026_ = lean_ctor_get(v___x_1023_, 0);
lean_inc(v_val_1026_);
lean_dec_ref_known(v___x_1023_, 1);
v_declName_1027_ = lean_ctor_get(v_val_1026_, 0);
v_kinds_1028_ = lean_ctor_get(v_val_1026_, 1);
v_tables_1029_ = lean_ctor_get(v_val_1026_, 2);
v_behavior_1030_ = lean_ctor_get_uint8(v_val_1026_, sizeof(void*)*3);
v_isSharedCheck_1041_ = !lean_is_exclusive(v_val_1026_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1032_ = v_val_1026_;
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_tables_1029_);
lean_inc(v_kinds_1028_);
lean_inc(v_declName_1027_);
lean_dec(v_val_1026_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v_kinds_1034_; lean_object* v_tables_1035_; lean_object* v___x_1037_; 
v_kinds_1034_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v_kinds_1028_, v_declName_1020_);
v_tables_1035_ = l___private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux(v_tables_1029_, v_p_1021_, v_prio_1022_);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 2, v_tables_1035_);
lean_ctor_set(v___x_1032_, 1, v_kinds_1034_);
v___x_1037_ = v___x_1032_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_declName_1027_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_kinds_1034_);
lean_ctor_set(v_reuseFailAlloc_1040_, 2, v_tables_1035_);
lean_ctor_set_uint8(v_reuseFailAlloc_1040_, sizeof(void*)*3, v_behavior_1030_);
v___x_1037_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
lean_object* v___x_1038_; uint8_t v_tag_1039_; 
v___x_1038_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_1018_, v_catName_1019_, v___x_1037_);
v_tag_1039_ = 1;
struct lean_results_1 _res = {v___x_1038_, v_tag_1039_};
return _res;
}
}
}
else
{
lean_dec(v_prio_1022_);
lean_dec_ref(v_p_1021_);
lean_dec(v_declName_1020_);
lean_dec_ref(v_categories_1018_);
return l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_1019_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addTrailingParser___boxed(lean_object* v_categories_1042_, lean_object* v_catName_1043_, lean_object* v_declName_1044_, lean_object* v_p_1045_, lean_object* v_prio_1046_){
_start:
{
lean_object* v_res_1047_; 
{
struct lean_results_1 _res = l_Lean_Parser_addTrailingParser(v_categories_1042_, v_catName_1043_, v_declName_1044_, v_p_1045_, v_prio_1046_);
v_res_1047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1047_, 0, _res.v0);
}
return v_res_1047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addParser(lean_object* v_categories_1048_, lean_object* v_catName_1049_, lean_object* v_declName_1050_, uint8_t v_leading_1051_, lean_object* v_p_1052_, lean_object* v_prio_1053_){
_start:
{
if (v_leading_1051_ == 0)
{
return l_Lean_Parser_addTrailingParser(v_categories_1048_, v_catName_1049_, v_declName_1050_, v_p_1052_, v_prio_1053_);
}
else
{
return l_Lean_Parser_addLeadingParser(v_categories_1048_, v_catName_1049_, v_declName_1050_, v_p_1052_, v_prio_1053_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addParser___boxed(lean_object* v_categories_1058_, lean_object* v_catName_1059_, lean_object* v_declName_1060_, lean_object* v_leading_1061_, lean_object* v_p_1062_, lean_object* v_prio_1063_){
_start:
{
uint8_t v_leading_boxed_1064_; lean_object* v_res_1065_; 
v_leading_boxed_1064_ = lean_unbox(v_leading_1061_);
{
struct lean_results_1 _res = l_Lean_Parser_addParser(v_categories_1058_, v_catName_1059_, v_declName_1060_, v_leading_boxed_1064_, v_p_1062_, v_prio_1063_);
v_res_1065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1065_, 0, _res.v0);
}
return v_res_1065_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0(lean_object* v_x_1066_, lean_object* v_x_1067_){
_start:
{
if (!lean_is_scalar(v_x_1067_))
{
lean_object* v_head_1069_; lean_object* v_tail_1070_; lean_object* v___y_1071_; uint8_t v___y_1072_; 
v_head_1069_ = lean_ctor_get(v_x_1067_, 0);
lean_inc(v_head_1069_);
v_tail_1070_ = lean_ctor_get(v_x_1067_, 1);
lean_inc(v_tail_1070_);
lean_dec_ref_known(v_x_1067_, 2);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(v_x_1066_, v_head_1069_);
v___y_1071_ = _res.v0;
v___y_1072_ = _res.v1;
}
if (v___y_1072_ == 0)
{
lean_dec(v_tail_1070_);
struct lean_results_1 _res = {v___y_1071_, v___y_1072_};
return _res;
}
else
{
v_x_1066_ = v___y_1071_;
v_x_1067_ = v_tail_1070_;
goto _start;
}
}
else
{
uint8_t v_tag_1068_; 
v_tag_1068_ = 1;
struct lean_results_1 _res = {v_x_1066_, v_tag_1068_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0___boxed(lean_object* v_x_1075_, lean_object* v_x_1076_){
_start:
{
lean_object* v_res_1077_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0(v_x_1075_, v_x_1076_);
v_res_1077_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1077_, 0, _res.v0);
}
return v_res_1077_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addParserTokens(lean_object* v_tokenTable_1078_, lean_object* v_info_1079_){
_start:
{
lean_object* v_collectTokens_1080_; lean_object* v___x_1081_; lean_object* v_newTokens_1082_; 
v_collectTokens_1080_ = lean_ctor_get(v_info_1079_, 0);
lean_inc_ref(v_collectTokens_1080_);
lean_dec_ref(v_info_1079_);
v___x_1081_ = lean_box(0);
v_newTokens_1082_ = lean_apply_1(v_collectTokens_1080_, v___x_1081_);
return l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0(v_tokenTable_1078_, v_newTokens_1082_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addParserTokens___boxed(lean_object* v_tokenTable_1085_, lean_object* v_info_1086_){
_start:
{
lean_object* v_res_1087_; 
{
struct lean_results_1 _res = l_Lean_Parser_addParserTokens(v_tokenTable_1085_, v_info_1086_);
v_res_1087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1087_, 0, _res.v0);
}
return v_res_1087_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens(lean_object* v_info_1090_, lean_object* v_declName_1091_){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___y_1096_; uint8_t v___y_1097_; 
v___x_1093_ = l_Lean_Parser_builtinTokenTable;
v___x_1094_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_);
v___x_1095_ = lean_st_ref_swap(v___x_1093_, v___x_1094_);
{
struct lean_results_1 _res = l_Lean_Parser_addParserTokens(v___x_1095_, v_info_1090_);
v___y_1096_ = _res.v0;
v___y_1097_ = _res.v1;
}
if (v___y_1097_ == 0)
{
lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v_tag_1107_; 
v___x_1098_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__0));
v___x_1099_ = l_Lean_privateToUserName(v_declName_1091_);
v___x_1100_ = 1;
v___x_1101_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1099_, v___x_1100_);
v___x_1102_ = lean_string_append(v___x_1098_, v___x_1101_);
lean_dec_ref(v___x_1101_);
v___x_1103_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1));
v___x_1104_ = lean_string_append(v___x_1102_, v___x_1103_);
v___x_1105_ = lean_string_append(v___x_1104_, v___y_1096_);
lean_dec(v___y_1096_);
v___x_1106_ = lean_mk_io_user_error(v___x_1105_);
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
else
{
lean_object* v___x_1108_; lean_object* v___x_1109_; uint8_t v_tag_1110_; 
lean_dec(v_declName_1091_);
v___x_1108_ = lean_box(0);
v___x_1109_ = lean_st_ref_swap(v___x_1093_, v___y_1096_);
lean_dec(v___x_1109_);
v_tag_1110_ = 0;
struct lean_results_1 _res = {v___x_1108_, v_tag_1110_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___boxed(lean_object* v_info_1111_, lean_object* v_declName_1112_, lean_object* v_a_1113_){
_start:
{
lean_object* v_res_1114_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens(v_info_1111_, v_declName_1112_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_ParserExtension_addEntryImpl_spec__0(lean_object* v_msg_1115_){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_1117_ = lean_panic_fn_borrowed(v___x_1116_, v_msg_1115_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_addEntryImpl(lean_object* v_s_1121_, lean_object* v_e_1122_){
_start:
{
switch(lean_ptr_tag(v_e_1122_))
{
case 0:
{
lean_object* v_val_1123_; lean_object* v_tokens_1124_; lean_object* v_kinds_1125_; lean_object* v_categories_1126_; lean_object* v_aliases_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1144_; 
v_val_1123_ = lean_ctor_get(v_e_1122_, 0);
lean_inc_ref(v_val_1123_);
lean_dec_ref_known(v_e_1122_, 1);
v_tokens_1124_ = lean_ctor_get(v_s_1121_, 0);
v_kinds_1125_ = lean_ctor_get(v_s_1121_, 1);
v_categories_1126_ = lean_ctor_get(v_s_1121_, 2);
v_aliases_1127_ = lean_ctor_get(v_s_1121_, 3);
v_isSharedCheck_1144_ = !lean_is_exclusive(v_s_1121_);
if (v_isSharedCheck_1144_ == 0)
{
v___x_1129_ = v_s_1121_;
v_isShared_1130_ = v_isSharedCheck_1144_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_aliases_1127_);
lean_inc(v_categories_1126_);
lean_inc(v_kinds_1125_);
lean_inc(v_tokens_1124_);
lean_dec(v_s_1121_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1144_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___y_1131_; uint8_t v___y_1132_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(v_tokens_1124_, v_val_1123_);
v___y_1131_ = _res.v0;
v___y_1132_ = _res.v1;
}
if (v___y_1132_ == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
lean_del_object(v___x_1129_);
lean_dec(v_aliases_1127_);
lean_dec_ref(v_categories_1126_);
lean_dec_ref(v_kinds_1125_);
v___x_1133_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__0));
v___x_1134_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__1));
v___x_1135_ = lean_unsigned_to_nat(176u);
v___x_1136_ = lean_unsigned_to_nat(26u);
v___x_1137_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__2));
v___x_1138_ = lean_string_append(v___x_1137_, v___y_1131_);
lean_dec(v___y_1131_);
v___x_1139_ = l_mkPanicMessageWithDecl(v___x_1133_, v___x_1134_, v___x_1135_, v___x_1136_, v___x_1138_);
lean_dec_ref(v___x_1138_);
v___x_1140_ = l_panic___at___00Lean_Parser_ParserExtension_addEntryImpl_spec__0(v___x_1139_);
return v___x_1140_;
}
else
{
lean_object* v___x_1142_; 
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 0, v___y_1131_);
v___x_1142_ = v___x_1129_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v___y_1131_);
lean_ctor_set(v_reuseFailAlloc_1143_, 1, v_kinds_1125_);
lean_ctor_set(v_reuseFailAlloc_1143_, 2, v_categories_1126_);
lean_ctor_set(v_reuseFailAlloc_1143_, 3, v_aliases_1127_);
v___x_1142_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
return v___x_1142_;
}
}
}
}
case 1:
{
lean_object* v_val_1145_; lean_object* v_tokens_1146_; lean_object* v_kinds_1147_; lean_object* v_categories_1148_; lean_object* v_aliases_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1157_; 
v_val_1145_ = lean_ctor_get(v_e_1122_, 0);
lean_inc(v_val_1145_);
lean_dec_ref_known(v_e_1122_, 1);
v_tokens_1146_ = lean_ctor_get(v_s_1121_, 0);
v_kinds_1147_ = lean_ctor_get(v_s_1121_, 1);
v_categories_1148_ = lean_ctor_get(v_s_1121_, 2);
v_aliases_1149_ = lean_ctor_get(v_s_1121_, 3);
v_isSharedCheck_1157_ = !lean_is_exclusive(v_s_1121_);
if (v_isSharedCheck_1157_ == 0)
{
v___x_1151_ = v_s_1121_;
v_isShared_1152_ = v_isSharedCheck_1157_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_aliases_1149_);
lean_inc(v_categories_1148_);
lean_inc(v_kinds_1147_);
lean_inc(v_tokens_1146_);
lean_dec(v_s_1121_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1157_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v___x_1153_; lean_object* v___x_1155_; 
v___x_1153_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v_kinds_1147_, v_val_1145_);
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 1, v___x_1153_);
v___x_1155_ = v___x_1151_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v_tokens_1146_);
lean_ctor_set(v_reuseFailAlloc_1156_, 1, v___x_1153_);
lean_ctor_set(v_reuseFailAlloc_1156_, 2, v_categories_1148_);
lean_ctor_set(v_reuseFailAlloc_1156_, 3, v_aliases_1149_);
v___x_1155_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
return v___x_1155_;
}
}
}
case 2:
{
lean_object* v_catName_1158_; lean_object* v_declName_1159_; uint8_t v_behavior_1160_; lean_object* v_tokens_1161_; lean_object* v_kinds_1162_; lean_object* v_categories_1163_; lean_object* v_aliases_1164_; uint8_t v___x_1165_; 
v_catName_1158_ = lean_ctor_get(v_e_1122_, 0);
lean_inc(v_catName_1158_);
v_declName_1159_ = lean_ctor_get(v_e_1122_, 1);
lean_inc(v_declName_1159_);
v_behavior_1160_ = lean_ctor_get_uint8(v_e_1122_, sizeof(void*)*2);
lean_dec_ref_known(v_e_1122_, 2);
v_tokens_1161_ = lean_ctor_get(v_s_1121_, 0);
v_kinds_1162_ = lean_ctor_get(v_s_1121_, 1);
v_categories_1163_ = lean_ctor_get(v_s_1121_, 2);
v_aliases_1164_ = lean_ctor_get(v_s_1121_, 3);
v___x_1165_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_categories_1163_, v_catName_1158_);
if (v___x_1165_ == 0)
{
lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1176_; 
lean_inc(v_aliases_1164_);
lean_inc_ref(v_categories_1163_);
lean_inc_ref(v_kinds_1162_);
lean_inc_ref(v_tokens_1161_);
v_isSharedCheck_1176_ = !lean_is_exclusive(v_s_1121_);
if (v_isSharedCheck_1176_ == 0)
{
lean_object* v_unused_1177_; lean_object* v_unused_1178_; lean_object* v_unused_1179_; lean_object* v_unused_1180_; 
v_unused_1177_ = lean_ctor_get(v_s_1121_, 3);
lean_dec(v_unused_1177_);
v_unused_1178_ = lean_ctor_get(v_s_1121_, 2);
lean_dec(v_unused_1178_);
v_unused_1179_ = lean_ctor_get(v_s_1121_, 1);
lean_dec(v_unused_1179_);
v_unused_1180_ = lean_ctor_get(v_s_1121_, 0);
lean_dec(v_unused_1180_);
v___x_1167_ = v_s_1121_;
v_isShared_1168_ = v_isSharedCheck_1176_;
goto v_resetjp_1166_;
}
else
{
lean_dec(v_s_1121_);
v___x_1167_ = lean_box(0);
v_isShared_1168_ = v_isSharedCheck_1176_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1174_; 
v___x_1169_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_1170_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0));
v___x_1171_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1171_, 0, v_declName_1159_);
lean_ctor_set(v___x_1171_, 1, v___x_1169_);
lean_ctor_set(v___x_1171_, 2, v___x_1170_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*3, v_behavior_1160_);
v___x_1172_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_1163_, v_catName_1158_, v___x_1171_);
if (v_isShared_1168_ == 0)
{
lean_ctor_set(v___x_1167_, 2, v___x_1172_);
v___x_1174_ = v___x_1167_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v_tokens_1161_);
lean_ctor_set(v_reuseFailAlloc_1175_, 1, v_kinds_1162_);
lean_ctor_set(v_reuseFailAlloc_1175_, 2, v___x_1172_);
lean_ctor_set(v_reuseFailAlloc_1175_, 3, v_aliases_1164_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
}
else
{
lean_dec(v_declName_1159_);
lean_dec(v_catName_1158_);
return v_s_1121_;
}
}
case 3:
{
lean_object* v_catName_1181_; lean_object* v_declName_1182_; uint8_t v_leading_1183_; lean_object* v_p_1184_; lean_object* v_prio_1185_; lean_object* v_tokens_1186_; lean_object* v_kinds_1187_; lean_object* v_categories_1188_; lean_object* v_aliases_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1206_; 
v_catName_1181_ = lean_ctor_get(v_e_1122_, 0);
lean_inc(v_catName_1181_);
v_declName_1182_ = lean_ctor_get(v_e_1122_, 1);
lean_inc(v_declName_1182_);
v_leading_1183_ = lean_ctor_get_uint8(v_e_1122_, sizeof(void*)*4);
v_p_1184_ = lean_ctor_get(v_e_1122_, 2);
lean_inc_ref(v_p_1184_);
v_prio_1185_ = lean_ctor_get(v_e_1122_, 3);
lean_inc(v_prio_1185_);
lean_dec_ref_known(v_e_1122_, 4);
v_tokens_1186_ = lean_ctor_get(v_s_1121_, 0);
v_kinds_1187_ = lean_ctor_get(v_s_1121_, 1);
v_categories_1188_ = lean_ctor_get(v_s_1121_, 2);
v_aliases_1189_ = lean_ctor_get(v_s_1121_, 3);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_s_1121_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1191_ = v_s_1121_;
v_isShared_1192_ = v_isSharedCheck_1206_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_aliases_1189_);
lean_inc(v_categories_1188_);
lean_inc(v_kinds_1187_);
lean_inc(v_tokens_1186_);
lean_dec(v_s_1121_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1206_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___y_1193_; uint8_t v___y_1194_; 
{
struct lean_results_1 _res = l_Lean_Parser_addParser(v_categories_1188_, v_catName_1181_, v_declName_1182_, v_leading_1183_, v_p_1184_, v_prio_1185_);
v___y_1193_ = _res.v0;
v___y_1194_ = _res.v1;
}
if (v___y_1194_ == 0)
{
lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
lean_del_object(v___x_1191_);
lean_dec(v_aliases_1189_);
lean_dec_ref(v_kinds_1187_);
lean_dec_ref(v_tokens_1186_);
v___x_1195_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__0));
v___x_1196_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__1));
v___x_1197_ = lean_unsigned_to_nat(186u);
v___x_1198_ = lean_unsigned_to_nat(30u);
v___x_1199_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__2));
v___x_1200_ = lean_string_append(v___x_1199_, v___y_1193_);
lean_dec(v___y_1193_);
v___x_1201_ = l_mkPanicMessageWithDecl(v___x_1195_, v___x_1196_, v___x_1197_, v___x_1198_, v___x_1200_);
lean_dec_ref(v___x_1200_);
v___x_1202_ = l_panic___at___00Lean_Parser_ParserExtension_addEntryImpl_spec__0(v___x_1201_);
return v___x_1202_;
}
else
{
lean_object* v___x_1204_; 
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 2, v___y_1193_);
v___x_1204_ = v___x_1191_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v_tokens_1186_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v_kinds_1187_);
lean_ctor_set(v_reuseFailAlloc_1205_, 2, v___y_1193_);
lean_ctor_set(v_reuseFailAlloc_1205_, 3, v_aliases_1189_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
return v___x_1204_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
static lean_object* _init_l_Lean_Parser_registerAliasCore___redArg___closed__1(void){
_start:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = ((lean_object*)(l_Lean_Parser_registerAliasCore___redArg___closed__0));
v___x_1209_ = lean_mk_io_user_error(v___x_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerAliasCore___redArg(lean_object* v_mapRef_1212_, lean_object* v_aliasName_1213_, lean_object* v_value_1214_){
_start:
{
uint8_t v___x_1216_; 
v___x_1216_ = l_Lean_initializing();
if (v___x_1216_ == 0)
{
lean_object* v___x_1217_; uint8_t v_tag_1218_; 
lean_dec_ref(v_value_1214_);
lean_dec(v_aliasName_1213_);
v___x_1217_ = lean_obj_once(&l_Lean_Parser_registerAliasCore___redArg___closed__1, &l_Lean_Parser_registerAliasCore___redArg___closed__1_once, _init_l_Lean_Parser_registerAliasCore___redArg___closed__1);
v_tag_1218_ = 1;
struct lean_results_1 _res = {v___x_1217_, v_tag_1218_};
return _res;
}
else
{
lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1219_ = lean_st_ref_get(v_mapRef_1212_);
v___x_1220_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_aliasName_1213_, v___x_1219_);
lean_dec(v___x_1219_);
if (v___x_1220_ == 0)
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; uint8_t v_tag_1224_; 
v___x_1221_ = lean_st_ref_take(v_mapRef_1212_);
v___x_1222_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_aliasName_1213_, v_value_1214_, v___x_1221_);
v___x_1223_ = lean_st_ref_put(v_mapRef_1212_, v___x_1222_);
v_tag_1224_ = 0;
struct lean_results_1 _res = {v___x_1223_, v_tag_1224_};
return _res;
}
else
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v_tag_1231_; 
lean_dec_ref(v_value_1214_);
v___x_1225_ = ((lean_object*)(l_Lean_Parser_registerAliasCore___redArg___closed__2));
v___x_1226_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1213_, v___x_1220_);
v___x_1227_ = lean_string_append(v___x_1225_, v___x_1226_);
lean_dec_ref(v___x_1226_);
v___x_1228_ = ((lean_object*)(l_Lean_Parser_registerAliasCore___redArg___closed__3));
v___x_1229_ = lean_string_append(v___x_1227_, v___x_1228_);
v___x_1230_ = lean_mk_io_user_error(v___x_1229_);
v_tag_1231_ = 1;
struct lean_results_1 _res = {v___x_1230_, v_tag_1231_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___redArg___boxed(lean_object* v_mapRef_1232_, lean_object* v_aliasName_1233_, lean_object* v_value_1234_, lean_object* v_a_1235_){
_start:
{
lean_object* v_res_1236_; 
{
struct lean_results_1 _res = l_Lean_Parser_registerAliasCore___redArg(v_mapRef_1232_, v_aliasName_1233_, v_value_1234_);
v_res_1236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1236_, 0, _res.v0);
}
lean_dec(v_mapRef_1232_);
return v_res_1236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerAliasCore(lean_object* v_00_u03b1_1237_, lean_object* v_mapRef_1238_, lean_object* v_aliasName_1239_, lean_object* v_value_1240_){
_start:
{
return l_Lean_Parser_registerAliasCore___redArg(v_mapRef_1238_, v_aliasName_1239_, v_value_1240_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___boxed(lean_object* v_00_u03b1_1244_, lean_object* v_mapRef_1245_, lean_object* v_aliasName_1246_, lean_object* v_value_1247_, lean_object* v_a_1248_){
_start:
{
lean_object* v_res_1249_; 
{
struct lean_results_1 _res = l_Lean_Parser_registerAliasCore(v_00_u03b1_1244_, v_mapRef_1245_, v_aliasName_1246_, v_value_1247_);
v_res_1249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1249_, 0, _res.v0);
}
lean_dec(v_mapRef_1245_);
return v_res_1249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getAlias___redArg(lean_object* v_mapRef_1250_, lean_object* v_aliasName_1251_){
_start:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; uint8_t v_tag_1255_; 
v___x_1253_ = lean_st_ref_get(v_mapRef_1250_);
v___x_1254_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1253_, v_aliasName_1251_);
lean_dec(v___x_1253_);
v_tag_1255_ = 0;
struct lean_results_1 _res = {v___x_1254_, v_tag_1255_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___redArg___boxed(lean_object* v_mapRef_1256_, lean_object* v_aliasName_1257_, lean_object* v_a_1258_){
_start:
{
lean_object* v_res_1259_; 
{
struct lean_results_1 _res = l_Lean_Parser_getAlias___redArg(v_mapRef_1256_, v_aliasName_1257_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
lean_dec(v_aliasName_1257_);
lean_dec(v_mapRef_1256_);
return v_res_1259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getAlias(lean_object* v_00_u03b1_1260_, lean_object* v_mapRef_1261_, lean_object* v_aliasName_1262_){
_start:
{
return l_Lean_Parser_getAlias___redArg(v_mapRef_1261_, v_aliasName_1262_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___boxed(lean_object* v_00_u03b1_1266_, lean_object* v_mapRef_1267_, lean_object* v_aliasName_1268_, lean_object* v_a_1269_){
_start:
{
lean_object* v_res_1270_; 
{
struct lean_results_1 _res = l_Lean_Parser_getAlias(v_00_u03b1_1266_, v_mapRef_1267_, v_aliasName_1268_);
v_res_1270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1270_, 0, _res.v0);
}
lean_dec(v_aliasName_1268_);
lean_dec(v_mapRef_1267_);
return v_res_1270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getConst___redArg(lean_object* v_aliases_1275_, lean_object* v_aliasName_1276_){
_start:
{
lean_object* v___x_1277_; 
v___x_1277_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_aliases_1275_, v_aliasName_1276_);
if (!lean_is_scalar(v___x_1277_))
{
lean_object* v_val_1285_; 
v_val_1285_ = lean_ctor_get(v___x_1277_, 0);
lean_inc(v_val_1285_);
lean_dec_ref_known(v___x_1277_, 1);
switch(lean_obj_tag(v_val_1285_))
{
case 0:
{
lean_object* v_p_1286_; uint8_t v_tag_1287_; 
lean_dec(v_aliasName_1276_);
v_p_1286_ = lean_ctor_get(v_val_1285_, 0);
lean_inc(v_p_1286_);
lean_dec_ref_known(v_val_1285_, 1);
v_tag_1287_ = 1;
struct lean_results_1 _res = {v_p_1286_, v_tag_1287_};
return _res;
}
case 1:
{
lean_object* v___x_1288_; uint8_t v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; uint8_t v_tag_1294_; 
lean_dec_ref_known(v_val_1285_, 1);
v___x_1288_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1289_ = 1;
v___x_1290_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1276_, v___x_1289_);
v___x_1291_ = lean_string_append(v___x_1288_, v___x_1290_);
lean_dec_ref(v___x_1290_);
v___x_1292_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__2));
v___x_1293_ = lean_string_append(v___x_1291_, v___x_1292_);
v_tag_1294_ = 0;
struct lean_results_1 _res = {v___x_1293_, v_tag_1294_};
return _res;
}
case 2:
{
lean_object* v___x_1295_; uint8_t v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v_tag_1301_; 
lean_dec_ref_known(v_val_1285_, 1);
v___x_1295_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1296_ = 1;
v___x_1297_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1276_, v___x_1296_);
v___x_1298_ = lean_string_append(v___x_1295_, v___x_1297_);
lean_dec_ref(v___x_1297_);
v___x_1299_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__3));
v___x_1300_ = lean_string_append(v___x_1298_, v___x_1299_);
v_tag_1301_ = 0;
struct lean_results_1 _res = {v___x_1300_, v_tag_1301_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1278_; uint8_t v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; uint8_t v_tag_1284_; 
v___x_1278_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1279_ = 1;
v___x_1280_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1276_, v___x_1279_);
v___x_1281_ = lean_string_append(v___x_1278_, v___x_1280_);
lean_dec_ref(v___x_1280_);
v___x_1282_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__1));
v___x_1283_ = lean_string_append(v___x_1281_, v___x_1282_);
v_tag_1284_ = 0;
struct lean_results_1 _res = {v___x_1283_, v_tag_1284_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___redArg___boxed(lean_object* v_aliases_1302_, lean_object* v_aliasName_1303_){
_start:
{
lean_object* v_res_1304_; 
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getConst___redArg(v_aliases_1302_, v_aliasName_1303_);
v_res_1304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1304_, 0, _res.v0);
}
lean_dec(v_aliases_1302_);
return v_res_1304_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getConst(lean_object* v_00_u03b1_1305_, lean_object* v_aliases_1306_, lean_object* v_aliasName_1307_){
_start:
{
return l_Lean_Parser_AliasTable_getConst___redArg(v_aliases_1306_, v_aliasName_1307_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___boxed(lean_object* v_00_u03b1_1310_, lean_object* v_aliases_1311_, lean_object* v_aliasName_1312_){
_start:
{
lean_object* v_res_1313_; 
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getConst(v_00_u03b1_1310_, v_aliases_1311_, v_aliasName_1312_);
v_res_1313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1313_, 0, _res.v0);
}
lean_dec(v_aliases_1311_);
return v_res_1313_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getUnary___redArg(lean_object* v_aliases_1315_, lean_object* v_aliasName_1316_){
_start:
{
lean_object* v___x_1317_; 
v___x_1317_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_aliases_1315_, v_aliasName_1316_);
if (!lean_is_scalar(v___x_1317_))
{
lean_object* v_val_1325_; 
v_val_1325_ = lean_ctor_get(v___x_1317_, 0);
lean_inc(v_val_1325_);
lean_dec_ref_known(v___x_1317_, 1);
if (lean_obj_tag(v_val_1325_) == 1)
{
lean_object* v_p_1326_; uint8_t v_tag_1327_; 
lean_dec(v_aliasName_1316_);
v_p_1326_ = lean_ctor_get(v_val_1325_, 0);
lean_inc(v_p_1326_);
lean_dec_ref_known(v_val_1325_, 1);
v_tag_1327_ = 1;
struct lean_results_1 _res = {v_p_1326_, v_tag_1327_};
return _res;
}
else
{
lean_object* v___x_1328_; uint8_t v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; uint8_t v_tag_1334_; 
lean_dec(v_val_1325_);
v___x_1328_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1329_ = 1;
v___x_1330_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1316_, v___x_1329_);
v___x_1331_ = lean_string_append(v___x_1328_, v___x_1330_);
lean_dec_ref(v___x_1330_);
v___x_1332_ = ((lean_object*)(l_Lean_Parser_AliasTable_getUnary___redArg___closed__0));
v___x_1333_ = lean_string_append(v___x_1331_, v___x_1332_);
v_tag_1334_ = 0;
struct lean_results_1 _res = {v___x_1333_, v_tag_1334_};
return _res;
}
}
else
{
lean_object* v___x_1318_; uint8_t v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; uint8_t v_tag_1324_; 
v___x_1318_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1319_ = 1;
v___x_1320_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1316_, v___x_1319_);
v___x_1321_ = lean_string_append(v___x_1318_, v___x_1320_);
lean_dec_ref(v___x_1320_);
v___x_1322_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__1));
v___x_1323_ = lean_string_append(v___x_1321_, v___x_1322_);
v_tag_1324_ = 0;
struct lean_results_1 _res = {v___x_1323_, v_tag_1324_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___redArg___boxed(lean_object* v_aliases_1335_, lean_object* v_aliasName_1336_){
_start:
{
lean_object* v_res_1337_; 
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getUnary___redArg(v_aliases_1335_, v_aliasName_1336_);
v_res_1337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1337_, 0, _res.v0);
}
lean_dec(v_aliases_1335_);
return v_res_1337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getUnary(lean_object* v_00_u03b1_1338_, lean_object* v_aliases_1339_, lean_object* v_aliasName_1340_){
_start:
{
return l_Lean_Parser_AliasTable_getUnary___redArg(v_aliases_1339_, v_aliasName_1340_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___boxed(lean_object* v_00_u03b1_1343_, lean_object* v_aliases_1344_, lean_object* v_aliasName_1345_){
_start:
{
lean_object* v_res_1346_; 
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getUnary(v_00_u03b1_1343_, v_aliases_1344_, v_aliasName_1345_);
v_res_1346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1346_, 0, _res.v0);
}
lean_dec(v_aliases_1344_);
return v_res_1346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getBinary___redArg(lean_object* v_aliases_1348_, lean_object* v_aliasName_1349_){
_start:
{
lean_object* v___x_1350_; 
v___x_1350_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_aliases_1348_, v_aliasName_1349_);
if (!lean_is_scalar(v___x_1350_))
{
lean_object* v_val_1358_; 
v_val_1358_ = lean_ctor_get(v___x_1350_, 0);
lean_inc(v_val_1358_);
lean_dec_ref_known(v___x_1350_, 1);
if (lean_obj_tag(v_val_1358_) == 2)
{
lean_object* v_p_1359_; uint8_t v_tag_1360_; 
lean_dec(v_aliasName_1349_);
v_p_1359_ = lean_ctor_get(v_val_1358_, 0);
lean_inc(v_p_1359_);
lean_dec_ref_known(v_val_1358_, 1);
v_tag_1360_ = 1;
struct lean_results_1 _res = {v_p_1359_, v_tag_1360_};
return _res;
}
else
{
lean_object* v___x_1361_; uint8_t v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; uint8_t v_tag_1367_; 
lean_dec(v_val_1358_);
v___x_1361_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1362_ = 1;
v___x_1363_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1349_, v___x_1362_);
v___x_1364_ = lean_string_append(v___x_1361_, v___x_1363_);
lean_dec_ref(v___x_1363_);
v___x_1365_ = ((lean_object*)(l_Lean_Parser_AliasTable_getBinary___redArg___closed__0));
v___x_1366_ = lean_string_append(v___x_1364_, v___x_1365_);
v_tag_1367_ = 0;
struct lean_results_1 _res = {v___x_1366_, v_tag_1367_};
return _res;
}
}
else
{
lean_object* v___x_1351_; uint8_t v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; uint8_t v_tag_1357_; 
v___x_1351_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1352_ = 1;
v___x_1353_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1349_, v___x_1352_);
v___x_1354_ = lean_string_append(v___x_1351_, v___x_1353_);
lean_dec_ref(v___x_1353_);
v___x_1355_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__1));
v___x_1356_ = lean_string_append(v___x_1354_, v___x_1355_);
v_tag_1357_ = 0;
struct lean_results_1 _res = {v___x_1356_, v_tag_1357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___redArg___boxed(lean_object* v_aliases_1368_, lean_object* v_aliasName_1369_){
_start:
{
lean_object* v_res_1370_; 
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getBinary___redArg(v_aliases_1368_, v_aliasName_1369_);
v_res_1370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1370_, 0, _res.v0);
}
lean_dec(v_aliases_1368_);
return v_res_1370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_AliasTable_getBinary(lean_object* v_00_u03b1_1371_, lean_object* v_aliases_1372_, lean_object* v_aliasName_1373_){
_start:
{
return l_Lean_Parser_AliasTable_getBinary___redArg(v_aliases_1372_, v_aliasName_1373_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___boxed(lean_object* v_00_u03b1_1376_, lean_object* v_aliases_1377_, lean_object* v_aliasName_1378_){
_start:
{
lean_object* v_res_1379_; 
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getBinary(v_00_u03b1_1376_, v_aliases_1377_, v_aliasName_1378_);
v_res_1379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1379_, 0, _res.v0);
}
lean_dec(v_aliases_1377_);
return v_res_1379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getConstAlias___redArg(lean_object* v_mapRef_1380_, lean_object* v_aliasName_1381_){
_start:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1383_ = lean_st_ref_get(v_mapRef_1380_);
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getConst___redArg(v___x_1383_, v_aliasName_1381_);
v___x_1384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1384_, 0, _res.v0);
}
lean_dec(v___x_1383_);
return l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_1384_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___redArg___boxed(lean_object* v_mapRef_1387_, lean_object* v_aliasName_1388_, lean_object* v_a_1389_){
_start:
{
lean_object* v_res_1390_; 
{
struct lean_results_1 _res = l_Lean_Parser_getConstAlias___redArg(v_mapRef_1387_, v_aliasName_1388_);
v_res_1390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1390_, 0, _res.v0);
}
lean_dec(v_mapRef_1387_);
return v_res_1390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getConstAlias(lean_object* v_00_u03b1_1391_, lean_object* v_mapRef_1392_, lean_object* v_aliasName_1393_){
_start:
{
return l_Lean_Parser_getConstAlias___redArg(v_mapRef_1392_, v_aliasName_1393_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___boxed(lean_object* v_00_u03b1_1397_, lean_object* v_mapRef_1398_, lean_object* v_aliasName_1399_, lean_object* v_a_1400_){
_start:
{
lean_object* v_res_1401_; 
{
struct lean_results_1 _res = l_Lean_Parser_getConstAlias(v_00_u03b1_1397_, v_mapRef_1398_, v_aliasName_1399_);
v_res_1401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1401_, 0, _res.v0);
}
lean_dec(v_mapRef_1398_);
return v_res_1401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getUnaryAlias___redArg(lean_object* v_mapRef_1402_, lean_object* v_aliasName_1403_){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1405_ = lean_st_ref_get(v_mapRef_1402_);
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getUnary___redArg(v___x_1405_, v_aliasName_1403_);
v___x_1406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1406_, 0, _res.v0);
}
lean_dec(v___x_1405_);
return l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_1406_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___redArg___boxed(lean_object* v_mapRef_1409_, lean_object* v_aliasName_1410_, lean_object* v_a_1411_){
_start:
{
lean_object* v_res_1412_; 
{
struct lean_results_1 _res = l_Lean_Parser_getUnaryAlias___redArg(v_mapRef_1409_, v_aliasName_1410_);
v_res_1412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1412_, 0, _res.v0);
}
lean_dec(v_mapRef_1409_);
return v_res_1412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getUnaryAlias(lean_object* v_00_u03b1_1413_, lean_object* v_mapRef_1414_, lean_object* v_aliasName_1415_){
_start:
{
return l_Lean_Parser_getUnaryAlias___redArg(v_mapRef_1414_, v_aliasName_1415_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___boxed(lean_object* v_00_u03b1_1419_, lean_object* v_mapRef_1420_, lean_object* v_aliasName_1421_, lean_object* v_a_1422_){
_start:
{
lean_object* v_res_1423_; 
{
struct lean_results_1 _res = l_Lean_Parser_getUnaryAlias(v_00_u03b1_1419_, v_mapRef_1420_, v_aliasName_1421_);
v_res_1423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1423_, 0, _res.v0);
}
lean_dec(v_mapRef_1420_);
return v_res_1423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getBinaryAlias___redArg(lean_object* v_mapRef_1424_, lean_object* v_aliasName_1425_){
_start:
{
lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1427_ = lean_st_ref_get(v_mapRef_1424_);
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getBinary___redArg(v___x_1427_, v_aliasName_1425_);
v___x_1428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1428_, 0, _res.v0);
}
lean_dec(v___x_1427_);
return l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_1428_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___redArg___boxed(lean_object* v_mapRef_1431_, lean_object* v_aliasName_1432_, lean_object* v_a_1433_){
_start:
{
lean_object* v_res_1434_; 
{
struct lean_results_1 _res = l_Lean_Parser_getBinaryAlias___redArg(v_mapRef_1431_, v_aliasName_1432_);
v_res_1434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1434_, 0, _res.v0);
}
lean_dec(v_mapRef_1431_);
return v_res_1434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getBinaryAlias(lean_object* v_00_u03b1_1435_, lean_object* v_mapRef_1436_, lean_object* v_aliasName_1437_){
_start:
{
return l_Lean_Parser_getBinaryAlias___redArg(v_mapRef_1436_, v_aliasName_1437_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___boxed(lean_object* v_00_u03b1_1441_, lean_object* v_mapRef_1442_, lean_object* v_aliasName_1443_, lean_object* v_a_1444_){
_start:
{
lean_object* v_res_1445_; 
{
struct lean_results_1 _res = l_Lean_Parser_getBinaryAlias(v_00_u03b1_1441_, v_mapRef_1442_, v_aliasName_1443_);
v_res_1445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1445_, 0, _res.v0);
}
lean_dec(v_mapRef_1442_);
return v_res_1445_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v_tag_1449_; 
v___x_1447_ = lean_box(1);
v___x_1448_ = lean_st_mk_ref(v___x_1447_);
v_tag_1449_ = 0;
struct lean_results_1 _res = {v___x_1448_, v_tag_1449_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2____boxed(lean_object* v_a_1450_){
_start:
{
lean_object* v_res_1451_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2_();
v_res_1451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1451_, 0, _res.v0);
}
return v_res_1451_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1453_; lean_object* v___x_1454_; uint8_t v_tag_1455_; 
v___x_1453_ = lean_box(1);
v___x_1454_ = lean_st_mk_ref(v___x_1453_);
v_tag_1455_ = 0;
struct lean_results_1 _res = {v___x_1454_, v_tag_1455_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2____boxed(lean_object* v_a_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2_();
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1459_; lean_object* v___x_1460_; uint8_t v_tag_1461_; 
v___x_1459_ = lean_box(1);
v___x_1460_ = lean_st_mk_ref(v___x_1459_);
v_tag_1461_ = 0;
struct lean_results_1 _res = {v___x_1460_, v_tag_1461_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2____boxed(lean_object* v_a_1462_){
_start:
{
lean_object* v_res_1463_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2_();
v_res_1463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1463_, 0, _res.v0);
}
return v_res_1463_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(lean_object* v_t_1464_, lean_object* v_k_1465_, lean_object* v_fallback_1466_){
_start:
{
if (!lean_is_scalar(v_t_1464_))
{
lean_object* v_k_1467_; lean_object* v_v_1468_; lean_object* v_l_1469_; lean_object* v_r_1470_; uint8_t v___x_1471_; 
v_k_1467_ = lean_ctor_get(v_t_1464_, 1);
v_v_1468_ = lean_ctor_get(v_t_1464_, 2);
v_l_1469_ = lean_ctor_get(v_t_1464_, 3);
v_r_1470_ = lean_ctor_get(v_t_1464_, 4);
v___x_1471_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1465_, v_k_1467_);
switch(v___x_1471_)
{
case 0:
{
v_t_1464_ = v_l_1469_;
goto _start;
}
case 1:
{
lean_inc(v_v_1468_);
return v_v_1468_;
}
case 2:
{
v_t_1464_ = v_r_1470_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_1466_);
return v_fallback_1466_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg___boxed(lean_object* v_t_1474_, lean_object* v_k_1475_, lean_object* v_fallback_1476_){
_start:
{
lean_object* v_res_1477_; 
v_res_1477_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(v_t_1474_, v_k_1475_, v_fallback_1476_);
lean_dec(v_fallback_1476_);
lean_dec(v_k_1475_);
lean_dec(v_t_1474_);
return v_res_1477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getParserAliasInfo(lean_object* v_aliasName_1484_){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; uint8_t v_tag_1490_; 
v___x_1486_ = l_Lean_Parser_parserAliases2infoRef;
v___x_1487_ = lean_st_ref_get(v___x_1486_);
v___x_1488_ = ((lean_object*)(l_Lean_Parser_getParserAliasInfo___closed__1));
v___x_1489_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(v___x_1487_, v_aliasName_1484_, v___x_1488_);
lean_dec(v___x_1487_);
v_tag_1490_ = 0;
struct lean_results_1 _res = {v___x_1489_, v_tag_1490_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserAliasInfo___boxed(lean_object* v_aliasName_1491_, lean_object* v_a_1492_){
_start:
{
lean_object* v_res_1493_; 
{
struct lean_results_1 _res = l_Lean_Parser_getParserAliasInfo(v_aliasName_1491_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec(v_aliasName_1491_);
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0(lean_object* v_00_u03b4_1494_, lean_object* v_t_1495_, lean_object* v_k_1496_, lean_object* v_fallback_1497_){
_start:
{
lean_object* v___x_1498_; 
v___x_1498_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(v_t_1495_, v_k_1496_, v_fallback_1497_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___boxed(lean_object* v_00_u03b4_1499_, lean_object* v_t_1500_, lean_object* v_k_1501_, lean_object* v_fallback_1502_){
_start:
{
lean_object* v_res_1503_; 
v_res_1503_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0(v_00_u03b4_1499_, v_t_1500_, v_k_1501_, v_fallback_1502_);
lean_dec(v_fallback_1502_);
lean_dec(v_k_1501_);
lean_dec(v_t_1500_);
return v_res_1503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerAlias(lean_object* v_aliasName_1504_, lean_object* v_declName_1505_, lean_object* v_p_1506_, lean_object* v_kind_x3f_1507_, lean_object* v_info_1508_){
_start:
{
lean_object* v___x_1526_; lean_object* v___y_1527_; uint8_t v___y_1528_; 
v___x_1526_ = l_Lean_Parser_parserAliasesRef;
lean_inc(v_aliasName_1504_);
{
struct lean_results_1 _res = l_Lean_Parser_registerAliasCore___redArg(v___x_1526_, v_aliasName_1504_, v_p_1506_);
v___y_1527_ = _res.v0;
v___y_1528_ = _res.v1;
}
if (v___y_1528_ == 0)
{
lean_dec(v___y_1527_);
if (lean_obj_tag(v_kind_x3f_1507_) == 1)
{
lean_object* v_val_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v_val_1529_ = lean_ctor_get(v_kind_x3f_1507_, 0);
lean_inc(v_val_1529_);
lean_dec_ref_known(v_kind_x3f_1507_, 1);
v___x_1530_ = l_Lean_Parser_parserAlias2kindRef;
v___x_1531_ = lean_st_ref_take(v___x_1530_);
lean_inc(v_aliasName_1504_);
v___x_1532_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_aliasName_1504_, v_val_1529_, v___x_1531_);
v___x_1533_ = lean_st_ref_put(v___x_1530_, v___x_1532_);
goto v___jp_1510_;
}
else
{
lean_dec(v_kind_x3f_1507_);
goto v___jp_1510_;
}
}
else
{
lean_dec_ref(v_info_1508_);
lean_dec(v_kind_x3f_1507_);
lean_dec(v_declName_1505_);
lean_dec(v_aliasName_1504_);
struct lean_results_1 _res = {v___y_1527_, v___y_1528_};
return _res;
}
v___jp_1510_:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v_stackSz_x3f_1513_; uint8_t v_autoGroupArgs_1514_; lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1524_; 
v___x_1511_ = l_Lean_Parser_parserAliases2infoRef;
v___x_1512_ = lean_st_ref_take(v___x_1511_);
v_stackSz_x3f_1513_ = lean_ctor_get(v_info_1508_, 1);
v_autoGroupArgs_1514_ = lean_ctor_get_uint8(v_info_1508_, sizeof(void*)*2);
v_isSharedCheck_1524_ = !lean_is_exclusive(v_info_1508_);
if (v_isSharedCheck_1524_ == 0)
{
lean_object* v_unused_1525_; 
v_unused_1525_ = lean_ctor_get(v_info_1508_, 0);
lean_dec(v_unused_1525_);
v___x_1516_ = v_info_1508_;
v_isShared_1517_ = v_isSharedCheck_1524_;
goto v_resetjp_1515_;
}
else
{
lean_inc(v_stackSz_x3f_1513_);
lean_dec(v_info_1508_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1524_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v___x_1519_; 
if (v_isShared_1517_ == 0)
{
lean_ctor_set(v___x_1516_, 0, v_declName_1505_);
v___x_1519_ = v___x_1516_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v_declName_1505_);
lean_ctor_set(v_reuseFailAlloc_1523_, 1, v_stackSz_x3f_1513_);
lean_ctor_set_uint8(v_reuseFailAlloc_1523_, sizeof(void*)*2, v_autoGroupArgs_1514_);
v___x_1519_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; uint8_t v_tag_1522_; 
v___x_1520_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_aliasName_1504_, v___x_1519_, v___x_1512_);
v___x_1521_ = lean_st_ref_put(v___x_1511_, v___x_1520_);
v_tag_1522_ = 0;
struct lean_results_1 _res = {v___x_1521_, v_tag_1522_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAlias___boxed(lean_object* v_aliasName_1534_, lean_object* v_declName_1535_, lean_object* v_p_1536_, lean_object* v_kind_x3f_1537_, lean_object* v_info_1538_, lean_object* v_a_1539_){
_start:
{
lean_object* v_res_1540_; 
{
struct lean_results_1 _res = l_Lean_Parser_registerAlias(v_aliasName_1534_, v_declName_1535_, v_p_1536_, v_kind_x3f_1537_, v_info_1538_);
v_res_1540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1540_, 0, _res.v0);
}
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeParserParserAliasValue___lam__0(lean_object* v_p_1541_){
_start:
{
lean_object* v___x_1542_; 
v___x_1542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1542_, 0, v_p_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeForallParserParserAliasValue___lam__0(lean_object* v_p_1545_){
_start:
{
lean_object* v___x_1546_; 
v___x_1546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1546_, 0, v_p_1545_);
return v___x_1546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeForallParserForallParserAliasValue___lam__0(lean_object* v_p_1549_){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1550_, 0, v_p_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_isParserAlias(lean_object* v_aliasName_1553_){
_start:
{
lean_object* v___x_1555_; lean_object* v___y_1556_; uint8_t v___y_1557_; 
v___x_1555_ = l_Lean_Parser_parserAliasesRef;
{
struct lean_results_1 _res = l_Lean_Parser_getAlias___redArg(v___x_1555_, v_aliasName_1553_);
v___y_1556_ = _res.v0;
v___y_1557_ = _res.v1;
}
if (lean_obj_tag(v___y_1556_) == 1)
{
uint8_t v___x_1558_; uint8_t v_tag_1559_; lean_object* v___x_1560_; 
lean_dec_ref_known(v___y_1556_, 1);
v___x_1558_ = 1;
v_tag_1559_ = 0;
v___x_1560_ = lean_box(v___x_1558_);
struct lean_results_1 _res = {v___x_1560_, v_tag_1559_};
return _res;
}
else
{
uint8_t v___x_1561_; uint8_t v_tag_1562_; lean_object* v___x_1563_; 
lean_dec(v___y_1556_);
v___x_1561_ = 0;
v_tag_1562_ = 0;
v___x_1563_ = lean_box(v___x_1561_);
struct lean_results_1 _res = {v___x_1563_, v_tag_1562_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isParserAlias___boxed(lean_object* v_aliasName_1564_, lean_object* v_a_1565_){
_start:
{
lean_object* v_res_1566_; 
{
struct lean_results_1 _res = l_Lean_Parser_isParserAlias(v_aliasName_1564_);
v_res_1566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1566_, 0, _res.v0);
}
lean_dec(v_aliasName_1564_);
return v_res_1566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getSyntaxKindOfParserAlias_x3f(lean_object* v_aliasName_1567_){
_start:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v_tag_1572_; 
v___x_1569_ = l_Lean_Parser_parserAlias2kindRef;
v___x_1570_ = lean_st_ref_get(v___x_1569_);
v___x_1571_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1570_, v_aliasName_1567_);
lean_dec(v___x_1570_);
v_tag_1572_ = 0;
struct lean_results_1 _res = {v___x_1571_, v_tag_1572_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxKindOfParserAlias_x3f___boxed(lean_object* v_aliasName_1573_, lean_object* v_a_1574_){
_start:
{
lean_object* v_res_1575_; 
{
struct lean_results_1 _res = l_Lean_Parser_getSyntaxKindOfParserAlias_x3f(v_aliasName_1573_);
v_res_1575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1575_, 0, _res.v0);
}
lean_dec(v_aliasName_1573_);
return v_res_1575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_ensureUnaryParserAlias(lean_object* v_aliasName_1576_){
_start:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___y_1580_; uint8_t v___y_1581_; 
v___x_1578_ = l_Lean_Parser_parserAliasesRef;
v___x_1579_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Parser_getUnaryAlias___redArg(v___x_1578_, v_aliasName_1576_);
v___y_1580_ = _res.v0;
v___y_1581_ = _res.v1;
}
if (v___y_1581_ == 0)
{
uint8_t v_tag_1582_; 
lean_dec(v___y_1580_);
v_tag_1582_ = 0;
struct lean_results_1 _res = {v___x_1579_, v_tag_1582_};
return _res;
}
else
{
uint8_t v_tag_1583_; 
v_tag_1583_ = 1;
struct lean_results_1 _res = {v___y_1580_, v_tag_1583_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureUnaryParserAlias___boxed(lean_object* v_aliasName_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v_res_1586_; 
{
struct lean_results_1 _res = l_Lean_Parser_ensureUnaryParserAlias(v_aliasName_1584_);
v_res_1586_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1586_, 0, _res.v0);
}
return v_res_1586_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_ensureBinaryParserAlias(lean_object* v_aliasName_1587_){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___y_1591_; uint8_t v___y_1592_; 
v___x_1589_ = l_Lean_Parser_parserAliasesRef;
v___x_1590_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Parser_getBinaryAlias___redArg(v___x_1589_, v_aliasName_1587_);
v___y_1591_ = _res.v0;
v___y_1592_ = _res.v1;
}
if (v___y_1592_ == 0)
{
uint8_t v_tag_1593_; 
lean_dec(v___y_1591_);
v_tag_1593_ = 0;
struct lean_results_1 _res = {v___x_1590_, v_tag_1593_};
return _res;
}
else
{
uint8_t v_tag_1594_; 
v_tag_1594_ = 1;
struct lean_results_1 _res = {v___y_1591_, v_tag_1594_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureBinaryParserAlias___boxed(lean_object* v_aliasName_1595_, lean_object* v_a_1596_){
_start:
{
lean_object* v_res_1597_; 
{
struct lean_results_1 _res = l_Lean_Parser_ensureBinaryParserAlias(v_aliasName_1595_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
return v_res_1597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_ensureConstantParserAlias(lean_object* v_aliasName_1598_){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___y_1602_; uint8_t v___y_1603_; 
v___x_1600_ = l_Lean_Parser_parserAliasesRef;
v___x_1601_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Parser_getConstAlias___redArg(v___x_1600_, v_aliasName_1598_);
v___y_1602_ = _res.v0;
v___y_1603_ = _res.v1;
}
if (v___y_1603_ == 0)
{
uint8_t v_tag_1604_; 
lean_dec(v___y_1602_);
v_tag_1604_ = 0;
struct lean_results_1 _res = {v___x_1601_, v_tag_1604_};
return _res;
}
else
{
uint8_t v_tag_1605_; 
v_tag_1605_ = 1;
struct lean_results_1 _res = {v___y_1602_, v_tag_1605_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureConstantParserAlias___boxed(lean_object* v_aliasName_1606_, lean_object* v_a_1607_){
_start:
{
lean_object* v_res_1608_; 
{
struct lean_results_1 _res = l_Lean_Parser_ensureConstantParserAlias(v_aliasName_1606_);
v_res_1608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1608_, 0, _res.v0);
}
return v_res_1608_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserOfConstantUnsafe(lean_object* v_env_1617_, lean_object* v_opts_1618_, lean_object* v_constName_1619_, lean_object* v_compileParserDescr_1620_){
_start:
{
uint8_t v___x_1629_; lean_object* v___x_1630_; 
v___x_1629_ = 0;
v___x_1630_ = l_Lean_Environment_find_x3f(v_env_1617_, v_constName_1619_, v___x_1629_);
if (!lean_is_scalar(v___x_1630_))
{
lean_object* v_val_1638_; lean_object* v___x_1639_; 
v_val_1638_ = lean_ctor_get(v___x_1630_, 0);
lean_inc(v_val_1638_);
lean_dec_ref_known(v___x_1630_, 1);
v___x_1639_ = l_Lean_ConstantInfo_type(v_val_1638_);
lean_dec(v_val_1638_);
if (lean_ptr_tag(v___x_1639_) == 4)
{
lean_object* v_declName_1640_; 
v_declName_1640_ = lean_ctor_get(v___x_1639_, 0);
lean_inc(v_declName_1640_);
lean_dec_ref_known(v___x_1639_, 2);
if (lean_obj_tag(v_declName_1640_) == 1)
{
lean_object* v_pre_1641_; 
v_pre_1641_ = lean_ctor_get(v_declName_1640_, 0);
lean_inc(v_pre_1641_);
if (lean_obj_tag(v_pre_1641_) == 1)
{
lean_object* v_pre_1642_; 
v_pre_1642_ = lean_ctor_get(v_pre_1641_, 0);
switch(lean_obj_tag(v_pre_1642_))
{
case 1:
{
lean_object* v_pre_1643_; 
lean_inc_ref(v_pre_1642_);
lean_dec_ref(v_compileParserDescr_1620_);
v_pre_1643_ = lean_ctor_get(v_pre_1642_, 0);
if (lean_obj_tag(v_pre_1643_) == 0)
{
lean_object* v_str_1644_; lean_object* v_str_1645_; lean_object* v_str_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v_str_1644_ = lean_ctor_get(v_declName_1640_, 1);
lean_inc_ref(v_str_1644_);
lean_dec_ref_known(v_declName_1640_, 2);
v_str_1645_ = lean_ctor_get(v_pre_1641_, 1);
lean_inc_ref(v_str_1645_);
lean_dec_ref_known(v_pre_1641_, 2);
v_str_1646_ = lean_ctor_get(v_pre_1642_, 1);
lean_inc_ref(v_str_1646_);
lean_dec_ref_known(v_pre_1642_, 2);
v___x_1647_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_1648_ = lean_string_dec_eq(v_str_1646_, v___x_1647_);
lean_dec_ref(v_str_1646_);
if (v___x_1648_ == 0)
{
lean_dec_ref(v_str_1645_);
lean_dec_ref(v_str_1644_);
goto v___jp_1621_;
}
else
{
lean_object* v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__4));
v___x_1650_ = lean_string_dec_eq(v_str_1645_, v___x_1649_);
lean_dec_ref(v_str_1645_);
if (v___x_1650_ == 0)
{
lean_dec_ref(v_str_1644_);
goto v___jp_1621_;
}
else
{
lean_object* v___x_1651_; uint8_t v___x_1652_; 
v___x_1651_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__5));
v___x_1652_ = lean_string_dec_eq(v_str_1644_, v___x_1651_);
if (v___x_1652_ == 0)
{
uint8_t v___x_1653_; 
v___x_1653_ = lean_string_dec_eq(v_str_1644_, v___x_1649_);
lean_dec_ref(v_str_1644_);
if (v___x_1653_ == 0)
{
goto v___jp_1621_;
}
else
{
lean_object* v___y_1654_; uint8_t v___y_1655_; 
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_1617_, v_opts_1618_, v_constName_1619_, v___x_1653_);
v___y_1654_ = _res.v0;
v___y_1655_ = _res.v1;
}
lean_dec(v_constName_1619_);
if (v___y_1655_ == 0)
{
uint8_t v_tag_1656_; 
v_tag_1656_ = 0;
struct lean_results_1 _res = {v___y_1654_, v_tag_1656_};
return _res;
}
else
{
lean_object* v___x_1657_; lean_object* v___x_1658_; uint8_t v_tag_1659_; 
v___x_1657_ = lean_box(v___x_1653_);
v___x_1658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1657_);
lean_ctor_set(v___x_1658_, 1, v___y_1654_);
v_tag_1659_ = 1;
struct lean_results_1 _res = {v___x_1658_, v_tag_1659_};
return _res;
}
}
}
else
{
lean_object* v___y_1660_; uint8_t v___y_1661_; 
lean_dec_ref(v_str_1644_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_1617_, v_opts_1618_, v_constName_1619_, v___x_1652_);
v___y_1660_ = _res.v0;
v___y_1661_ = _res.v1;
}
lean_dec(v_constName_1619_);
if (v___y_1661_ == 0)
{
uint8_t v_tag_1662_; 
v_tag_1662_ = 0;
struct lean_results_1 _res = {v___y_1660_, v_tag_1662_};
return _res;
}
else
{
lean_object* v___x_1663_; lean_object* v___x_1664_; uint8_t v_tag_1665_; 
v___x_1663_ = lean_box(v___x_1629_);
v___x_1664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1663_);
lean_ctor_set(v___x_1664_, 1, v___y_1660_);
v_tag_1665_ = 1;
struct lean_results_1 _res = {v___x_1664_, v_tag_1665_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1642_, 2);
lean_dec_ref_known(v_pre_1641_, 2);
lean_dec_ref_known(v_declName_1640_, 2);
goto v___jp_1621_;
}
}
case 0:
{
lean_object* v_str_1666_; lean_object* v_str_1667_; lean_object* v___x_1668_; uint8_t v___x_1669_; 
v_str_1666_ = lean_ctor_get(v_declName_1640_, 1);
lean_inc_ref(v_str_1666_);
lean_dec_ref_known(v_declName_1640_, 2);
v_str_1667_ = lean_ctor_get(v_pre_1641_, 1);
lean_inc_ref(v_str_1667_);
lean_dec_ref_known(v_pre_1641_, 2);
v___x_1668_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_1669_ = lean_string_dec_eq(v_str_1667_, v___x_1668_);
lean_dec_ref(v_str_1667_);
if (v___x_1669_ == 0)
{
lean_dec_ref(v_str_1666_);
lean_dec_ref(v_compileParserDescr_1620_);
goto v___jp_1621_;
}
else
{
lean_object* v___x_1670_; uint8_t v___x_1671_; 
v___x_1670_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__6));
v___x_1671_ = lean_string_dec_eq(v_str_1666_, v___x_1670_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; uint8_t v___x_1673_; 
v___x_1672_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__7));
v___x_1673_ = lean_string_dec_eq(v_str_1666_, v___x_1672_);
lean_dec_ref(v_str_1666_);
if (v___x_1673_ == 0)
{
lean_dec_ref(v_compileParserDescr_1620_);
goto v___jp_1621_;
}
else
{
lean_object* v___y_1674_; uint8_t v___y_1675_; 
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_1617_, v_opts_1618_, v_constName_1619_, v___x_1673_);
v___y_1674_ = _res.v0;
v___y_1675_ = _res.v1;
}
lean_dec(v_constName_1619_);
if (v___y_1675_ == 0)
{
uint8_t v_tag_1676_; 
lean_dec_ref(v_compileParserDescr_1620_);
v_tag_1676_ = 0;
struct lean_results_1 _res = {v___y_1674_, v_tag_1676_};
return _res;
}
else
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_apply_1(v_compileParserDescr_1620_, v___y_1674_);
if (lean_ptr_tag(v___x_1677_) == 0)
{
lean_object* v_a_1678_; uint8_t v_tag_1679_; 
v_a_1678_ = lean_ctor_get(v___x_1677_, 0);
lean_inc(v_a_1678_);
lean_dec_ref_known(v___x_1677_, 1);
v_tag_1679_ = 0;
struct lean_results_1 _res = {v_a_1678_, v_tag_1679_};
return _res;
}
else
{
lean_object* v_a_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; uint8_t v_tag_1683_; 
v_a_1680_ = lean_ctor_get(v___x_1677_, 0);
lean_inc(v_a_1680_);
lean_dec_ref_known(v___x_1677_, 1);
v___x_1681_ = lean_box(v___x_1671_);
v___x_1682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1681_);
lean_ctor_set(v___x_1682_, 1, v_a_1680_);
v_tag_1683_ = 1;
struct lean_results_1 _res = {v___x_1682_, v_tag_1683_};
return _res;
}
}
}
}
else
{
lean_object* v___y_1684_; uint8_t v___y_1685_; 
lean_dec_ref(v_str_1666_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_1617_, v_opts_1618_, v_constName_1619_, v___x_1671_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
lean_dec(v_constName_1619_);
if (v___y_1685_ == 0)
{
uint8_t v_tag_1686_; 
lean_dec_ref(v_compileParserDescr_1620_);
v_tag_1686_ = 0;
struct lean_results_1 _res = {v___y_1684_, v_tag_1686_};
return _res;
}
else
{
lean_object* v___x_1687_; 
v___x_1687_ = lean_apply_1(v_compileParserDescr_1620_, v___y_1684_);
if (lean_ptr_tag(v___x_1687_) == 0)
{
lean_object* v_a_1688_; uint8_t v_tag_1689_; 
v_a_1688_ = lean_ctor_get(v___x_1687_, 0);
lean_inc(v_a_1688_);
lean_dec_ref_known(v___x_1687_, 1);
v_tag_1689_ = 0;
struct lean_results_1 _res = {v_a_1688_, v_tag_1689_};
return _res;
}
else
{
lean_object* v_a_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; uint8_t v_tag_1693_; 
v_a_1690_ = lean_ctor_get(v___x_1687_, 0);
lean_inc(v_a_1690_);
lean_dec_ref_known(v___x_1687_, 1);
v___x_1691_ = lean_box(v___x_1671_);
v___x_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1692_, 0, v___x_1691_);
lean_ctor_set(v___x_1692_, 1, v_a_1690_);
v_tag_1693_ = 1;
struct lean_results_1 _res = {v___x_1692_, v_tag_1693_};
return _res;
}
}
}
}
}
default: 
{
lean_dec_ref_known(v_pre_1641_, 2);
lean_dec_ref_known(v_declName_1640_, 2);
lean_dec_ref(v_compileParserDescr_1620_);
goto v___jp_1621_;
}
}
}
else
{
lean_dec(v_pre_1641_);
lean_dec_ref_known(v_declName_1640_, 2);
lean_dec_ref(v_compileParserDescr_1620_);
goto v___jp_1621_;
}
}
else
{
lean_dec(v_declName_1640_);
lean_dec_ref(v_compileParserDescr_1620_);
goto v___jp_1621_;
}
}
else
{
lean_dec_ref(v___x_1639_);
lean_dec_ref(v_compileParserDescr_1620_);
goto v___jp_1621_;
}
}
else
{
lean_object* v___x_1631_; uint8_t v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; uint8_t v_tag_1637_; 
lean_dec_ref(v_compileParserDescr_1620_);
v___x_1631_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__2));
v___x_1632_ = 1;
v___x_1633_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_constName_1619_, v___x_1632_);
v___x_1634_ = lean_string_append(v___x_1631_, v___x_1633_);
lean_dec_ref(v___x_1633_);
v___x_1635_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1));
v___x_1636_ = lean_string_append(v___x_1634_, v___x_1635_);
v_tag_1637_ = 0;
struct lean_results_1 _res = {v___x_1636_, v_tag_1637_};
return _res;
}
v___jp_1621_:
{
lean_object* v___x_1622_; uint8_t v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; uint8_t v_tag_1628_; 
v___x_1622_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__0));
v___x_1623_ = 1;
v___x_1624_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_constName_1619_, v___x_1623_);
v___x_1625_ = lean_string_append(v___x_1622_, v___x_1624_);
lean_dec_ref(v___x_1624_);
v___x_1626_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__1));
v___x_1627_ = lean_string_append(v___x_1625_, v___x_1626_);
v_tag_1628_ = 0;
struct lean_results_1 _res = {v___x_1627_, v_tag_1628_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___boxed(lean_object* v_env_1694_, lean_object* v_opts_1695_, lean_object* v_constName_1696_, lean_object* v_compileParserDescr_1697_){
_start:
{
lean_object* v_res_1698_; 
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstantUnsafe(v_env_1694_, v_opts_1695_, v_constName_1696_, v_compileParserDescr_1697_);
v_res_1698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1698_, 0, _res.v0);
}
lean_dec_ref(v_opts_1695_);
lean_dec_ref(v_env_1694_);
return v_res_1698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit___boxed(lean_object* v_env_1699_, lean_object* v_opts_1700_, lean_object* v_aliases_1701_, lean_object* v_categories_1702_, lean_object* v_a_1703_){
_start:
{
lean_object* v_res_1704_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1699_, v_opts_1700_, v_aliases_1701_, v_categories_1702_, v_a_1703_);
v_res_1704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1704_, 0, _res.v0);
}
return v_res_1704_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(lean_object* v_env_1705_, lean_object* v_opts_1706_, lean_object* v_aliases_1707_, lean_object* v_categories_1708_, lean_object* v_a_1709_){
_start:
{
switch(lean_ptr_tag(v_a_1709_))
{
case 0:
{
lean_object* v_name_1710_; lean_object* v___y_1711_; uint8_t v___y_1712_; 
lean_dec_ref(v_categories_1708_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
v_name_1710_ = lean_ctor_get(v_a_1709_, 0);
lean_inc(v_name_1710_);
lean_dec_ref_known(v_a_1709_, 1);
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getConst___redArg(v_aliases_1707_, v_name_1710_);
v___y_1711_ = _res.v0;
v___y_1712_ = _res.v1;
}
lean_dec(v_aliases_1707_);
struct lean_results_1 _res = {v___y_1711_, v___y_1712_};
return _res;
}
case 1:
{
lean_object* v_name_1713_; lean_object* v_p_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; 
v_name_1713_ = lean_ctor_get(v_a_1709_, 0);
lean_inc(v_name_1713_);
v_p_1714_ = lean_ctor_get(v_a_1709_, 1);
lean_inc_ref(v_p_1714_);
lean_dec_ref_known(v_a_1709_, 2);
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getUnary___redArg(v_aliases_1707_, v_name_1713_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
if (v___y_1716_ == 0)
{
uint8_t v_tag_1717_; 
lean_dec_ref(v_p_1714_);
lean_dec_ref(v_categories_1708_);
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
v_tag_1717_ = 0;
struct lean_results_1 _res = {v___y_1715_, v_tag_1717_};
return _res;
}
else
{
lean_object* v___y_1718_; uint8_t v___y_1719_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_p_1714_);
v___y_1718_ = _res.v0;
v___y_1719_ = _res.v1;
}
if (v___y_1719_ == 0)
{
lean_dec(v___y_1715_);
struct lean_results_1 _res = {v___y_1718_, v___y_1719_};
return _res;
}
else
{
lean_object* v___x_1720_; uint8_t v_tag_1721_; 
v___x_1720_ = lean_apply_1(v___y_1715_, v___y_1718_);
v_tag_1721_ = 1;
struct lean_results_1 _res = {v___x_1720_, v_tag_1721_};
return _res;
}
}
}
case 2:
{
lean_object* v_name_1722_; lean_object* v_p_u2081_1723_; lean_object* v_p_u2082_1724_; lean_object* v___y_1725_; uint8_t v___y_1726_; 
v_name_1722_ = lean_ctor_get(v_a_1709_, 0);
lean_inc(v_name_1722_);
v_p_u2081_1723_ = lean_ctor_get(v_a_1709_, 1);
lean_inc_ref(v_p_u2081_1723_);
v_p_u2082_1724_ = lean_ctor_get(v_a_1709_, 2);
lean_inc_ref(v_p_u2082_1724_);
lean_dec_ref_known(v_a_1709_, 3);
{
struct lean_results_1 _res = l_Lean_Parser_AliasTable_getBinary___redArg(v_aliases_1707_, v_name_1722_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
if (v___y_1726_ == 0)
{
uint8_t v_tag_1727_; 
lean_dec_ref(v_p_u2082_1724_);
lean_dec_ref(v_p_u2081_1723_);
lean_dec_ref(v_categories_1708_);
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
v_tag_1727_ = 0;
struct lean_results_1 _res = {v___y_1725_, v_tag_1727_};
return _res;
}
else
{
lean_object* v___y_1728_; uint8_t v___y_1729_; 
lean_inc_ref(v_categories_1708_);
lean_inc(v_aliases_1707_);
lean_inc_ref(v_opts_1706_);
lean_inc_ref(v_env_1705_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_p_u2081_1723_);
v___y_1728_ = _res.v0;
v___y_1729_ = _res.v1;
}
if (v___y_1729_ == 0)
{
lean_dec(v___y_1725_);
lean_dec_ref(v_p_u2082_1724_);
lean_dec_ref(v_categories_1708_);
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
struct lean_results_1 _res = {v___y_1728_, v___y_1729_};
return _res;
}
else
{
lean_object* v___y_1730_; uint8_t v___y_1731_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_p_u2082_1724_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_dec(v___y_1728_);
lean_dec(v___y_1725_);
struct lean_results_1 _res = {v___y_1730_, v___y_1731_};
return _res;
}
else
{
lean_object* v___x_1732_; uint8_t v_tag_1733_; 
v___x_1732_ = lean_apply_2(v___y_1725_, v___y_1728_, v___y_1730_);
v_tag_1733_ = 1;
struct lean_results_1 _res = {v___x_1732_, v_tag_1733_};
return _res;
}
}
}
}
case 3:
{
lean_object* v_kind_1734_; lean_object* v_prec_1735_; lean_object* v_p_1736_; lean_object* v___y_1737_; uint8_t v___y_1738_; 
v_kind_1734_ = lean_ctor_get(v_a_1709_, 0);
lean_inc(v_kind_1734_);
v_prec_1735_ = lean_ctor_get(v_a_1709_, 1);
lean_inc(v_prec_1735_);
v_p_1736_ = lean_ctor_get(v_a_1709_, 2);
lean_inc_ref(v_p_1736_);
lean_dec_ref_known(v_a_1709_, 3);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_p_1736_);
v___y_1737_ = _res.v0;
v___y_1738_ = _res.v1;
}
if (v___y_1738_ == 0)
{
lean_dec(v_prec_1735_);
lean_dec(v_kind_1734_);
struct lean_results_1 _res = {v___y_1737_, v___y_1738_};
return _res;
}
else
{
lean_object* v___x_1739_; uint8_t v_tag_1740_; 
v___x_1739_ = l_Lean_Parser_leadingNode(v_kind_1734_, v_prec_1735_, v___y_1737_);
v_tag_1740_ = 1;
struct lean_results_1 _res = {v___x_1739_, v_tag_1740_};
return _res;
}
}
case 4:
{
lean_object* v_kind_1741_; lean_object* v_prec_1742_; lean_object* v_lhsPrec_1743_; lean_object* v_p_1744_; lean_object* v___y_1745_; uint8_t v___y_1746_; 
v_kind_1741_ = lean_ctor_get(v_a_1709_, 0);
lean_inc(v_kind_1741_);
v_prec_1742_ = lean_ctor_get(v_a_1709_, 1);
lean_inc(v_prec_1742_);
v_lhsPrec_1743_ = lean_ctor_get(v_a_1709_, 2);
lean_inc(v_lhsPrec_1743_);
v_p_1744_ = lean_ctor_get(v_a_1709_, 3);
lean_inc_ref(v_p_1744_);
lean_dec_ref_known(v_a_1709_, 4);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_p_1744_);
v___y_1745_ = _res.v0;
v___y_1746_ = _res.v1;
}
if (v___y_1746_ == 0)
{
lean_dec(v_lhsPrec_1743_);
lean_dec(v_prec_1742_);
lean_dec(v_kind_1741_);
struct lean_results_1 _res = {v___y_1745_, v___y_1746_};
return _res;
}
else
{
lean_object* v___x_1747_; uint8_t v_tag_1748_; 
v___x_1747_ = l_Lean_Parser_trailingNode(v_kind_1741_, v_prec_1742_, v_lhsPrec_1743_, v___y_1745_);
v_tag_1748_ = 1;
struct lean_results_1 _res = {v___x_1747_, v_tag_1748_};
return _res;
}
}
case 5:
{
lean_object* v_val_1749_; lean_object* v___x_1750_; uint8_t v_tag_1751_; 
lean_dec_ref(v_categories_1708_);
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
v_val_1749_ = lean_ctor_get(v_a_1709_, 0);
lean_inc_ref(v_val_1749_);
lean_dec_ref_known(v_a_1709_, 1);
v___x_1750_ = l_Lean_Parser_symbol(v_val_1749_);
v_tag_1751_ = 1;
struct lean_results_1 _res = {v___x_1750_, v_tag_1751_};
return _res;
}
case 6:
{
lean_object* v_val_1752_; uint8_t v_includeIdent_1753_; lean_object* v___x_1754_; uint8_t v_tag_1755_; 
lean_dec_ref(v_categories_1708_);
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
v_val_1752_ = lean_ctor_get(v_a_1709_, 0);
lean_inc_ref(v_val_1752_);
v_includeIdent_1753_ = lean_ctor_get_uint8(v_a_1709_, sizeof(void*)*1);
lean_dec_ref_known(v_a_1709_, 1);
v___x_1754_ = l_Lean_Parser_nonReservedSymbol(v_val_1752_, v_includeIdent_1753_);
v_tag_1755_ = 1;
struct lean_results_1 _res = {v___x_1754_, v_tag_1755_};
return _res;
}
case 7:
{
lean_object* v_catName_1756_; lean_object* v_rbp_1757_; lean_object* v___x_1758_; 
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
v_catName_1756_ = lean_ctor_get(v_a_1709_, 0);
lean_inc(v_catName_1756_);
v_rbp_1757_ = lean_ctor_get(v_a_1709_, 1);
lean_inc(v_rbp_1757_);
lean_dec_ref_known(v_a_1709_, 2);
v___x_1758_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_1708_, v_catName_1756_);
lean_dec_ref(v_categories_1708_);
if (!lean_is_scalar(v___x_1758_))
{
lean_object* v___x_1761_; uint8_t v_tag_1762_; 
lean_dec_ref_known(v___x_1758_, 1);
v___x_1761_ = l_Lean_Parser_categoryParser(v_catName_1756_, v_rbp_1757_);
v_tag_1762_ = 1;
struct lean_results_1 _res = {v___x_1761_, v_tag_1762_};
return _res;
}
else
{
lean_dec(v_rbp_1757_);
return l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_1756_);
}
}
case 8:
{
lean_object* v_declName_1763_; lean_object* v___x_1764_; lean_object* v___y_1765_; uint8_t v___y_1766_; 
v_declName_1763_ = lean_ctor_get(v_a_1709_, 0);
lean_inc(v_declName_1763_);
lean_dec_ref_known(v_a_1709_, 1);
lean_inc_ref(v_opts_1706_);
lean_inc_ref(v_env_1705_);
v___x_1764_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit___boxed), 5, 4);
lean_closure_set(v___x_1764_, 0, v_env_1705_);
lean_closure_set(v___x_1764_, 1, v_opts_1706_);
lean_closure_set(v___x_1764_, 2, v_aliases_1707_);
lean_closure_set(v___x_1764_, 3, v_categories_1708_);
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstantUnsafe(v_env_1705_, v_opts_1706_, v_declName_1763_, v___x_1764_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
if (v___y_1766_ == 0)
{
uint8_t v_tag_1767_; 
v_tag_1767_ = 0;
struct lean_results_1 _res = {v___y_1765_, v_tag_1767_};
return _res;
}
else
{
lean_object* v_snd_1768_; uint8_t v_tag_1769_; 
v_snd_1768_ = lean_ctor_get(v___y_1765_, 1);
lean_inc(v_snd_1768_);
lean_dec(v___y_1765_);
v_tag_1769_ = 1;
struct lean_results_1 _res = {v_snd_1768_, v_tag_1769_};
return _res;
}
}
case 9:
{
lean_object* v_name_1770_; lean_object* v_kind_1771_; lean_object* v_p_1772_; lean_object* v___y_1773_; uint8_t v___y_1774_; 
v_name_1770_ = lean_ctor_get(v_a_1709_, 0);
lean_inc_ref(v_name_1770_);
v_kind_1771_ = lean_ctor_get(v_a_1709_, 1);
lean_inc(v_kind_1771_);
v_p_1772_ = lean_ctor_get(v_a_1709_, 2);
lean_inc_ref(v_p_1772_);
lean_dec_ref_known(v_a_1709_, 3);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_p_1772_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
if (v___y_1774_ == 0)
{
lean_dec(v_kind_1771_);
lean_dec_ref(v_name_1770_);
struct lean_results_1 _res = {v___y_1773_, v___y_1774_};
return _res;
}
else
{
uint8_t v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; uint8_t v_tag_1778_; 
v___x_1775_ = 1;
lean_inc(v_kind_1771_);
v___x_1776_ = l_Lean_Parser_nodeWithAntiquot(v_name_1770_, v_kind_1771_, v___y_1773_, v___x_1775_);
v___x_1777_ = l_Lean_Parser_withCache(v_kind_1771_, v___x_1776_);
v_tag_1778_ = 1;
struct lean_results_1 _res = {v___x_1777_, v_tag_1778_};
return _res;
}
}
case 10:
{
lean_object* v_p_1779_; lean_object* v_sep_1780_; lean_object* v_psep_1781_; uint8_t v_allowTrailingSep_1782_; lean_object* v___y_1783_; uint8_t v___y_1784_; 
v_p_1779_ = lean_ctor_get(v_a_1709_, 0);
lean_inc_ref(v_p_1779_);
v_sep_1780_ = lean_ctor_get(v_a_1709_, 1);
lean_inc_ref(v_sep_1780_);
v_psep_1781_ = lean_ctor_get(v_a_1709_, 2);
lean_inc_ref(v_psep_1781_);
v_allowTrailingSep_1782_ = lean_ctor_get_uint8(v_a_1709_, sizeof(void*)*3);
lean_dec_ref_known(v_a_1709_, 3);
lean_inc_ref(v_categories_1708_);
lean_inc(v_aliases_1707_);
lean_inc_ref(v_opts_1706_);
lean_inc_ref(v_env_1705_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_p_1779_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
if (v___y_1784_ == 0)
{
lean_dec_ref(v_psep_1781_);
lean_dec_ref(v_sep_1780_);
lean_dec_ref(v_categories_1708_);
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
struct lean_results_1 _res = {v___y_1783_, v___y_1784_};
return _res;
}
else
{
lean_object* v___y_1785_; uint8_t v___y_1786_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_psep_1781_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
if (v___y_1786_ == 0)
{
lean_dec(v___y_1783_);
lean_dec_ref(v_sep_1780_);
struct lean_results_1 _res = {v___y_1785_, v___y_1786_};
return _res;
}
else
{
lean_object* v___x_1787_; uint8_t v_tag_1788_; 
v___x_1787_ = l_Lean_Parser_sepBy(v___y_1783_, v_sep_1780_, v___y_1785_, v_allowTrailingSep_1782_);
v_tag_1788_ = 1;
struct lean_results_1 _res = {v___x_1787_, v_tag_1788_};
return _res;
}
}
}
case 11:
{
lean_object* v_p_1789_; lean_object* v_sep_1790_; lean_object* v_psep_1791_; uint8_t v_allowTrailingSep_1792_; lean_object* v___y_1793_; uint8_t v___y_1794_; 
v_p_1789_ = lean_ctor_get(v_a_1709_, 0);
lean_inc_ref(v_p_1789_);
v_sep_1790_ = lean_ctor_get(v_a_1709_, 1);
lean_inc_ref(v_sep_1790_);
v_psep_1791_ = lean_ctor_get(v_a_1709_, 2);
lean_inc_ref(v_psep_1791_);
v_allowTrailingSep_1792_ = lean_ctor_get_uint8(v_a_1709_, sizeof(void*)*3);
lean_dec_ref_known(v_a_1709_, 3);
lean_inc_ref(v_categories_1708_);
lean_inc(v_aliases_1707_);
lean_inc_ref(v_opts_1706_);
lean_inc_ref(v_env_1705_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_p_1789_);
v___y_1793_ = _res.v0;
v___y_1794_ = _res.v1;
}
if (v___y_1794_ == 0)
{
lean_dec_ref(v_psep_1791_);
lean_dec_ref(v_sep_1790_);
lean_dec_ref(v_categories_1708_);
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
struct lean_results_1 _res = {v___y_1793_, v___y_1794_};
return _res;
}
else
{
lean_object* v___y_1795_; uint8_t v___y_1796_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1705_, v_opts_1706_, v_aliases_1707_, v_categories_1708_, v_psep_1791_);
v___y_1795_ = _res.v0;
v___y_1796_ = _res.v1;
}
if (v___y_1796_ == 0)
{
lean_dec(v___y_1793_);
lean_dec_ref(v_sep_1790_);
struct lean_results_1 _res = {v___y_1795_, v___y_1796_};
return _res;
}
else
{
lean_object* v___x_1797_; uint8_t v_tag_1798_; 
v___x_1797_ = l_Lean_Parser_sepBy1(v___y_1793_, v_sep_1790_, v___y_1795_, v_allowTrailingSep_1792_);
v_tag_1798_ = 1;
struct lean_results_1 _res = {v___x_1797_, v_tag_1798_};
return _res;
}
}
}
case 12:
{
lean_object* v_val_1799_; lean_object* v_asciiVal_1800_; lean_object* v___x_1801_; uint8_t v_tag_1802_; 
lean_dec_ref(v_categories_1708_);
lean_dec(v_aliases_1707_);
lean_dec_ref(v_opts_1706_);
lean_dec_ref(v_env_1705_);
v_val_1799_ = lean_ctor_get(v_a_1709_, 0);
lean_inc_ref(v_val_1799_);
v_asciiVal_1800_ = lean_ctor_get(v_a_1709_, 1);
lean_inc_ref(v_asciiVal_1800_);
lean_dec_ref_known(v_a_1709_, 2);
v___x_1801_ = l_Lean_Parser_unicodeSymbol___redArg(v_val_1799_, v_asciiVal_1800_);
v_tag_1802_ = 1;
struct lean_results_1 _res = {v___x_1801_, v_tag_1802_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_compileParserDescrCore(lean_object* v_env_1803_, lean_object* v_opts_1804_, lean_object* v_aliases_1805_, lean_object* v_categories_1806_, lean_object* v_d_1807_){
_start:
{
return l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1803_, v_opts_1804_, v_aliases_1805_, v_categories_1806_, v_d_1807_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescrCore___boxed(lean_object* v_env_1810_, lean_object* v_opts_1811_, lean_object* v_aliases_1812_, lean_object* v_categories_1813_, lean_object* v_d_1814_){
_start:
{
lean_object* v_res_1815_; 
{
struct lean_results_1 _res = l_Lean_Parser_compileParserDescrCore(v_env_1810_, v_opts_1811_, v_aliases_1812_, v_categories_1813_, v_d_1814_);
v_res_1815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1815_, 0, _res.v0);
}
return v_res_1815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_compileParserDescr(lean_object* v_categories_1816_, lean_object* v_d_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_env_1820_; lean_object* v_opts_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; 
v_env_1820_ = lean_ctor_get(v_a_1818_, 0);
v_opts_1821_ = lean_ctor_get(v_a_1818_, 1);
v___x_1822_ = l_Lean_Parser_parserAliasesRef;
v___x_1823_ = lean_st_ref_get(v___x_1822_);
lean_inc_ref(v_opts_1821_);
lean_inc_ref(v_env_1820_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1820_, v_opts_1821_, v___x_1823_, v_categories_1816_, v_d_1817_);
v___x_1824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1824_, 0, _res.v0);
}
return l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_1824_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescr___boxed(lean_object* v_categories_1827_, lean_object* v_d_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_){
_start:
{
lean_object* v_res_1831_; 
{
struct lean_results_1 _res = l_Lean_Parser_compileParserDescr(v_categories_1827_, v_d_1828_, v_a_1829_);
v_res_1831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1831_, 0, _res.v0);
}
lean_dec_ref(v_a_1829_);
return v_res_1831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserOfConstantCore___lam__0(lean_object* v_env_1832_, lean_object* v_opts_1833_, lean_object* v_aliases_1834_, lean_object* v_categories_1835_, lean_object* v___y_1836_){
_start:
{
return l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1832_, v_opts_1833_, v_aliases_1834_, v_categories_1835_, v___y_1836_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantCore___lam__0___boxed(lean_object* v_env_1839_, lean_object* v_opts_1840_, lean_object* v_aliases_1841_, lean_object* v_categories_1842_, lean_object* v___y_1843_){
_start:
{
lean_object* v_res_1844_; 
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstantCore___lam__0(v_env_1839_, v_opts_1840_, v_aliases_1841_, v_categories_1842_, v___y_1843_);
v_res_1844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1844_, 0, _res.v0);
}
return v_res_1844_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserOfConstantCore(lean_object* v_env_1845_, lean_object* v_opts_1846_, lean_object* v_aliases_1847_, lean_object* v_categories_1848_, lean_object* v_constName_1849_){
_start:
{
lean_object* v___f_1850_; lean_object* v___y_1851_; uint8_t v___y_1852_; 
lean_inc_ref(v_opts_1846_);
lean_inc_ref(v_env_1845_);
v___f_1850_ = lean_alloc_closure((void*)(l_Lean_Parser_mkParserOfConstantCore___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1850_, 0, v_env_1845_);
lean_closure_set(v___f_1850_, 1, v_opts_1846_);
lean_closure_set(v___f_1850_, 2, v_aliases_1847_);
lean_closure_set(v___f_1850_, 3, v_categories_1848_);
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstantUnsafe(v_env_1845_, v_opts_1846_, v_constName_1849_, v___f_1850_);
v___y_1851_ = _res.v0;
v___y_1852_ = _res.v1;
}
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
struct lean_results_1 _res = {v___y_1851_, v___y_1852_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantCore___boxed(lean_object* v_env_1853_, lean_object* v_opts_1854_, lean_object* v_aliases_1855_, lean_object* v_categories_1856_, lean_object* v_constName_1857_){
_start:
{
lean_object* v_res_1858_; 
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstantCore(v_env_1853_, v_opts_1854_, v_aliases_1855_, v_categories_1856_, v_constName_1857_);
v_res_1858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1858_, 0, _res.v0);
}
return v_res_1858_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserOfConstant(lean_object* v_categories_1859_, lean_object* v_constName_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v_env_1863_; lean_object* v_opts_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; 
v_env_1863_ = lean_ctor_get(v_a_1861_, 0);
v_opts_1864_ = lean_ctor_get(v_a_1861_, 1);
v___x_1865_ = l_Lean_Parser_parserAliasesRef;
v___x_1866_ = lean_st_ref_get(v___x_1865_);
lean_inc_ref(v_opts_1864_);
lean_inc_ref(v_env_1863_);
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstantCore(v_env_1863_, v_opts_1864_, v___x_1866_, v_categories_1859_, v_constName_1860_);
v___x_1867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1867_, 0, _res.v0);
}
return l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_1867_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstant___boxed(lean_object* v_categories_1870_, lean_object* v_constName_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_){
_start:
{
lean_object* v_res_1874_; 
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstant(v_categories_1870_, v_constName_1871_, v_a_1872_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
lean_dec_ref(v_a_1872_);
return v_res_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; uint8_t v_tag_1878_; 
v___x_1876_ = lean_box(0);
v___x_1877_ = lean_st_mk_ref(v___x_1876_);
v_tag_1878_ = 0;
struct lean_results_1 _res = {v___x_1877_, v_tag_1878_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2____boxed(lean_object* v_a_1879_){
_start:
{
lean_object* v_res_1880_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2_();
v_res_1880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1880_, 0, _res.v0);
}
return v_res_1880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerParserAttributeHook(lean_object* v_hook_1881_){
_start:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; uint8_t v_tag_1887_; 
v___x_1883_ = l_Lean_Parser_parserAttributeHooks;
v___x_1884_ = lean_st_ref_take(v___x_1883_);
v___x_1885_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1885_, 0, v_hook_1881_);
lean_ctor_set(v___x_1885_, 1, v___x_1884_);
v___x_1886_ = lean_st_ref_put(v___x_1883_, v___x_1885_);
v_tag_1887_ = 0;
struct lean_results_1 _res = {v___x_1886_, v_tag_1887_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserAttributeHook___boxed(lean_object* v_hook_1888_, lean_object* v_a_1889_){
_start:
{
lean_object* v_res_1890_; 
{
struct lean_results_1 _res = l_Lean_Parser_registerParserAttributeHook(v_hook_1888_);
v_res_1890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1890_, 0, _res.v0);
}
return v_res_1890_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0(lean_object* v_catName_1891_, lean_object* v_declName_1892_, uint8_t v_builtin_1893_, lean_object* v_as_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_){
_start:
{
if (!lean_is_scalar(v_as_1894_))
{
lean_object* v_head_1900_; lean_object* v_tail_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; 
v_head_1900_ = lean_ctor_get(v_as_1894_, 0);
lean_inc(v_head_1900_);
v_tail_1901_ = lean_ctor_get(v_as_1894_, 1);
lean_inc(v_tail_1901_);
lean_dec_ref_known(v_as_1894_, 2);
v___x_1902_ = lean_box(v_builtin_1893_);
lean_inc(v___y_1896_);
lean_inc_ref(v___y_1895_);
lean_inc(v_declName_1892_);
lean_inc(v_catName_1891_);
v___x_1903_ = lean_apply_6(v_head_1900_, v_catName_1891_, v_declName_1892_, v___x_1902_, v___y_1895_, v___y_1896_, lean_box(0));
if (lean_ptr_tag(v___x_1903_) == 0)
{
lean_dec_ref_known(v___x_1903_, 1);
v_as_1894_ = v_tail_1901_;
goto _start;
}
else
{
lean_dec(v_tail_1901_);
lean_dec(v_declName_1892_);
lean_dec(v_catName_1891_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1903_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1903_);
lean_dec_ref(v___x_1903_);
return _res;
}
}
else
{
lean_object* v___x_1898_; uint8_t v_tag_1899_; 
lean_dec(v_declName_1892_);
lean_dec(v_catName_1891_);
v___x_1898_ = lean_box(0);
v_tag_1899_ = 0;
struct lean_results_1 _res = {v___x_1898_, v_tag_1899_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0___boxed(lean_object* v_catName_1906_, lean_object* v_declName_1907_, lean_object* v_builtin_1908_, lean_object* v_as_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_){
_start:
{
uint8_t v_builtin_boxed_1913_; lean_object* v_res_1914_; 
v_builtin_boxed_1913_ = lean_unbox(v_builtin_1908_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0(v_catName_1906_, v_declName_1907_, v_builtin_boxed_1913_, v_as_1909_, v___y_1910_, v___y_1911_);
v_res_1914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1914_, 0, _res.v0);
}
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
return v_res_1914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_runParserAttributeHooks(lean_object* v_catName_1915_, lean_object* v_declName_1916_, uint8_t v_builtin_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1921_ = l_Lean_Parser_parserAttributeHooks;
v___x_1922_ = lean_st_ref_get(v___x_1921_);
return l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0(v_catName_1915_, v_declName_1916_, v_builtin_1917_, v___x_1922_, v_a_1918_, v_a_1919_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_runParserAttributeHooks___boxed(lean_object* v_catName_1925_, lean_object* v_declName_1926_, lean_object* v_builtin_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_){
_start:
{
uint8_t v_builtin_boxed_1931_; lean_object* v_res_1932_; 
v_builtin_boxed_1931_ = lean_unbox(v_builtin_1927_);
{
struct lean_results_1 _res = l_Lean_Parser_runParserAttributeHooks(v_catName_1925_, v_declName_1926_, v_builtin_boxed_1931_, v_a_1928_, v_a_1929_);
v_res_1932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1932_, 0, _res.v0);
}
lean_dec(v_a_1929_);
lean_dec_ref(v_a_1928_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object* v_stx_1935_){
_start:
{
lean_object* v___x_1936_; 
v___x_1936_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
return v___x_1936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object* v_stx_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(v_stx_1937_);
lean_dec(v_stx_1937_);
return v_res_1938_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object* v___x_1939_, lean_object* v_decl_1940_, lean_object* v_stx_1941_, uint8_t v_x_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_){
_start:
{
lean_object* v___y_1946_; uint8_t v___y_1947_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_1941_, v___y_1943_, v___y_1944_);
v___y_1946_ = _res.v0;
v___y_1947_ = _res.v1;
}
if (v___y_1947_ == 0)
{
uint8_t v___x_1948_; 
lean_dec(v___y_1946_);
v___x_1948_ = 1;
return l_Lean_Parser_runParserAttributeHooks(v___x_1939_, v_decl_1940_, v___x_1948_, v___y_1943_, v___y_1944_);
}
else
{
lean_dec(v_decl_1940_);
lean_dec(v___x_1939_);
struct lean_results_1 _res = {v___y_1946_, v___y_1947_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object* v___x_1951_, lean_object* v_decl_1952_, lean_object* v_stx_1953_, lean_object* v_x_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
uint8_t v_x_959__boxed_1958_; lean_object* v_res_1959_; 
v_x_959__boxed_1958_ = lean_unbox(v_x_1954_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(v___x_1951_, v_decl_1952_, v_stx_1953_, v_x_959__boxed_1958_, v___y_1955_, v___y_1956_);
v_res_1959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1959_, 0, _res.v0);
}
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
return v_res_1959_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; 
v___x_1960_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_1961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1960_);
return v___x_1961_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1962_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1963_ = lean_unsigned_to_nat(0u);
v___x_1964_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1963_);
lean_ctor_set(v___x_1964_, 1, v___x_1963_);
lean_ctor_set(v___x_1964_, 2, v___x_1963_);
lean_ctor_set(v___x_1964_, 3, v___x_1963_);
lean_ctor_set(v___x_1964_, 4, v___x_1962_);
lean_ctor_set(v___x_1964_, 5, v___x_1962_);
lean_ctor_set(v___x_1964_, 6, v___x_1962_);
lean_ctor_set(v___x_1964_, 7, v___x_1962_);
lean_ctor_set(v___x_1964_, 8, v___x_1962_);
lean_ctor_set(v___x_1964_, 9, v___x_1962_);
lean_ctor_set(v___x_1964_, 10, v___x_1962_);
return v___x_1964_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; 
v___x_1965_ = lean_unsigned_to_nat(32u);
v___x_1966_ = lean_mk_empty_array_with_capacity(v___x_1965_);
v___x_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1966_);
return v___x_1967_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3(void){
_start:
{
size_t v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___x_1968_ = ((size_t)5ULL);
v___x_1969_ = lean_unsigned_to_nat(0u);
v___x_1970_ = lean_unsigned_to_nat(32u);
v___x_1971_ = lean_mk_empty_array_with_capacity(v___x_1970_);
v___x_1972_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2);
v___x_1973_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
lean_ctor_set(v___x_1973_, 1, v___x_1971_);
lean_ctor_set(v___x_1973_, 2, v___x_1969_);
lean_ctor_set(v___x_1973_, 3, v___x_1969_);
lean_ctor_set_usize(v___x_1973_, 4, v___x_1968_);
return v___x_1973_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1974_ = lean_box(1);
v___x_1975_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_1976_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1977_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
lean_ctor_set(v___x_1977_, 1, v___x_1975_);
lean_ctor_set(v___x_1977_, 2, v___x_1974_);
return v___x_1977_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_){
_start:
{
lean_object* v___x_1982_; lean_object* v_toCold_1983_; lean_object* v_env_1984_; lean_object* v_options_1985_; uint8_t v___x_1986_; lean_object* v_env_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; uint8_t v_tag_1992_; 
v___x_1982_ = lean_st_ref_get(v___y_1980_);
v_toCold_1983_ = lean_ctor_get(v___y_1979_, 0);
v_env_1984_ = lean_ctor_get(v___x_1982_, 0);
lean_inc_ref(v_env_1984_);
lean_dec(v___x_1982_);
v_options_1985_ = lean_ctor_get(v_toCold_1983_, 2);
v___x_1986_ = 0;
v_env_1987_ = l_Lean_Environment_setRecordingDeps(v_env_1984_, v___x_1986_);
v___x_1988_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_1989_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4);
lean_inc_ref(v_options_1985_);
v___x_1990_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1990_, 0, v_env_1987_);
lean_ctor_set(v___x_1990_, 1, v___x_1988_);
lean_ctor_set(v___x_1990_, 2, v___x_1989_);
lean_ctor_set(v___x_1990_, 3, v_options_1985_);
v___x_1991_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
lean_ctor_set(v___x_1991_, 1, v_msgData_1978_);
v_tag_1992_ = 0;
struct lean_results_1 _res = {v___x_1991_, v_tag_1992_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v_res_1997_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0(v_msgData_1993_, v___y_1994_, v___y_1995_);
v_res_1997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1997_, 0, _res.v0);
}
lean_dec(v___y_1995_);
lean_dec_ref(v___y_1994_);
return v_res_1997_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_){
_start:
{
lean_object* v_ref_2002_; lean_object* v___y_2003_; uint8_t v___y_2004_; lean_object* v___x_2005_; uint8_t v_tag_2006_; 
v_ref_2002_ = lean_ctor_get(v___y_1999_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0(v_msg_1998_, v___y_1999_, v___y_2000_);
v___y_2003_ = _res.v0;
v___y_2004_ = _res.v1;
}
lean_inc(v_ref_2002_);
v___x_2005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2005_, 0, v_ref_2002_);
lean_ctor_set(v___x_2005_, 1, v___y_2003_);
v_tag_2006_ = 1;
struct lean_results_1 _res = {v___x_2005_, v_tag_2006_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_){
_start:
{
lean_object* v_res_2011_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v_msg_2007_, v___y_2008_, v___y_2009_);
v_res_2011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2011_, 0, _res.v0);
}
lean_dec(v___y_2009_);
lean_dec_ref(v___y_2008_);
return v_res_2011_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2013_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2014_ = l_Lean_stringToMessageData(v___x_2013_);
return v___x_2014_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2016_; lean_object* v___x_2017_; 
v___x_2016_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2017_ = l_Lean_stringToMessageData(v___x_2016_);
return v___x_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object* v___x_2018_, lean_object* v_decl_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_){
_start:
{
lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2023_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2024_ = l_Lean_MessageData_ofName(v___x_2018_);
v___x_2025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2023_);
lean_ctor_set(v___x_2025_, 1, v___x_2024_);
v___x_2026_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2027_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2027_, 0, v___x_2025_);
lean_ctor_set(v___x_2027_, 1, v___x_2026_);
return l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_2027_, v___y_2020_, v___y_2021_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object* v___x_2030_, lean_object* v_decl_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_){
_start:
{
lean_object* v_res_2035_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(v___x_2030_, v_decl_2031_, v___y_2032_, v___y_2033_);
v_res_2035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2035_, 0, _res.v0);
}
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
lean_dec(v_decl_2031_);
return v_res_2035_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2079_ = lean_unsigned_to_nat(3646333153u);
v___x_2080_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2081_ = l_Lean_Name_num___override(v___x_2080_, v___x_2079_);
return v___x_2081_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; 
v___x_2083_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2084_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2085_ = l_Lean_Name_str___override(v___x_2084_, v___x_2083_);
return v___x_2085_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; 
v___x_2087_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2088_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2089_ = l_Lean_Name_str___override(v___x_2088_, v___x_2087_);
return v___x_2089_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2090_ = lean_unsigned_to_nat(2u);
v___x_2091_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2092_ = l_Lean_Name_num___override(v___x_2091_, v___x_2090_);
return v___x_2092_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2099_ = 0;
v___x_2100_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__27_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2101_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__25_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2102_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2103_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2103_, 0, v___x_2102_);
lean_ctor_set(v___x_2103_, 1, v___x_2101_);
lean_ctor_set(v___x_2103_, 2, v___x_2100_);
lean_ctor_set_uint8(v___x_2103_, sizeof(void*)*3, v___x_2099_);
return v___x_2103_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_2104_; lean_object* v___f_2105_; lean_object* v___f_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___f_2104_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___f_2105_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__26_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___f_2106_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2107_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2108_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2107_);
lean_ctor_set(v___x_2108_, 1, v___f_2106_);
lean_ctor_set(v___x_2108_, 2, v___f_2105_);
lean_ctor_set(v___x_2108_, 3, v___f_2104_);
return v___x_2108_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2110_; 
v___x_2110_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
return l_Lean_registerBuiltinAttribute(v___x_2110_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object* v_a_2113_){
_start:
{
lean_object* v_res_2114_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_();
v_res_2114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2114_, 0, _res.v0);
}
return v_res_2114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_2115_, lean_object* v_msg_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v_msg_2116_, v___y_2117_, v___y_2118_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_2122_, lean_object* v_msg_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_){
_start:
{
lean_object* v_res_2127_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0(v_00_u03b1_2122_, v_msg_2123_, v___y_2124_, v___y_2125_);
v_res_2127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2127_, 0, _res.v0);
}
lean_dec(v___y_2125_);
lean_dec_ref(v___y_2124_);
return v_res_2127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(lean_object* v___x_2128_, lean_object* v_decl_2129_, lean_object* v_stx_2130_, uint8_t v_x_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_){
_start:
{
lean_object* v___y_2135_; uint8_t v___y_2136_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_2130_, v___y_2132_, v___y_2133_);
v___y_2135_ = _res.v0;
v___y_2136_ = _res.v1;
}
if (v___y_2136_ == 0)
{
uint8_t v___x_2137_; 
lean_dec(v___y_2135_);
v___x_2137_ = 0;
return l_Lean_Parser_runParserAttributeHooks(v___x_2128_, v_decl_2129_, v___x_2137_, v___y_2132_, v___y_2133_);
}
else
{
lean_dec(v_decl_2129_);
lean_dec(v___x_2128_);
struct lean_results_1 _res = {v___y_2135_, v___y_2136_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed(lean_object* v___x_2140_, lean_object* v_decl_2141_, lean_object* v_stx_2142_, lean_object* v_x_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_){
_start:
{
uint8_t v_x_207__boxed_2147_; lean_object* v_res_2148_; 
v_x_207__boxed_2147_ = lean_unbox(v_x_2143_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(v___x_2140_, v_decl_2141_, v_stx_2142_, v_x_207__boxed_2147_, v___y_2144_, v___y_2145_);
v_res_2148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2148_, 0, _res.v0);
}
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
return v_res_2148_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2151_ = lean_unsigned_to_nat(3789407938u);
v___x_2152_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2153_ = l_Lean_Name_num___override(v___x_2152_, v___x_2151_);
return v___x_2153_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2154_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2155_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2156_ = l_Lean_Name_str___override(v___x_2155_, v___x_2154_);
return v___x_2156_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; 
v___x_2157_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2158_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2159_ = l_Lean_Name_str___override(v___x_2158_, v___x_2157_);
return v___x_2159_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2160_ = lean_unsigned_to_nat(2u);
v___x_2161_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2162_ = l_Lean_Name_num___override(v___x_2161_, v___x_2160_);
return v___x_2162_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2169_ = 0;
v___x_2170_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_));
v___x_2171_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_));
v___x_2172_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2173_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2173_, 0, v___x_2172_);
lean_ctor_set(v___x_2173_, 1, v___x_2171_);
lean_ctor_set(v___x_2173_, 2, v___x_2170_);
lean_ctor_set_uint8(v___x_2173_, sizeof(void*)*3, v___x_2169_);
return v___x_2173_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_2174_; lean_object* v___f_2175_; lean_object* v___f_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___f_2174_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___f_2175_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_));
v___f_2176_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_));
v___x_2177_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2178_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2177_);
lean_ctor_set(v___x_2178_, 1, v___f_2176_);
lean_ctor_set(v___x_2178_, 2, v___f_2175_);
lean_ctor_set(v___x_2178_, 3, v___f_2174_);
return v___x_2178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2180_; 
v___x_2180_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
return l_Lean_registerBuiltinAttribute(v___x_2180_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed(lean_object* v_a_2183_){
_start:
{
lean_object* v_res_2184_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_();
v_res_2184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2184_, 0, _res.v0);
}
return v_res_2184_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0(lean_object* v_env_2187_, lean_object* v_opts_2188_, lean_object* v_aliases_2189_, lean_object* v_categories_2190_, lean_object* v_declName_2191_, lean_object* v_x_2192_){
_start:
{
lean_object* v___y_2193_; uint8_t v___y_2194_; 
lean_inc(v_declName_2191_);
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstantCore(v_env_2187_, v_opts_2188_, v_aliases_2189_, v_categories_2190_, v_declName_2191_);
v___y_2193_ = _res.v0;
v___y_2194_ = _res.v1;
}
if (v___y_2194_ == 0)
{
lean_object* v___x_2195_; uint8_t v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; uint8_t v_tag_2202_; 
v___x_2195_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__0));
v___x_2196_ = 1;
v___x_2197_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_2191_, v___x_2196_);
v___x_2198_ = lean_string_append(v___x_2195_, v___x_2197_);
lean_dec_ref(v___x_2197_);
v___x_2199_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__1));
v___x_2200_ = lean_string_append(v___x_2198_, v___x_2199_);
v___x_2201_ = lean_string_append(v___x_2200_, v___y_2193_);
lean_dec(v___y_2193_);
v_tag_2202_ = 0;
struct lean_results_1 _res = {v___x_2201_, v_tag_2202_};
return _res;
}
else
{
lean_object* v_snd_2203_; uint8_t v_tag_2204_; 
lean_dec(v_declName_2191_);
v_snd_2203_ = lean_ctor_get(v___y_2193_, 1);
lean_inc(v_snd_2203_);
lean_dec(v___y_2193_);
v_tag_2204_ = 1;
struct lean_results_1 _res = {v_snd_2203_, v_tag_2204_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___boxed(lean_object* v_env_2205_, lean_object* v_opts_2206_, lean_object* v_aliases_2207_, lean_object* v_categories_2208_, lean_object* v_declName_2209_, lean_object* v_x_2210_){
_start:
{
lean_object* v_res_2211_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0(v_env_2205_, v_opts_2206_, v_aliases_2207_, v_categories_2208_, v_declName_2209_, v_x_2210_);
v_res_2211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2211_, 0, _res.v0);
}
return v_res_2211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1(lean_object* v_p_2212_, lean_object* v_tks_2213_){
_start:
{
lean_object* v___x_2214_; 
v___x_2214_ = lean_thunk_get_own(v_p_2212_);
if (lean_obj_tag(v___x_2214_) == 0)
{
lean_dec_ref_known(v___x_2214_, 1);
return v_tks_2213_;
}
else
{
lean_object* v_a_2215_; lean_object* v_info_2216_; lean_object* v_collectTokens_2217_; lean_object* v___x_2218_; 
v_a_2215_ = lean_ctor_get(v___x_2214_, 0);
lean_inc(v_a_2215_);
lean_dec_ref_known(v___x_2214_, 1);
v_info_2216_ = lean_ctor_get(v_a_2215_, 0);
lean_inc_ref(v_info_2216_);
lean_dec(v_a_2215_);
v_collectTokens_2217_ = lean_ctor_get(v_info_2216_, 0);
lean_inc_ref(v_collectTokens_2217_);
lean_dec_ref(v_info_2216_);
v___x_2218_ = lean_apply_1(v_collectTokens_2217_, v_tks_2213_);
return v___x_2218_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1___boxed(lean_object* v_p_2219_, lean_object* v_tks_2220_){
_start:
{
lean_object* v_res_2221_; 
v_res_2221_ = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1(v_p_2219_, v_tks_2220_);
lean_dec_ref(v_p_2219_);
return v_res_2221_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2(lean_object* v_p_2222_, lean_object* v_ks_2223_){
_start:
{
lean_object* v___x_2224_; 
v___x_2224_ = lean_thunk_get_own(v_p_2222_);
if (lean_obj_tag(v___x_2224_) == 0)
{
lean_dec_ref_known(v___x_2224_, 1);
return v_ks_2223_;
}
else
{
lean_object* v_a_2225_; lean_object* v_info_2226_; lean_object* v_collectKinds_2227_; lean_object* v___x_2228_; 
v_a_2225_ = lean_ctor_get(v___x_2224_, 0);
lean_inc(v_a_2225_);
lean_dec_ref_known(v___x_2224_, 1);
v_info_2226_ = lean_ctor_get(v_a_2225_, 0);
lean_inc_ref(v_info_2226_);
lean_dec(v_a_2225_);
v_collectKinds_2227_ = lean_ctor_get(v_info_2226_, 1);
lean_inc_ref(v_collectKinds_2227_);
lean_dec_ref(v_info_2226_);
v___x_2228_ = lean_apply_1(v_collectKinds_2227_, v_ks_2223_);
return v___x_2228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2___boxed(lean_object* v_p_2229_, lean_object* v_ks_2230_){
_start:
{
lean_object* v_res_2231_; 
v_res_2231_ = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2(v_p_2229_, v_ks_2230_);
lean_dec_ref(v_p_2229_);
return v_res_2231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3(lean_object* v_p_2232_, lean_object* v_c_2233_, lean_object* v_s_2234_){
_start:
{
lean_object* v___x_2235_; 
v___x_2235_ = lean_thunk_get_own(v_p_2232_);
if (lean_obj_tag(v___x_2235_) == 0)
{
lean_object* v_a_2236_; lean_object* v___x_2237_; uint8_t v___x_2238_; lean_object* v___x_2239_; 
lean_dec_ref(v_c_2233_);
v_a_2236_ = lean_ctor_get(v___x_2235_, 0);
lean_inc(v_a_2236_);
lean_dec_ref_known(v___x_2235_, 1);
v___x_2237_ = lean_box(0);
v___x_2238_ = 1;
v___x_2239_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2234_, v_a_2236_, v___x_2237_, v___x_2238_);
return v___x_2239_;
}
else
{
lean_object* v_a_2240_; lean_object* v_fn_2241_; lean_object* v___x_2242_; 
v_a_2240_ = lean_ctor_get(v___x_2235_, 0);
lean_inc(v_a_2240_);
lean_dec_ref_known(v___x_2235_, 1);
v_fn_2241_ = lean_ctor_get(v_a_2240_, 1);
lean_inc_ref(v_fn_2241_);
lean_dec(v_a_2240_);
v___x_2242_ = lean_apply_2(v_fn_2241_, v_c_2233_, v_s_2234_);
return v___x_2242_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3___boxed(lean_object* v_p_2243_, lean_object* v_c_2244_, lean_object* v_s_2245_){
_start:
{
lean_object* v_res_2246_; 
v_res_2246_ = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3(v_p_2243_, v_c_2244_, v_s_2245_);
lean_dec_ref(v_p_2243_);
return v_res_2246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser(lean_object* v_env_2247_, lean_object* v_opts_2248_, lean_object* v_aliases_2249_, lean_object* v_categories_2250_, lean_object* v_declName_2251_, lean_object* v_firstTokens_2252_){
_start:
{
lean_object* v___f_2253_; lean_object* v_p_2254_; lean_object* v___f_2255_; lean_object* v___f_2256_; lean_object* v___f_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v___f_2253_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2253_, 0, v_env_2247_);
lean_closure_set(v___f_2253_, 1, v_opts_2248_);
lean_closure_set(v___f_2253_, 2, v_aliases_2249_);
lean_closure_set(v___f_2253_, 3, v_categories_2250_);
lean_closure_set(v___f_2253_, 4, v_declName_2251_);
v_p_2254_ = lean_mk_thunk(v___f_2253_);
lean_inc_ref_n(v_p_2254_, 2);
v___f_2255_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2255_, 0, v_p_2254_);
v___f_2256_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2___boxed), 2, 1);
lean_closure_set(v___f_2256_, 0, v_p_2254_);
v___f_2257_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2257_, 0, v_p_2254_);
v___x_2258_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2258_, 0, v___f_2255_);
lean_ctor_set(v___x_2258_, 1, v___f_2256_);
lean_ctor_set(v___x_2258_, 2, v_firstTokens_2252_);
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2258_);
lean_ctor_set(v___x_2259_, 1, v___f_2257_);
return v___x_2259_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry(lean_object* v_s_2260_, lean_object* v_x_2261_, lean_object* v_a_2262_){
_start:
{
switch(lean_ptr_tag(v_x_2261_))
{
case 0:
{
lean_object* v_val_2264_; lean_object* v___x_2266_; uint8_t v_isShared_2267_; uint8_t v_isSharedCheck_2272_; 
lean_dec_ref(v_s_2260_);
v_val_2264_ = lean_ctor_get(v_x_2261_, 0);
v_isSharedCheck_2272_ = !lean_is_exclusive(v_x_2261_);
if (v_isSharedCheck_2272_ == 0)
{
v___x_2266_ = v_x_2261_;
v_isShared_2267_ = v_isSharedCheck_2272_;
goto v_resetjp_2265_;
}
else
{
lean_inc(v_val_2264_);
lean_dec(v_x_2261_);
v___x_2266_ = lean_box(0);
v_isShared_2267_ = v_isSharedCheck_2272_;
goto v_resetjp_2265_;
}
v_resetjp_2265_:
{
lean_object* v___x_2269_; 
if (v_isShared_2267_ == 0)
{
v___x_2269_ = v___x_2266_;
goto v_reusejp_2268_;
}
else
{
lean_object* v_reuseFailAlloc_2271_; 
v_reuseFailAlloc_2271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2271_, 0, v_val_2264_);
v___x_2269_ = v_reuseFailAlloc_2271_;
goto v_reusejp_2268_;
}
v_reusejp_2268_:
{
uint8_t v_tag_2270_; 
v_tag_2270_ = 0;
struct lean_results_1 _res = {v___x_2269_, v_tag_2270_};
return _res;
}
}
}
case 1:
{
lean_object* v_val_2273_; lean_object* v___x_2275_; uint8_t v_isShared_2276_; uint8_t v_isSharedCheck_2281_; 
lean_dec_ref(v_s_2260_);
v_val_2273_ = lean_ctor_get(v_x_2261_, 0);
v_isSharedCheck_2281_ = !lean_is_exclusive(v_x_2261_);
if (v_isSharedCheck_2281_ == 0)
{
v___x_2275_ = v_x_2261_;
v_isShared_2276_ = v_isSharedCheck_2281_;
goto v_resetjp_2274_;
}
else
{
lean_inc(v_val_2273_);
lean_dec(v_x_2261_);
v___x_2275_ = lean_box(0);
v_isShared_2276_ = v_isSharedCheck_2281_;
goto v_resetjp_2274_;
}
v_resetjp_2274_:
{
lean_object* v___x_2278_; 
if (v_isShared_2276_ == 0)
{
v___x_2278_ = v___x_2275_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2280_; 
v_reuseFailAlloc_2280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2280_, 0, v_val_2273_);
v___x_2278_ = v_reuseFailAlloc_2280_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
uint8_t v_tag_2279_; 
v_tag_2279_ = 0;
struct lean_results_1 _res = {v___x_2278_, v_tag_2279_};
return _res;
}
}
}
case 2:
{
lean_object* v_catName_2282_; lean_object* v_declName_2283_; uint8_t v_behavior_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2292_; 
lean_dec_ref(v_s_2260_);
v_catName_2282_ = lean_ctor_get(v_x_2261_, 0);
v_declName_2283_ = lean_ctor_get(v_x_2261_, 1);
v_behavior_2284_ = lean_ctor_get_uint8(v_x_2261_, sizeof(void*)*2);
v_isSharedCheck_2292_ = !lean_is_exclusive(v_x_2261_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2286_ = v_x_2261_;
v_isShared_2287_ = v_isSharedCheck_2292_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_declName_2283_);
lean_inc(v_catName_2282_);
lean_dec(v_x_2261_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2292_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2289_; 
if (v_isShared_2287_ == 0)
{
v___x_2289_ = v___x_2286_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(2, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_catName_2282_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v_declName_2283_);
lean_ctor_set_uint8(v_reuseFailAlloc_2291_, sizeof(void*)*2, v_behavior_2284_);
v___x_2289_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
uint8_t v_tag_2290_; 
v_tag_2290_ = 0;
struct lean_results_1 _res = {v___x_2289_, v_tag_2290_};
return _res;
}
}
}
case 3:
{
lean_object* v_catName_2293_; lean_object* v_declName_2294_; uint8_t v_leading_2295_; lean_object* v_firstTokens_2296_; lean_object* v_prio_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2310_; 
v_catName_2293_ = lean_ctor_get(v_x_2261_, 0);
v_declName_2294_ = lean_ctor_get(v_x_2261_, 1);
v_leading_2295_ = lean_ctor_get_uint8(v_x_2261_, sizeof(void*)*4);
v_firstTokens_2296_ = lean_ctor_get(v_x_2261_, 2);
v_prio_2297_ = lean_ctor_get(v_x_2261_, 3);
v_isSharedCheck_2310_ = !lean_is_exclusive(v_x_2261_);
if (v_isSharedCheck_2310_ == 0)
{
v___x_2299_ = v_x_2261_;
v_isShared_2300_ = v_isSharedCheck_2310_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_prio_2297_);
lean_inc(v_firstTokens_2296_);
lean_inc(v_declName_2294_);
lean_inc(v_catName_2293_);
lean_dec(v_x_2261_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2310_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
lean_object* v_env_2301_; lean_object* v_opts_2302_; lean_object* v_categories_2303_; lean_object* v_aliases_2304_; lean_object* v___x_2305_; lean_object* v___x_2307_; 
v_env_2301_ = lean_ctor_get(v_a_2262_, 0);
v_opts_2302_ = lean_ctor_get(v_a_2262_, 1);
v_categories_2303_ = lean_ctor_get(v_s_2260_, 2);
lean_inc_ref(v_categories_2303_);
v_aliases_2304_ = lean_ctor_get(v_s_2260_, 3);
lean_inc(v_aliases_2304_);
lean_dec_ref(v_s_2260_);
lean_inc(v_declName_2294_);
lean_inc_ref(v_opts_2302_);
lean_inc_ref(v_env_2301_);
v___x_2305_ = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser(v_env_2301_, v_opts_2302_, v_aliases_2304_, v_categories_2303_, v_declName_2294_, v_firstTokens_2296_);
if (v_isShared_2300_ == 0)
{
lean_ctor_set(v___x_2299_, 2, v___x_2305_);
v___x_2307_ = v___x_2299_;
goto v_reusejp_2306_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(3, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_catName_2293_);
lean_ctor_set(v_reuseFailAlloc_2309_, 1, v_declName_2294_);
lean_ctor_set(v_reuseFailAlloc_2309_, 2, v___x_2305_);
lean_ctor_set(v_reuseFailAlloc_2309_, 3, v_prio_2297_);
lean_ctor_set_uint8(v_reuseFailAlloc_2309_, sizeof(void*)*4, v_leading_2295_);
v___x_2307_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2306_;
}
v_reusejp_2306_:
{
uint8_t v_tag_2308_; 
v_tag_2308_ = 0;
struct lean_results_1 _res = {v___x_2307_, v_tag_2308_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry___boxed(lean_object* v_s_2311_, lean_object* v_x_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_){
_start:
{
lean_object* v_res_2315_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry(v_s_2311_, v_x_2312_, v_a_2313_);
v_res_2315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2315_, 0, _res.v0);
}
lean_dec_ref(v_a_2313_);
return v_res_2315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial(){
_start:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; uint8_t v_tag_2326_; 
v___x_2317_ = l_Lean_Parser_builtinTokenTable;
v___x_2318_ = lean_st_ref_get(v___x_2317_);
v___x_2319_ = l_Lean_Parser_builtinSyntaxNodeKindSetRef;
v___x_2320_ = lean_st_ref_get(v___x_2319_);
v___x_2321_ = l_Lean_Parser_builtinParserCategoriesRef;
v___x_2322_ = lean_st_ref_get(v___x_2321_);
v___x_2323_ = l_Lean_Parser_parserAliasesRef;
v___x_2324_ = lean_st_ref_get(v___x_2323_);
v___x_2325_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2325_, 0, v___x_2318_);
lean_ctor_set(v___x_2325_, 1, v___x_2320_);
lean_ctor_set(v___x_2325_, 2, v___x_2322_);
lean_ctor_set(v___x_2325_, 3, v___x_2324_);
v_tag_2326_ = 0;
struct lean_results_1 _res = {v___x_2325_, v_tag_2326_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial___boxed(lean_object* v_a_2327_){
_start:
{
lean_object* v_res_2328_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial();
v_res_2328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2328_, 0, _res.v0);
}
return v_res_2328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(lean_object* v_x_2329_, lean_object* v_a_2330_){
_start:
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2331_, 0, v_a_2330_);
lean_inc_ref_n(v___x_2331_, 2);
v___x_2332_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2331_);
lean_ctor_set(v___x_2332_, 1, v___x_2331_);
lean_ctor_set(v___x_2332_, 2, v___x_2331_);
return v___x_2332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object* v_x_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(v_x_2333_, v_a_2334_);
lean_dec_ref(v_x_2333_);
return v_res_2335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(lean_object* v___y_2336_){
_start:
{
lean_inc_ref(v___y_2336_);
return v___y_2336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object* v___y_2337_){
_start:
{
lean_object* v_res_2338_; 
v_res_2338_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(v___y_2337_);
lean_dec_ref(v___y_2337_);
return v_res_2338_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2349_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2350_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2351_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial___boxed), 1, 0);
v___x_2352_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedGlobals___boxed), 9, 6);
lean_closure_set(v___x_2352_, 0, lean_box(0));
lean_closure_set(v___x_2352_, 1, lean_box(0));
lean_closure_set(v___x_2352_, 2, lean_box(0));
lean_closure_set(v___x_2352_, 3, v___x_2351_);
lean_closure_set(v___x_2352_, 4, v___x_2350_);
lean_closure_set(v___x_2352_, 5, v___x_2349_);
return v___x_2352_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2353_; lean_object* v___x_2354_; uint8_t v___x_2355_; lean_object* v___f_2356_; lean_object* v___f_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; 
v___x_2353_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_);
v___x_2354_ = lean_box(0);
v___x_2355_ = 0;
v___f_2356_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___f_2357_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2358_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2359_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2360_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2361_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial___boxed), 1, 0);
v___x_2362_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2363_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_2363_, 0, v___x_2362_);
lean_ctor_set(v___x_2363_, 1, v___x_2361_);
lean_ctor_set(v___x_2363_, 2, v___x_2360_);
lean_ctor_set(v___x_2363_, 3, v___x_2359_);
lean_ctor_set(v___x_2363_, 4, v___x_2358_);
lean_ctor_set(v___x_2363_, 5, v___x_2358_);
lean_ctor_set(v___x_2363_, 6, v___f_2357_);
lean_ctor_set(v___x_2363_, 7, v___f_2356_);
lean_ctor_set(v___x_2363_, 8, v___x_2354_);
lean_ctor_set(v___x_2363_, 9, v___x_2353_);
lean_ctor_set_uint8(v___x_2363_, sizeof(void*)*10, v___x_2355_);
lean_ctor_set_uint8(v___x_2363_, sizeof(void*)*10 + 1, v___x_2355_);
return v___x_2363_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2365_; 
v___x_2365_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_);
return l_Lean_registerScopedEnvExtension___redArg(v___x_2365_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object* v_a_2368_){
_start:
{
lean_object* v_res_2369_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_();
v_res_2369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2369_, 0, _res.v0);
}
return v_res_2369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserCategory_x3f(lean_object* v_env_2370_, lean_object* v_catName_2371_){
_start:
{
lean_object* v___x_2372_; lean_object* v_ext_2373_; lean_object* v_toEnvExtension_2374_; lean_object* v_asyncMode_2375_; lean_object* v___x_2376_; uint8_t v___x_2377_; lean_object* v___x_2378_; lean_object* v_categories_2379_; lean_object* v___x_2380_; 
v___x_2372_ = l_Lean_Parser_parserExtension;
v_ext_2373_ = lean_ctor_get(v___x_2372_, 1);
v_toEnvExtension_2374_ = lean_ctor_get(v_ext_2373_, 0);
v_asyncMode_2375_ = lean_ctor_get(v_toEnvExtension_2374_, 2);
v___x_2376_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2377_ = 0;
v___x_2378_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2376_, v___x_2372_, v_env_2370_, v_asyncMode_2375_, v___x_2377_);
v_categories_2379_ = lean_ctor_get(v___x_2378_, 2);
lean_inc_ref(v_categories_2379_);
lean_dec(v___x_2378_);
v___x_2380_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_2379_, v_catName_2371_);
lean_dec_ref(v_categories_2379_);
return v___x_2380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserCategory_x3f___boxed(lean_object* v_env_2381_, lean_object* v_catName_2382_){
_start:
{
lean_object* v_res_2383_; 
v_res_2383_ = l_Lean_Parser_getParserCategory_x3f(v_env_2381_, v_catName_2382_);
lean_dec(v_catName_2382_);
lean_dec_ref(v_env_2381_);
return v_res_2383_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isParserCategory(lean_object* v_env_2384_, lean_object* v_catName_2385_){
_start:
{
lean_object* v___x_2386_; 
v___x_2386_ = l_Lean_Parser_getParserCategory_x3f(v_env_2384_, v_catName_2385_);
if (!lean_is_scalar(v___x_2386_))
{
uint8_t v___x_2388_; 
lean_dec_ref_known(v___x_2386_, 1);
v___x_2388_ = 1;
return v___x_2388_;
}
else
{
uint8_t v___x_2387_; 
v___x_2387_ = 0;
return v___x_2387_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isParserCategory___boxed(lean_object* v_env_2389_, lean_object* v_catName_2390_){
_start:
{
uint8_t v_res_2391_; lean_object* v_r_2392_; 
v_res_2391_ = l_Lean_Parser_isParserCategory(v_env_2389_, v_catName_2390_);
lean_dec(v_catName_2390_);
lean_dec_ref(v_env_2389_);
v_r_2392_ = lean_box(v_res_2391_);
return v_r_2392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___lam__0(lean_object* v_kind_2393_, lean_object* v_x_2394_, lean_object* v_____s_2395_){
_start:
{
lean_object* v_snd_2396_; lean_object* v_fst_2397_; lean_object* v_kinds_2398_; uint8_t v___x_2399_; 
v_snd_2396_ = lean_ctor_get(v_x_2394_, 1);
lean_inc(v_snd_2396_);
v_fst_2397_ = lean_ctor_get(v_x_2394_, 0);
lean_inc(v_fst_2397_);
lean_dec_ref(v_x_2394_);
v_kinds_2398_ = lean_ctor_get(v_snd_2396_, 1);
lean_inc_ref(v_kinds_2398_);
lean_dec(v_snd_2396_);
v___x_2399_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_kinds_2398_, v_kind_2393_);
lean_dec_ref(v_kinds_2398_);
if (v___x_2399_ == 0)
{
lean_object* v___x_2400_; 
lean_dec(v_fst_2397_);
v___x_2400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2400_, 0, v_____s_2395_);
return v___x_2400_;
}
else
{
lean_object* v_cats_2401_; lean_object* v___x_2402_; 
v_cats_2401_ = lean_array_push(v_____s_2395_, v_fst_2397_);
v___x_2402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2402_, 0, v_cats_2401_);
return v___x_2402_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___lam__0___boxed(lean_object* v_kind_2403_, lean_object* v_x_2404_, lean_object* v_____s_2405_){
_start:
{
lean_object* v_res_2406_; 
v_res_2406_ = l_Lean_Parser_getSyntaxNodeKindCategories___lam__0(v_kind_2403_, v_x_2404_, v_____s_2405_);
lean_dec(v_kind_2403_);
return v_res_2406_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_2407_, lean_object* v_keys_2408_, lean_object* v_vals_2409_, lean_object* v_i_2410_, lean_object* v_acc_2411_){
_start:
{
lean_object* v___x_2412_; uint8_t v___x_2413_; 
v___x_2412_ = lean_array_get_size(v_keys_2408_);
v___x_2413_ = lean_nat_dec_lt(v_i_2410_, v___x_2412_);
if (v___x_2413_ == 0)
{
uint8_t v_tag_2414_; 
lean_dec(v_i_2410_);
lean_dec_ref(v_f_2407_);
v_tag_2414_ = 1;
struct lean_results_1 _res = {v_acc_2411_, v_tag_2414_};
return _res;
}
else
{
lean_object* v_k_2415_; lean_object* v_v_2416_; lean_object* v___x_2417_; 
v_k_2415_ = lean_array_fget_borrowed(v_keys_2408_, v_i_2410_);
v_v_2416_ = lean_array_fget_borrowed(v_vals_2409_, v_i_2410_);
lean_inc_ref(v_f_2407_);
lean_inc(v_v_2416_);
lean_inc(v_k_2415_);
v___x_2417_ = lean_apply_3(v_f_2407_, v_acc_2411_, v_k_2415_, v_v_2416_);
if (lean_ptr_tag(v___x_2417_) == 0)
{
lean_dec(v_i_2410_);
lean_dec_ref(v_f_2407_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2417_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2417_);
lean_dec_ref(v___x_2417_);
return _res;
}
else
{
lean_object* v_a_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; 
v_a_2418_ = lean_ctor_get(v___x_2417_, 0);
lean_inc(v_a_2418_);
lean_dec_ref_known(v___x_2417_, 1);
v___x_2419_ = lean_unsigned_to_nat(1u);
v___x_2420_ = lean_nat_add(v_i_2410_, v___x_2419_);
lean_dec(v_i_2410_);
v_i_2410_ = v___x_2420_;
v_acc_2411_ = v_a_2418_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_2423_, lean_object* v_keys_2424_, lean_object* v_vals_2425_, lean_object* v_i_2426_, lean_object* v_acc_2427_){
_start:
{
lean_object* v_res_2428_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2423_, v_keys_2424_, v_vals_2425_, v_i_2426_, v_acc_2427_);
v_res_2428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2428_, 0, _res.v0);
}
lean_dec_ref(v_vals_2425_);
lean_dec_ref(v_keys_2424_);
return v_res_2428_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_2429_, lean_object* v_as_2430_, size_t v_i_2431_, size_t v_stop_2432_, lean_object* v_b_2433_){
_start:
{
lean_object* v_a_2435_; lean_object* v___y_2441_; uint8_t v___x_2443_; 
v___x_2443_ = lean_usize_dec_eq(v_i_2431_, v_stop_2432_);
if (v___x_2443_ == 0)
{
lean_object* v___x_2444_; 
v___x_2444_ = lean_array_uget_borrowed(v_as_2430_, v_i_2431_);
switch(lean_obj_tag(v___x_2444_))
{
case 0:
{
lean_object* v_key_2445_; lean_object* v_val_2446_; lean_object* v___x_2447_; 
v_key_2445_ = lean_ctor_get(v___x_2444_, 0);
v_val_2446_ = lean_ctor_get(v___x_2444_, 1);
lean_inc_ref(v_f_2429_);
lean_inc(v_val_2446_);
lean_inc(v_key_2445_);
v___x_2447_ = lean_apply_3(v_f_2429_, v_b_2433_, v_key_2445_, v_val_2446_);
v___y_2441_ = v___x_2447_;
goto v___jp_2440_;
}
case 1:
{
lean_object* v_node_2448_; lean_object* v___x_2449_; 
v_node_2448_ = lean_ctor_get(v___x_2444_, 0);
lean_inc_ref(v_f_2429_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2429_, v_node_2448_, v_b_2433_);
v___x_2449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2449_, 0, _res.v0);
}
v___y_2441_ = v___x_2449_;
goto v___jp_2440_;
}
case 2:
{
v_a_2435_ = v_b_2433_;
goto v___jp_2434_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2450_; 
lean_dec_ref(v_f_2429_);
v_tag_2450_ = 1;
struct lean_results_1 _res = {v_b_2433_, v_tag_2450_};
return _res;
}
v___jp_2434_:
{
size_t v___x_2436_; size_t v___x_2437_; 
v___x_2436_ = ((size_t)1ULL);
v___x_2437_ = lean_usize_add(v_i_2431_, v___x_2436_);
v_i_2431_ = v___x_2437_;
v_b_2433_ = v_a_2435_;
goto _start;
}
v___jp_2440_:
{
if (lean_ptr_tag(v___y_2441_) == 0)
{
lean_dec_ref(v_f_2429_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2441_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2441_);
lean_dec_ref(v___y_2441_);
return _res;
}
else
{
lean_object* v_a_2442_; 
v_a_2442_ = lean_ctor_get(v___y_2441_, 0);
lean_inc(v_a_2442_);
lean_dec_ref_known(v___y_2441_, 1);
v_a_2435_ = v_a_2442_;
goto v___jp_2434_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(lean_object* v_f_2451_, lean_object* v_x_2452_, lean_object* v_x_2453_){
_start:
{
if (lean_ptr_tag(v_x_2452_) == 0)
{
lean_object* v_es_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; uint8_t v___x_2457_; 
v_es_2454_ = lean_ctor_get(v_x_2452_, 0);
v___x_2455_ = lean_unsigned_to_nat(0u);
v___x_2456_ = lean_array_get_size(v_es_2454_);
v___x_2457_ = lean_nat_dec_lt(v___x_2455_, v___x_2456_);
if (v___x_2457_ == 0)
{
uint8_t v_tag_2458_; 
lean_dec_ref(v_f_2451_);
v_tag_2458_ = 1;
struct lean_results_1 _res = {v_x_2453_, v_tag_2458_};
return _res;
}
else
{
size_t v___x_2459_; size_t v___x_2460_; 
v___x_2459_ = ((size_t)0ULL);
v___x_2460_ = lean_usize_of_nat(v___x_2456_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2451_, v_es_2454_, v___x_2459_, v___x_2460_, v_x_2453_);
}
}
else
{
lean_object* v_ks_2463_; lean_object* v_vs_2464_; lean_object* v___x_2465_; 
v_ks_2463_ = lean_ctor_get(v_x_2452_, 0);
v_vs_2464_ = lean_ctor_get(v_x_2452_, 1);
v___x_2465_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2451_, v_ks_2463_, v_vs_2464_, v___x_2465_, v_x_2453_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_2468_, lean_object* v_x_2469_, lean_object* v_x_2470_){
_start:
{
lean_object* v_res_2471_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2468_, v_x_2469_, v_x_2470_);
v_res_2471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2471_, 0, _res.v0);
}
lean_dec_ref(v_x_2469_);
return v_res_2471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_2472_, lean_object* v_as_2473_, lean_object* v_i_2474_, lean_object* v_stop_2475_, lean_object* v_b_2476_){
_start:
{
size_t v_i_boxed_2477_; size_t v_stop_boxed_2478_; lean_object* v_res_2479_; 
v_i_boxed_2477_ = lean_unbox_usize(v_i_2474_);
lean_dec(v_i_2474_);
v_stop_boxed_2478_ = lean_unbox_usize(v_stop_2475_);
lean_dec(v_stop_2475_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2472_, v_as_2473_, v_i_boxed_2477_, v_stop_boxed_2478_, v_b_2476_);
v_res_2479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2479_, 0, _res.v0);
}
lean_dec_ref(v_as_2473_);
return v_res_2479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0(lean_object* v_f_2480_, lean_object* v_s_2481_, lean_object* v_a_2482_, lean_object* v_b_2483_){
_start:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
v___x_2484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2484_, 0, v_a_2482_);
lean_ctor_set(v___x_2484_, 1, v_b_2483_);
v___x_2485_ = lean_apply_2(v_f_2480_, v___x_2484_, v_s_2481_);
if (lean_ptr_tag(v___x_2485_) == 0)
{
lean_object* v_a_2486_; uint8_t v_tag_2487_; 
v_a_2486_ = lean_ctor_get(v___x_2485_, 0);
lean_inc(v_a_2486_);
lean_dec_ref_known(v___x_2485_, 1);
v_tag_2487_ = 0;
struct lean_results_1 _res = {v_a_2486_, v_tag_2487_};
return _res;
}
else
{
lean_object* v_a_2488_; uint8_t v_tag_2489_; 
v_a_2488_ = lean_ctor_get(v___x_2485_, 0);
lean_inc(v_a_2488_);
lean_dec_ref_known(v___x_2485_, 1);
v_tag_2489_ = 1;
struct lean_results_1 _res = {v_a_2488_, v_tag_2489_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0___boxed(lean_object* v_f_2490_, lean_object* v_s_2491_, lean_object* v_a_2492_, lean_object* v_b_2493_){
_start:
{
lean_object* v_res_2494_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0(v_f_2490_, v_s_2491_, v_a_2492_, v_b_2493_);
v_res_2494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2494_, 0, _res.v0);
}
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(lean_object* v_map_2495_, lean_object* v_init_2496_, lean_object* v_f_2497_){
_start:
{
lean_object* v___f_2498_; lean_object* v___y_2499_; uint8_t v___y_2500_; 
v___f_2498_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2498_, 0, v_f_2497_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v___f_2498_, v_map_2495_, v_init_2496_);
v___y_2499_ = _res.v0;
v___y_2500_ = _res.v1;
}
return v___y_2499_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___boxed(lean_object* v_map_2501_, lean_object* v_init_2502_, lean_object* v_f_2503_){
_start:
{
lean_object* v_res_2504_; 
v_res_2504_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(v_map_2501_, v_init_2502_, v_f_2503_);
lean_dec_ref(v_map_2501_);
return v_res_2504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories(lean_object* v_env_2507_, lean_object* v_kind_2508_){
_start:
{
lean_object* v___x_2509_; lean_object* v_ext_2510_; lean_object* v_toEnvExtension_2511_; lean_object* v_asyncMode_2512_; lean_object* v___x_2513_; uint8_t v___x_2514_; lean_object* v___x_2515_; lean_object* v_categories_2516_; lean_object* v___f_2517_; lean_object* v_cats_2518_; lean_object* v___x_2519_; 
v___x_2509_ = l_Lean_Parser_parserExtension;
v_ext_2510_ = lean_ctor_get(v___x_2509_, 1);
v_toEnvExtension_2511_ = lean_ctor_get(v_ext_2510_, 0);
v_asyncMode_2512_ = lean_ctor_get(v_toEnvExtension_2511_, 2);
v___x_2513_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2514_ = 0;
v___x_2515_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2513_, v___x_2509_, v_env_2507_, v_asyncMode_2512_, v___x_2514_);
v_categories_2516_ = lean_ctor_get(v___x_2515_, 2);
lean_inc_ref(v_categories_2516_);
lean_dec(v___x_2515_);
v___f_2517_ = lean_alloc_closure((void*)(l_Lean_Parser_getSyntaxNodeKindCategories___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2517_, 0, v_kind_2508_);
v_cats_2518_ = ((lean_object*)(l_Lean_Parser_getSyntaxNodeKindCategories___closed__0));
v___x_2519_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(v_categories_2516_, v_cats_2518_, v___f_2517_);
lean_dec_ref(v_categories_2516_);
return v___x_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___boxed(lean_object* v_env_2520_, lean_object* v_kind_2521_){
_start:
{
lean_object* v_res_2522_; 
v_res_2522_ = l_Lean_Parser_getSyntaxNodeKindCategories(v_env_2520_, v_kind_2521_);
lean_dec_ref(v_env_2520_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0(lean_object* v_00_u03c3_2523_, lean_object* v_00_u03b2_2524_, lean_object* v_map_2525_, lean_object* v_init_2526_, lean_object* v_f_2527_){
_start:
{
lean_object* v___x_2528_; 
v___x_2528_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(v_map_2525_, v_init_2526_, v_f_2527_);
return v___x_2528_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___boxed(lean_object* v_00_u03c3_2529_, lean_object* v_00_u03b2_2530_, lean_object* v_map_2531_, lean_object* v_init_2532_, lean_object* v_f_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0(v_00_u03c3_2529_, v_00_u03b2_2530_, v_map_2531_, v_init_2532_, v_f_2533_);
lean_dec_ref(v_map_2531_);
return v_res_2534_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___redArg(lean_object* v_map_2535_, lean_object* v_f_2536_, lean_object* v_init_2537_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2536_, v_map_2535_, v_init_2537_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___redArg___boxed(lean_object* v_map_2540_, lean_object* v_f_2541_, lean_object* v_init_2542_){
_start:
{
lean_object* v_res_2543_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___redArg(v_map_2540_, v_f_2541_, v_init_2542_);
v_res_2543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2543_, 0, _res.v0);
}
lean_dec_ref(v_map_2540_);
return v_res_2543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0(lean_object* v_00_u03c3_2544_, lean_object* v_00_u03c3_2545_, lean_object* v_00_u03b2_2546_, lean_object* v_map_2547_, lean_object* v_f_2548_, lean_object* v_init_2549_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2548_, v_map_2547_, v_init_2549_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___boxed(lean_object* v_00_u03c3_2552_, lean_object* v_00_u03c3_2553_, lean_object* v_00_u03b2_2554_, lean_object* v_map_2555_, lean_object* v_f_2556_, lean_object* v_init_2557_){
_start:
{
lean_object* v_res_2558_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0(v_00_u03c3_2552_, v_00_u03c3_2553_, v_00_u03b2_2554_, v_map_2555_, v_f_2556_, v_init_2557_);
v_res_2558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2558_, 0, _res.v0);
}
lean_dec_ref(v_map_2555_);
return v_res_2558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_2559_, lean_object* v_00_u03c3_2560_, lean_object* v_00_u03b1_2561_, lean_object* v_00_u03b2_2562_, lean_object* v_f_2563_, lean_object* v_x_2564_, lean_object* v_x_2565_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2563_, v_x_2564_, v_x_2565_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_2568_, lean_object* v_00_u03c3_2569_, lean_object* v_00_u03b1_2570_, lean_object* v_00_u03b2_2571_, lean_object* v_f_2572_, lean_object* v_x_2573_, lean_object* v_x_2574_){
_start:
{
lean_object* v_res_2575_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1(v_00_u03c3_2568_, v_00_u03c3_2569_, v_00_u03b1_2570_, v_00_u03b2_2571_, v_f_2572_, v_x_2573_, v_x_2574_);
v_res_2575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2575_, 0, _res.v0);
}
lean_dec_ref(v_x_2573_);
return v_res_2575_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_2576_, lean_object* v_00_u03b2_2577_, lean_object* v_00_u03c3_2578_, lean_object* v_00_u03c3_2579_, lean_object* v_f_2580_, lean_object* v_as_2581_, size_t v_i_2582_, size_t v_stop_2583_, lean_object* v_b_2584_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2580_, v_as_2581_, v_i_2582_, v_stop_2583_, v_b_2584_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2587_, lean_object* v_00_u03b2_2588_, lean_object* v_00_u03c3_2589_, lean_object* v_00_u03c3_2590_, lean_object* v_f_2591_, lean_object* v_as_2592_, lean_object* v_i_2593_, lean_object* v_stop_2594_, lean_object* v_b_2595_){
_start:
{
size_t v_i_boxed_2596_; size_t v_stop_boxed_2597_; lean_object* v_res_2598_; 
v_i_boxed_2596_ = lean_unbox_usize(v_i_2593_);
lean_dec(v_i_2593_);
v_stop_boxed_2597_ = lean_unbox_usize(v_stop_2594_);
lean_dec(v_stop_2594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_2587_, v_00_u03b2_2588_, v_00_u03c3_2589_, v_00_u03c3_2590_, v_f_2591_, v_as_2592_, v_i_boxed_2596_, v_stop_boxed_2597_, v_b_2595_);
v_res_2598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2598_, 0, _res.v0);
}
lean_dec_ref(v_as_2592_);
return v_res_2598_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_2599_, lean_object* v_00_u03c3_2600_, lean_object* v_00_u03b1_2601_, lean_object* v_00_u03b2_2602_, lean_object* v_f_2603_, lean_object* v_keys_2604_, lean_object* v_vals_2605_, lean_object* v_heq_2606_, lean_object* v_i_2607_, lean_object* v_acc_2608_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2603_, v_keys_2604_, v_vals_2605_, v_i_2607_, v_acc_2608_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03c3_2611_, lean_object* v_00_u03c3_2612_, lean_object* v_00_u03b1_2613_, lean_object* v_00_u03b2_2614_, lean_object* v_f_2615_, lean_object* v_keys_2616_, lean_object* v_vals_2617_, lean_object* v_heq_2618_, lean_object* v_i_2619_, lean_object* v_acc_2620_){
_start:
{
lean_object* v_res_2621_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_2611_, v_00_u03c3_2612_, v_00_u03b1_2613_, v_00_u03b2_2614_, v_f_2615_, v_keys_2616_, v_vals_2617_, v_heq_2618_, v_i_2619_, v_acc_2620_);
v_res_2621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2621_, 0, _res.v0);
}
lean_dec_ref(v_vals_2617_);
lean_dec_ref(v_keys_2616_);
return v_res_2621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addParserCategory(lean_object* v_env_2622_, lean_object* v_catName_2623_, lean_object* v_declName_2624_, uint8_t v_behavior_2625_){
_start:
{
uint8_t v___x_2626_; 
v___x_2626_ = l_Lean_Parser_isParserCategory(v_env_2622_, v_catName_2623_);
if (v___x_2626_ == 0)
{
lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; uint8_t v_tag_2630_; 
v___x_2627_ = l_Lean_Parser_parserExtension;
v___x_2628_ = lean_alloc_ctor(2, 2, 1);
lean_ctor_set(v___x_2628_, 0, v_catName_2623_);
lean_ctor_set(v___x_2628_, 1, v_declName_2624_);
lean_ctor_set_uint8(v___x_2628_, sizeof(void*)*2, v_behavior_2625_);
v___x_2629_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v___x_2627_, v_env_2622_, v___x_2628_);
v_tag_2630_ = 1;
struct lean_results_1 _res = {v___x_2629_, v_tag_2630_};
return _res;
}
else
{
lean_dec(v_declName_2624_);
lean_dec_ref(v_env_2622_);
return l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(v_catName_2623_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addParserCategory___boxed(lean_object* v_env_2633_, lean_object* v_catName_2634_, lean_object* v_declName_2635_, lean_object* v_behavior_2636_){
_start:
{
uint8_t v_behavior_boxed_2637_; lean_object* v_res_2638_; 
v_behavior_boxed_2637_ = lean_unbox(v_behavior_2636_);
{
struct lean_results_1 _res = l_Lean_Parser_addParserCategory(v_env_2633_, v_catName_2634_, v_declName_2635_, v_behavior_boxed_2637_);
v_res_2638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2638_, 0, _res.v0);
}
return v_res_2638_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_leadingIdentBehavior(lean_object* v_env_2639_, lean_object* v_catName_2640_){
_start:
{
lean_object* v___x_2641_; lean_object* v_ext_2642_; lean_object* v_toEnvExtension_2643_; lean_object* v_asyncMode_2644_; lean_object* v___x_2645_; uint8_t v___x_2646_; lean_object* v___x_2647_; lean_object* v_categories_2648_; lean_object* v___x_2649_; 
v___x_2641_ = l_Lean_Parser_parserExtension;
v_ext_2642_ = lean_ctor_get(v___x_2641_, 1);
v_toEnvExtension_2643_ = lean_ctor_get(v_ext_2642_, 0);
v_asyncMode_2644_ = lean_ctor_get(v_toEnvExtension_2643_, 2);
v___x_2645_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2646_ = 0;
v___x_2647_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2645_, v___x_2641_, v_env_2639_, v_asyncMode_2644_, v___x_2646_);
v_categories_2648_ = lean_ctor_get(v___x_2647_, 2);
lean_inc_ref(v_categories_2648_);
lean_dec(v___x_2647_);
v___x_2649_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_2648_, v_catName_2640_);
lean_dec_ref(v_categories_2648_);
if (!lean_is_scalar(v___x_2649_))
{
lean_object* v_val_2651_; uint8_t v_behavior_2652_; 
v_val_2651_ = lean_ctor_get(v___x_2649_, 0);
lean_inc(v_val_2651_);
lean_dec_ref_known(v___x_2649_, 1);
v_behavior_2652_ = lean_ctor_get_uint8(v_val_2651_, sizeof(void*)*3);
lean_dec(v_val_2651_);
return v_behavior_2652_;
}
else
{
uint8_t v___x_2650_; 
v___x_2650_ = 0;
return v___x_2650_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingIdentBehavior___boxed(lean_object* v_env_2653_, lean_object* v_catName_2654_){
_start:
{
uint8_t v_res_2655_; lean_object* v_r_2656_; 
v_res_2655_ = l_Lean_Parser_leadingIdentBehavior(v_env_2653_, v_catName_2654_);
lean_dec(v_catName_2654_);
lean_dec_ref(v_env_2653_);
v_r_2656_ = lean_box(v_res_2655_);
return v_r_2656_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Parser_evalParserConst_spec__0(lean_object* v_x_2657_, lean_object* v_x_2658_){
_start:
{
if (!lean_is_scalar(v_x_2658_))
{
lean_object* v_head_2659_; lean_object* v_tail_2660_; lean_object* v___x_2661_; 
v_head_2659_ = lean_ctor_get(v_x_2658_, 0);
lean_inc_n(v_head_2659_, 2);
v_tail_2660_ = lean_ctor_get(v_x_2658_, 1);
lean_inc(v_tail_2660_);
lean_dec_ref_known(v_x_2658_, 2);
v___x_2661_ = l_Lean_Data_Trie_insert___redArg(v_x_2657_, v_head_2659_, v_head_2659_);
lean_dec(v_head_2659_);
v_x_2657_ = v___x_2661_;
v_x_2658_ = v_tail_2660_;
goto _start;
}
else
{
return v_x_2657_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalParserConst___lam__0(lean_object* v_info_2663_, lean_object* v_ctx_2664_){
_start:
{
lean_object* v_toInputContext_2665_; lean_object* v_toParserModuleContext_2666_; lean_object* v_toCacheableParserContext_2667_; lean_object* v_tokens_2668_; lean_object* v___x_2670_; uint8_t v_isShared_2671_; uint8_t v_isSharedCheck_2679_; 
v_toInputContext_2665_ = lean_ctor_get(v_ctx_2664_, 0);
v_toParserModuleContext_2666_ = lean_ctor_get(v_ctx_2664_, 1);
v_toCacheableParserContext_2667_ = lean_ctor_get(v_ctx_2664_, 2);
v_tokens_2668_ = lean_ctor_get(v_ctx_2664_, 3);
v_isSharedCheck_2679_ = !lean_is_exclusive(v_ctx_2664_);
if (v_isSharedCheck_2679_ == 0)
{
v___x_2670_ = v_ctx_2664_;
v_isShared_2671_ = v_isSharedCheck_2679_;
goto v_resetjp_2669_;
}
else
{
lean_inc(v_tokens_2668_);
lean_inc(v_toCacheableParserContext_2667_);
lean_inc(v_toParserModuleContext_2666_);
lean_inc(v_toInputContext_2665_);
lean_dec(v_ctx_2664_);
v___x_2670_ = lean_box(0);
v_isShared_2671_ = v_isSharedCheck_2679_;
goto v_resetjp_2669_;
}
v_resetjp_2669_:
{
lean_object* v_collectTokens_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2677_; 
v_collectTokens_2672_ = lean_ctor_get(v_info_2663_, 0);
lean_inc_ref(v_collectTokens_2672_);
lean_dec_ref(v_info_2663_);
v___x_2673_ = lean_box(0);
v___x_2674_ = lean_apply_1(v_collectTokens_2672_, v___x_2673_);
v___x_2675_ = l_List_foldl___at___00Lean_Parser_evalParserConst_spec__0(v_tokens_2668_, v___x_2674_);
if (v_isShared_2671_ == 0)
{
lean_ctor_set(v___x_2670_, 3, v___x_2675_);
v___x_2677_ = v___x_2670_;
goto v_reusejp_2676_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v_toInputContext_2665_);
lean_ctor_set(v_reuseFailAlloc_2678_, 1, v_toParserModuleContext_2666_);
lean_ctor_set(v_reuseFailAlloc_2678_, 2, v_toCacheableParserContext_2667_);
lean_ctor_set(v_reuseFailAlloc_2678_, 3, v___x_2675_);
v___x_2677_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2676_;
}
v_reusejp_2676_:
{
return v___x_2677_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalParserConst(lean_object* v_declName_2680_, lean_object* v_evalFallback_x3f_2681_, lean_object* v_ctx_2682_, lean_object* v_s_2683_){
_start:
{
lean_object* v_toParserModuleContext_2684_; lean_object* v_env_2685_; lean_object* v_options_2686_; lean_object* v___x_2687_; lean_object* v_ext_2688_; lean_object* v_toEnvExtension_2689_; lean_object* v_asyncMode_2690_; lean_object* v___x_2691_; uint8_t v___x_2692_; lean_object* v___x_2693_; lean_object* v_categories_2694_; lean_object* v_aliases_2695_; lean_object* v___y_2696_; uint8_t v___y_2697_; 
v_toParserModuleContext_2684_ = lean_ctor_get(v_ctx_2682_, 1);
v_env_2685_ = lean_ctor_get(v_toParserModuleContext_2684_, 0);
v_options_2686_ = lean_ctor_get(v_toParserModuleContext_2684_, 1);
v___x_2687_ = l_Lean_Parser_parserExtension;
v_ext_2688_ = lean_ctor_get(v___x_2687_, 1);
v_toEnvExtension_2689_ = lean_ctor_get(v_ext_2688_, 0);
v_asyncMode_2690_ = lean_ctor_get(v_toEnvExtension_2689_, 2);
v___x_2691_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2692_ = 0;
v___x_2693_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2691_, v___x_2687_, v_env_2685_, v_asyncMode_2690_, v___x_2692_);
v_categories_2694_ = lean_ctor_get(v___x_2693_, 2);
lean_inc_ref(v_categories_2694_);
v_aliases_2695_ = lean_ctor_get(v___x_2693_, 3);
lean_inc(v_aliases_2695_);
lean_dec(v___x_2693_);
lean_inc_ref(v_options_2686_);
lean_inc_ref(v_env_2685_);
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstantCore(v_env_2685_, v_options_2686_, v_aliases_2695_, v_categories_2694_, v_declName_2680_);
v___y_2696_ = _res.v0;
v___y_2697_ = _res.v1;
}
if (v___y_2697_ == 0)
{
if (lean_obj_tag(v_evalFallback_x3f_2681_) == 1)
{
lean_object* v_val_2698_; lean_object* v___x_2699_; 
lean_dec(v___y_2696_);
v_val_2698_ = lean_ctor_get(v_evalFallback_x3f_2681_, 0);
lean_inc(v_val_2698_);
lean_dec_ref_known(v_evalFallback_x3f_2681_, 1);
v___x_2699_ = lean_apply_2(v_val_2698_, v_ctx_2682_, v_s_2683_);
return v___x_2699_;
}
else
{
lean_object* v___x_2700_; uint8_t v___x_2701_; lean_object* v___x_2702_; 
lean_dec_ref(v_ctx_2682_);
lean_dec(v_evalFallback_x3f_2681_);
v___x_2700_ = lean_box(0);
v___x_2701_ = 1;
v___x_2702_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2683_, v___y_2696_, v___x_2700_, v___x_2701_);
return v___x_2702_;
}
}
else
{
lean_object* v_snd_2703_; lean_object* v_info_2704_; lean_object* v_fn_2705_; lean_object* v___f_2706_; lean_object* v___x_2707_; 
lean_dec(v_evalFallback_x3f_2681_);
v_snd_2703_ = lean_ctor_get(v___y_2696_, 1);
lean_inc(v_snd_2703_);
lean_dec(v___y_2696_);
v_info_2704_ = lean_ctor_get(v_snd_2703_, 0);
lean_inc_ref(v_info_2704_);
v_fn_2705_ = lean_ctor_get(v_snd_2703_, 1);
lean_inc_ref(v_fn_2705_);
lean_dec(v_snd_2703_);
v___f_2706_ = lean_alloc_closure((void*)(l_Lean_Parser_evalParserConst___lam__0), 2, 1);
lean_closure_set(v___f_2706_, 0, v_info_2704_);
v___x_2707_ = l_Lean_Parser_adaptUncacheableContextFn(v___f_2706_, v_fn_2705_, v_ctx_2682_, v_s_2683_);
return v___x_2707_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0(lean_object* v_name_2708_, lean_object* v_decl_2709_, lean_object* v_ref_2710_){
_start:
{
lean_object* v_defValue_2712_; lean_object* v_descr_2713_; lean_object* v_deprecation_x3f_2714_; lean_object* v___x_2715_; uint8_t v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; 
v_defValue_2712_ = lean_ctor_get(v_decl_2709_, 0);
v_descr_2713_ = lean_ctor_get(v_decl_2709_, 1);
v_deprecation_x3f_2714_ = lean_ctor_get(v_decl_2709_, 2);
v___x_2715_ = lean_alloc_ctor(1, 0, 1);
v___x_2716_ = lean_unbox(v_defValue_2712_);
lean_ctor_set_uint8(v___x_2715_, 0, v___x_2716_);
lean_inc(v_deprecation_x3f_2714_);
lean_inc_ref(v_descr_2713_);
lean_inc_n(v_name_2708_, 2);
v___x_2717_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2717_, 0, v_name_2708_);
lean_ctor_set(v___x_2717_, 1, v_ref_2710_);
lean_ctor_set(v___x_2717_, 2, v___x_2715_);
lean_ctor_set(v___x_2717_, 3, v_descr_2713_);
lean_ctor_set(v___x_2717_, 4, v_deprecation_x3f_2714_);
v___x_2718_ = lean_register_option(v_name_2708_, v___x_2717_);
if (lean_ptr_tag(v___x_2718_) == 0)
{
lean_object* v___x_2719_; uint8_t v_tag_2720_; 
lean_dec_ref_known(v___x_2718_, 1);
lean_inc(v_defValue_2712_);
v___x_2719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2719_, 0, v_name_2708_);
lean_ctor_set(v___x_2719_, 1, v_defValue_2712_);
v_tag_2720_ = 0;
struct lean_results_1 _res = {v___x_2719_, v_tag_2720_};
return _res;
}
else
{
lean_object* v_a_2721_; uint8_t v_tag_2722_; 
lean_dec(v_name_2708_);
v_a_2721_ = lean_ctor_get(v___x_2718_, 0);
lean_inc(v_a_2721_);
lean_dec_ref_known(v___x_2718_, 1);
v_tag_2722_ = 1;
struct lean_results_1 _res = {v_a_2721_, v_tag_2722_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_2723_, lean_object* v_decl_2724_, lean_object* v_ref_2725_, lean_object* v_a_2726_){
_start:
{
lean_object* v_res_2727_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0(v_name_2723_, v_decl_2724_, v_ref_2725_);
v_res_2727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2727_, 0, _res.v0);
}
lean_dec_ref(v_decl_2724_);
return v_res_2727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2745_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_));
v___x_2746_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_));
v___x_2747_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0(v___x_2745_, v___x_2746_, v___x_2747_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4____boxed(lean_object* v_a_2750_){
_start:
{
lean_object* v_res_2751_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_();
v_res_2751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2751_, 0, _res.v0);
}
return v_res_2751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(lean_object* v_o_2755_, lean_object* v_k_2756_, uint8_t v_v_2757_){
_start:
{
lean_object* v_map_2758_; uint8_t v_hasTrace_2759_; lean_object* v___x_2761_; uint8_t v_isShared_2762_; uint8_t v_isSharedCheck_2773_; 
v_map_2758_ = lean_ctor_get(v_o_2755_, 0);
v_hasTrace_2759_ = lean_ctor_get_uint8(v_o_2755_, sizeof(void*)*1);
v_isSharedCheck_2773_ = !lean_is_exclusive(v_o_2755_);
if (v_isSharedCheck_2773_ == 0)
{
v___x_2761_ = v_o_2755_;
v_isShared_2762_ = v_isSharedCheck_2773_;
goto v_resetjp_2760_;
}
else
{
lean_inc(v_map_2758_);
lean_dec(v_o_2755_);
v___x_2761_ = lean_box(0);
v_isShared_2762_ = v_isSharedCheck_2773_;
goto v_resetjp_2760_;
}
v_resetjp_2760_:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2763_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2763_, 0, v_v_2757_);
lean_inc(v_k_2756_);
v___x_2764_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_2756_, v___x_2763_, v_map_2758_);
if (v_hasTrace_2759_ == 0)
{
lean_object* v___x_2765_; uint8_t v___x_2766_; lean_object* v___x_2768_; 
v___x_2765_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__1));
v___x_2766_ = l_Lean_Name_isPrefixOf(v___x_2765_, v_k_2756_);
lean_dec(v_k_2756_);
if (v_isShared_2762_ == 0)
{
lean_ctor_set(v___x_2761_, 0, v___x_2764_);
v___x_2768_ = v___x_2761_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2769_; 
v_reuseFailAlloc_2769_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2769_, 0, v___x_2764_);
v___x_2768_ = v_reuseFailAlloc_2769_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
lean_ctor_set_uint8(v___x_2768_, sizeof(void*)*1, v___x_2766_);
return v___x_2768_;
}
}
else
{
lean_object* v___x_2771_; 
lean_dec(v_k_2756_);
if (v_isShared_2762_ == 0)
{
lean_ctor_set(v___x_2761_, 0, v___x_2764_);
v___x_2771_ = v___x_2761_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v___x_2764_);
lean_ctor_set_uint8(v_reuseFailAlloc_2772_, sizeof(void*)*1, v_hasTrace_2759_);
v___x_2771_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
return v___x_2771_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___boxed(lean_object* v_o_2774_, lean_object* v_k_2775_, lean_object* v_v_2776_){
_start:
{
uint8_t v_v_boxed_2777_; lean_object* v_res_2778_; 
v_v_boxed_2777_ = lean_unbox(v_v_2776_);
v_res_2778_ = l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(v_o_2774_, v_k_2775_, v_v_boxed_2777_);
return v_res_2778_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(lean_object* v_opts_2779_, lean_object* v_opt_2780_){
_start:
{
lean_object* v_name_2781_; lean_object* v_defValue_2782_; lean_object* v_map_2783_; lean_object* v___x_2784_; 
v_name_2781_ = lean_ctor_get(v_opt_2780_, 0);
v_defValue_2782_ = lean_ctor_get(v_opt_2780_, 1);
v_map_2783_ = lean_ctor_get(v_opts_2779_, 0);
v___x_2784_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2783_, v_name_2781_);
if (!lean_is_scalar(v___x_2784_))
{
lean_object* v_val_2786_; 
v_val_2786_ = lean_ctor_get(v___x_2784_, 0);
lean_inc(v_val_2786_);
lean_dec_ref_known(v___x_2784_, 1);
if (lean_obj_tag(v_val_2786_) == 1)
{
uint8_t v_v_2787_; 
v_v_2787_ = lean_ctor_get_uint8(v_val_2786_, 0);
lean_dec_ref_known(v_val_2786_, 0);
return v_v_2787_;
}
else
{
uint8_t v___x_2788_; 
lean_dec(v_val_2786_);
v___x_2788_ = lean_unbox(v_defValue_2782_);
return v___x_2788_;
}
}
else
{
uint8_t v___x_2785_; 
v___x_2785_ = lean_unbox(v_defValue_2782_);
return v___x_2785_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1___boxed(lean_object* v_opts_2789_, lean_object* v_opt_2790_){
_start:
{
uint8_t v_res_2791_; lean_object* v_r_2792_; 
v_res_2791_ = l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(v_opts_2789_, v_opt_2790_);
lean_dec_ref(v_opt_2790_);
lean_dec_ref(v_opts_2789_);
v_r_2792_ = lean_box(v_res_2791_);
return v_r_2792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__0(uint8_t v_suppressInsideQuot_2798_, lean_object* v_ctx_2799_){
_start:
{
lean_object* v_toParserModuleContext_2800_; lean_object* v_toInputContext_2801_; lean_object* v_toCacheableParserContext_2802_; lean_object* v_tokens_2803_; lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2823_; 
v_toParserModuleContext_2800_ = lean_ctor_get(v_ctx_2799_, 1);
v_toInputContext_2801_ = lean_ctor_get(v_ctx_2799_, 0);
v_toCacheableParserContext_2802_ = lean_ctor_get(v_ctx_2799_, 2);
v_tokens_2803_ = lean_ctor_get(v_ctx_2799_, 3);
v_isSharedCheck_2823_ = !lean_is_exclusive(v_ctx_2799_);
if (v_isSharedCheck_2823_ == 0)
{
v___x_2805_ = v_ctx_2799_;
v_isShared_2806_ = v_isSharedCheck_2823_;
goto v_resetjp_2804_;
}
else
{
lean_inc(v_tokens_2803_);
lean_inc(v_toCacheableParserContext_2802_);
lean_inc(v_toParserModuleContext_2800_);
lean_inc(v_toInputContext_2801_);
lean_dec(v_ctx_2799_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2823_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
lean_object* v_env_2807_; lean_object* v_options_2808_; lean_object* v_currNamespace_2809_; lean_object* v_openDecls_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2822_; 
v_env_2807_ = lean_ctor_get(v_toParserModuleContext_2800_, 0);
v_options_2808_ = lean_ctor_get(v_toParserModuleContext_2800_, 1);
v_currNamespace_2809_ = lean_ctor_get(v_toParserModuleContext_2800_, 2);
v_openDecls_2810_ = lean_ctor_get(v_toParserModuleContext_2800_, 3);
v_isSharedCheck_2822_ = !lean_is_exclusive(v_toParserModuleContext_2800_);
if (v_isSharedCheck_2822_ == 0)
{
v___x_2812_ = v_toParserModuleContext_2800_;
v_isShared_2813_ = v_isSharedCheck_2822_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_openDecls_2810_);
lean_inc(v_currNamespace_2809_);
lean_inc(v_options_2808_);
lean_inc(v_env_2807_);
lean_dec(v_toParserModuleContext_2800_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2822_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2817_; 
v___x_2814_ = ((lean_object*)(l_Lean_Parser_evalInsideQuot___lam__0___closed__2));
v___x_2815_ = l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(v_options_2808_, v___x_2814_, v_suppressInsideQuot_2798_);
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 1, v___x_2815_);
v___x_2817_ = v___x_2812_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v_env_2807_);
lean_ctor_set(v_reuseFailAlloc_2821_, 1, v___x_2815_);
lean_ctor_set(v_reuseFailAlloc_2821_, 2, v_currNamespace_2809_);
lean_ctor_set(v_reuseFailAlloc_2821_, 3, v_openDecls_2810_);
v___x_2817_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2819_; 
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 1, v___x_2817_);
v___x_2819_ = v___x_2805_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v_toInputContext_2801_);
lean_ctor_set(v_reuseFailAlloc_2820_, 1, v___x_2817_);
lean_ctor_set(v_reuseFailAlloc_2820_, 2, v_toCacheableParserContext_2802_);
lean_ctor_set(v_reuseFailAlloc_2820_, 3, v_tokens_2803_);
v___x_2819_ = v_reuseFailAlloc_2820_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
return v___x_2819_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__0___boxed(lean_object* v_suppressInsideQuot_2824_, lean_object* v_ctx_2825_){
_start:
{
uint8_t v_suppressInsideQuot_boxed_2826_; lean_object* v_res_2827_; 
v_suppressInsideQuot_boxed_2826_ = lean_unbox(v_suppressInsideQuot_2824_);
v_res_2827_ = l_Lean_Parser_evalInsideQuot___lam__0(v_suppressInsideQuot_boxed_2826_, v_ctx_2825_);
return v_res_2827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__1(lean_object* v_fn_2828_, lean_object* v_declName_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_){
_start:
{
lean_object* v_toCacheableParserContext_2832_; lean_object* v_toParserModuleContext_2833_; lean_object* v_quotDepth_2834_; uint8_t v_suppressInsideQuot_2835_; lean_object* v___x_2836_; uint8_t v___x_2837_; 
v_toCacheableParserContext_2832_ = lean_ctor_get(v___y_2830_, 2);
v_toParserModuleContext_2833_ = lean_ctor_get(v___y_2830_, 1);
v_quotDepth_2834_ = lean_ctor_get(v_toCacheableParserContext_2832_, 1);
v_suppressInsideQuot_2835_ = lean_ctor_get_uint8(v_toCacheableParserContext_2832_, sizeof(void*)*4);
v___x_2836_ = lean_unsigned_to_nat(0u);
v___x_2837_ = lean_nat_dec_lt(v___x_2836_, v_quotDepth_2834_);
if (v___x_2837_ == 0)
{
lean_object* v___x_2838_; 
lean_dec(v_declName_2829_);
v___x_2838_ = lean_apply_2(v_fn_2828_, v___y_2830_, v___y_2831_);
return v___x_2838_;
}
else
{
if (v_suppressInsideQuot_2835_ == 0)
{
lean_object* v_env_2839_; lean_object* v_options_2840_; lean_object* v___x_2841_; uint8_t v___x_2842_; 
v_env_2839_ = lean_ctor_get(v_toParserModuleContext_2833_, 0);
v_options_2840_ = lean_ctor_get(v_toParserModuleContext_2833_, 1);
v___x_2841_ = l_Lean_Parser_internal_parseQuotWithCurrentStage;
v___x_2842_ = l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(v_options_2840_, v___x_2841_);
if (v___x_2842_ == 0)
{
lean_object* v___x_2843_; 
lean_dec(v_declName_2829_);
v___x_2843_ = lean_apply_2(v_fn_2828_, v___y_2830_, v___y_2831_);
return v___x_2843_;
}
else
{
uint8_t v___x_2844_; 
v___x_2844_ = l_Lean_Environment_contains(v_env_2839_, v_declName_2829_, v___x_2842_);
if (v___x_2844_ == 0)
{
lean_object* v___x_2845_; 
lean_dec(v_declName_2829_);
v___x_2845_ = lean_apply_2(v_fn_2828_, v___y_2830_, v___y_2831_);
return v___x_2845_;
}
else
{
lean_object* v___x_2846_; lean_object* v___f_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; 
v___x_2846_ = lean_box(v_suppressInsideQuot_2835_);
v___f_2847_ = lean_alloc_closure((void*)(l_Lean_Parser_evalInsideQuot___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2847_, 0, v___x_2846_);
v___x_2848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2848_, 0, v_fn_2828_);
v___x_2849_ = lean_alloc_closure((void*)(l_Lean_Parser_evalParserConst), 4, 2);
lean_closure_set(v___x_2849_, 0, v_declName_2829_);
lean_closure_set(v___x_2849_, 1, v___x_2848_);
v___x_2850_ = l_Lean_Parser_adaptUncacheableContextFn(v___f_2847_, v___x_2849_, v___y_2830_, v___y_2831_);
return v___x_2850_;
}
}
}
else
{
lean_object* v___x_2851_; 
lean_dec(v_declName_2829_);
v___x_2851_ = lean_apply_2(v_fn_2828_, v___y_2830_, v___y_2831_);
return v___x_2851_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot(lean_object* v_declName_2852_, lean_object* v_p_2853_){
_start:
{
lean_object* v_info_2854_; lean_object* v_fn_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2863_; 
v_info_2854_ = lean_ctor_get(v_p_2853_, 0);
v_fn_2855_ = lean_ctor_get(v_p_2853_, 1);
v_isSharedCheck_2863_ = !lean_is_exclusive(v_p_2853_);
if (v_isSharedCheck_2863_ == 0)
{
v___x_2857_ = v_p_2853_;
v_isShared_2858_ = v_isSharedCheck_2863_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_fn_2855_);
lean_inc(v_info_2854_);
lean_dec(v_p_2853_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2863_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
lean_object* v___f_2859_; lean_object* v___x_2861_; 
v___f_2859_ = lean_alloc_closure((void*)(l_Lean_Parser_evalInsideQuot___lam__1), 4, 2);
lean_closure_set(v___f_2859_, 0, v_fn_2855_);
lean_closure_set(v___f_2859_, 1, v_declName_2852_);
if (v_isShared_2858_ == 0)
{
lean_ctor_set(v___x_2857_, 1, v___f_2859_);
v___x_2861_ = v___x_2857_;
goto v_reusejp_2860_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_info_2854_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v___f_2859_);
v___x_2861_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2860_;
}
v_reusejp_2860_:
{
return v___x_2861_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addBuiltinParser(lean_object* v_catName_2864_, lean_object* v_declName_2865_, uint8_t v_leading_2866_, lean_object* v_p_2867_, lean_object* v_prio_2868_){
_start:
{
lean_object* v_p_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___y_2874_; uint8_t v___y_2875_; 
lean_inc_n(v_declName_2865_, 2);
v_p_2870_ = l_Lean_Parser_evalInsideQuot(v_declName_2865_, v_p_2867_);
v___x_2871_ = l_Lean_Parser_builtinParserCategoriesRef;
v___x_2872_ = lean_st_ref_get(v___x_2871_);
lean_inc_ref(v_p_2870_);
{
struct lean_results_1 _res = l_Lean_Parser_addParser(v___x_2872_, v_catName_2864_, v_declName_2865_, v_leading_2866_, v_p_2870_, v_prio_2868_);
v___x_2873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2873_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_2873_);
v___y_2874_ = _res.v0;
v___y_2875_ = _res.v1;
}
if (v___y_2875_ == 0)
{
lean_object* v___x_2876_; lean_object* v_info_2877_; lean_object* v_collectKinds_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; 
v___x_2876_ = lean_st_ref_swap(v___x_2871_, v___y_2874_);
lean_dec(v___x_2876_);
v_info_2877_ = lean_ctor_get(v_p_2870_, 0);
lean_inc_ref(v_info_2877_);
lean_dec_ref(v_p_2870_);
v_collectKinds_2878_ = lean_ctor_get(v_info_2877_, 1);
v___x_2879_ = l_Lean_Parser_builtinSyntaxNodeKindSetRef;
v___x_2880_ = lean_st_ref_take(v___x_2879_);
lean_inc_ref(v_collectKinds_2878_);
v___x_2881_ = lean_apply_1(v_collectKinds_2878_, v___x_2880_);
v___x_2882_ = lean_st_ref_put(v___x_2879_, v___x_2881_);
return l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens(v_info_2877_, v_declName_2865_);
}
else
{
uint8_t v_tag_2885_; 
lean_dec_ref(v_p_2870_);
lean_dec(v_declName_2865_);
v_tag_2885_ = 1;
struct lean_results_1 _res = {v___y_2874_, v_tag_2885_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinParser___boxed(lean_object* v_catName_2886_, lean_object* v_declName_2887_, lean_object* v_leading_2888_, lean_object* v_p_2889_, lean_object* v_prio_2890_, lean_object* v_a_2891_){
_start:
{
uint8_t v_leading_boxed_2892_; lean_object* v_res_2893_; 
v_leading_boxed_2892_ = lean_unbox(v_leading_2888_);
{
struct lean_results_1 _res = l_Lean_Parser_addBuiltinParser(v_catName_2886_, v_declName_2887_, v_leading_boxed_2892_, v_p_2889_, v_prio_2890_);
v_res_2893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2893_, 0, _res.v0);
}
return v_res_2893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addBuiltinLeadingParser(lean_object* v_catName_2894_, lean_object* v_declName_2895_, lean_object* v_p_2896_, lean_object* v_prio_2897_){
_start:
{
uint8_t v___x_2899_; 
v___x_2899_ = 1;
return l_Lean_Parser_addBuiltinParser(v_catName_2894_, v_declName_2895_, v___x_2899_, v_p_2896_, v_prio_2897_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinLeadingParser___boxed(lean_object* v_catName_2902_, lean_object* v_declName_2903_, lean_object* v_p_2904_, lean_object* v_prio_2905_, lean_object* v_a_2906_){
_start:
{
lean_object* v_res_2907_; 
{
struct lean_results_1 _res = l_Lean_Parser_addBuiltinLeadingParser(v_catName_2902_, v_declName_2903_, v_p_2904_, v_prio_2905_);
v_res_2907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2907_, 0, _res.v0);
}
return v_res_2907_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addBuiltinTrailingParser(lean_object* v_catName_2908_, lean_object* v_declName_2909_, lean_object* v_p_2910_, lean_object* v_prio_2911_){
_start:
{
uint8_t v___x_2913_; 
v___x_2913_ = 0;
return l_Lean_Parser_addBuiltinParser(v_catName_2908_, v_declName_2909_, v___x_2913_, v_p_2910_, v_prio_2911_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinTrailingParser___boxed(lean_object* v_catName_2916_, lean_object* v_declName_2917_, lean_object* v_p_2918_, lean_object* v_prio_2919_, lean_object* v_a_2920_){
_start:
{
lean_object* v_res_2921_; 
{
struct lean_results_1 _res = l_Lean_Parser_addBuiltinTrailingParser(v_catName_2916_, v_declName_2917_, v_p_2918_, v_prio_2919_);
v_res_2921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2921_, 0, _res.v0);
}
return v_res_2921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkCategoryAntiquotParser(lean_object* v_kind_2922_){
_start:
{
uint8_t v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; 
v___x_2923_ = 1;
lean_inc(v_kind_2922_);
v___x_2924_ = l_Lean_Name_toString(v_kind_2922_, v___x_2923_);
v___x_2925_ = l_Lean_Parser_mkAntiquot(v___x_2924_, v_kind_2922_, v___x_2923_, v___x_2923_);
return v___x_2925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkCategoryAntiquotParserFn(lean_object* v_kind_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_){
_start:
{
lean_object* v___x_2929_; lean_object* v_fn_2930_; lean_object* v___x_2931_; 
v___x_2929_ = l_Lean_Parser_mkCategoryAntiquotParser(v_kind_2926_);
v_fn_2930_ = lean_ctor_get(v___x_2929_, 1);
lean_inc_ref(v_fn_2930_);
lean_dec_ref(v___x_2929_);
v___x_2931_ = lean_apply_2(v_fn_2930_, v_a_2927_, v_a_2928_);
return v___x_2931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnImpl___lam__0(lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_){
_start:
{
lean_object* v___x_2935_; lean_object* v_fn_2936_; lean_object* v___x_2937_; 
v___x_2935_ = l_Lean_Parser_mkCategoryAntiquotParser(v___y_2932_);
v_fn_2936_ = lean_ctor_get(v___x_2935_, 1);
lean_inc_ref(v_fn_2936_);
lean_dec_ref(v___x_2935_);
v___x_2937_ = lean_apply_2(v_fn_2936_, v___y_2933_, v___y_2934_);
return v___x_2937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnImpl(lean_object* v_catName_2946_, lean_object* v_ctx_2947_, lean_object* v_s_2948_){
_start:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; uint8_t v___x_2951_; uint8_t v___x_2952_; lean_object* v___y_2954_; 
v___x_2949_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2950_ = ((lean_object*)(l_Lean_Parser_categoryParserFnImpl___closed__1));
v___x_2951_ = lean_name_eq(v_catName_2946_, v___x_2950_);
v___x_2952_ = 1;
if (v___x_2951_ == 0)
{
v___y_2954_ = v_catName_2946_;
goto v___jp_2953_;
}
else
{
lean_object* v___x_2977_; 
lean_dec(v_catName_2946_);
v___x_2977_ = ((lean_object*)(l_Lean_Parser_categoryParserFnImpl___closed__5));
v___y_2954_ = v___x_2977_;
goto v___jp_2953_;
}
v___jp_2953_:
{
lean_object* v_toParserModuleContext_2955_; lean_object* v_env_2956_; lean_object* v___x_2957_; lean_object* v_ext_2958_; lean_object* v_toEnvExtension_2959_; lean_object* v_asyncMode_2960_; uint8_t v___x_2961_; lean_object* v___x_2962_; lean_object* v_categories_2963_; lean_object* v___x_2964_; 
v_toParserModuleContext_2955_ = lean_ctor_get(v_ctx_2947_, 1);
v_env_2956_ = lean_ctor_get(v_toParserModuleContext_2955_, 0);
v___x_2957_ = l_Lean_Parser_parserExtension;
v_ext_2958_ = lean_ctor_get(v___x_2957_, 1);
v_toEnvExtension_2959_ = lean_ctor_get(v_ext_2958_, 0);
v_asyncMode_2960_ = lean_ctor_get(v_toEnvExtension_2959_, 2);
v___x_2961_ = 0;
v___x_2962_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2949_, v___x_2957_, v_env_2956_, v_asyncMode_2960_, v___x_2961_);
v_categories_2963_ = lean_ctor_get(v___x_2962_, 2);
lean_inc_ref(v_categories_2963_);
lean_dec(v___x_2962_);
v___x_2964_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_2963_, v___y_2954_);
lean_dec_ref(v_categories_2963_);
if (!lean_is_scalar(v___x_2964_))
{
lean_object* v_val_2972_; lean_object* v_tables_2973_; uint8_t v_behavior_2974_; lean_object* v___f_2975_; lean_object* v___x_2976_; 
v_val_2972_ = lean_ctor_get(v___x_2964_, 0);
lean_inc(v_val_2972_);
lean_dec_ref_known(v___x_2964_, 1);
v_tables_2973_ = lean_ctor_get(v_val_2972_, 2);
lean_inc_ref(v_tables_2973_);
v_behavior_2974_ = lean_ctor_get_uint8(v_val_2972_, sizeof(void*)*3);
lean_dec(v_val_2972_);
lean_inc(v___y_2954_);
v___f_2975_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParserFnImpl___lam__0), 3, 1);
lean_closure_set(v___f_2975_, 0, v___y_2954_);
v___x_2976_ = l_Lean_Parser_prattParser(v___y_2954_, v_tables_2973_, v_behavior_2974_, v___f_2975_, v_ctx_2947_, v_s_2948_);
return v___x_2976_;
}
else
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; 
lean_dec_ref(v_ctx_2947_);
v___x_2965_ = ((lean_object*)(l_Lean_Parser_categoryParserFnImpl___closed__2));
v___x_2966_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_2954_, v___x_2952_);
v___x_2967_ = lean_string_append(v___x_2965_, v___x_2966_);
lean_dec_ref(v___x_2966_);
v___x_2968_ = ((lean_object*)(l_Lean_Parser_categoryParserFnImpl___closed__3));
v___x_2969_ = lean_string_append(v___x_2967_, v___x_2968_);
v___x_2970_ = lean_box(0);
v___x_2971_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2948_, v___x_2969_, v___x_2970_, v___x_2952_);
return v___x_2971_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; uint8_t v_tag_2984_; 
v___x_2980_ = l_Lean_Parser_categoryParserFnRef;
v___x_2981_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_));
v___x_2982_ = lean_box(0);
v___x_2983_ = lean_st_ref_swap(v___x_2980_, v___x_2981_);
lean_dec(v___x_2983_);
v_tag_2984_ = 0;
struct lean_results_1 _res = {v___x_2982_, v_tag_2984_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2____boxed(lean_object* v_a_2985_){
_start:
{
lean_object* v_res_2986_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_();
v_res_2986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2986_, 0, _res.v0);
}
return v_res_2986_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2987_; lean_object* v___x_2988_; 
v___x_2987_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_2988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2988_, 0, v___x_2987_);
return v___x_2988_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2989_; lean_object* v___x_2990_; 
v___x_2989_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0);
v___x_2990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2990_, 0, v___x_2989_);
lean_ctor_set(v___x_2990_, 1, v___x_2989_);
return v___x_2990_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(lean_object* v_ext_2991_, lean_object* v_b_2992_, uint8_t v_kind_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_){
_start:
{
lean_object* v_toCold_2997_; lean_object* v_currNamespace_2998_; lean_object* v___x_2999_; lean_object* v_env_3000_; lean_object* v_nextMacroScope_3001_; lean_object* v_ngen_3002_; lean_object* v_auxDeclNGen_3003_; lean_object* v_traceState_3004_; lean_object* v_recordedDeps_3005_; lean_object* v_messages_3006_; lean_object* v_infoState_3007_; lean_object* v_snapshotTasks_3008_; lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3020_; 
v_toCold_2997_ = lean_ctor_get(v___y_2994_, 0);
v_currNamespace_2998_ = lean_ctor_get(v_toCold_2997_, 4);
v___x_2999_ = lean_st_ref_take(v___y_2995_);
v_env_3000_ = lean_ctor_get(v___x_2999_, 0);
v_nextMacroScope_3001_ = lean_ctor_get(v___x_2999_, 1);
v_ngen_3002_ = lean_ctor_get(v___x_2999_, 2);
v_auxDeclNGen_3003_ = lean_ctor_get(v___x_2999_, 3);
v_traceState_3004_ = lean_ctor_get(v___x_2999_, 4);
v_recordedDeps_3005_ = lean_ctor_get(v___x_2999_, 6);
v_messages_3006_ = lean_ctor_get(v___x_2999_, 7);
v_infoState_3007_ = lean_ctor_get(v___x_2999_, 8);
v_snapshotTasks_3008_ = lean_ctor_get(v___x_2999_, 9);
v_isSharedCheck_3020_ = !lean_is_exclusive(v___x_2999_);
if (v_isSharedCheck_3020_ == 0)
{
lean_object* v_unused_3021_; 
v_unused_3021_ = lean_ctor_get(v___x_2999_, 5);
lean_dec(v_unused_3021_);
v___x_3010_ = v___x_2999_;
v_isShared_3011_ = v_isSharedCheck_3020_;
goto v_resetjp_3009_;
}
else
{
lean_inc(v_snapshotTasks_3008_);
lean_inc(v_infoState_3007_);
lean_inc(v_messages_3006_);
lean_inc(v_recordedDeps_3005_);
lean_inc(v_traceState_3004_);
lean_inc(v_auxDeclNGen_3003_);
lean_inc(v_ngen_3002_);
lean_inc(v_nextMacroScope_3001_);
lean_inc(v_env_3000_);
lean_dec(v___x_2999_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3020_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3016_; 
v___x_3012_ = lean_box(0);
lean_inc(v_currNamespace_2998_);
v___x_3013_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_3000_, v_ext_2991_, v_b_2992_, v_kind_2993_, v_currNamespace_2998_);
v___x_3014_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1);
if (v_isShared_3011_ == 0)
{
lean_ctor_set(v___x_3010_, 5, v___x_3014_);
lean_ctor_set(v___x_3010_, 0, v___x_3013_);
v___x_3016_ = v___x_3010_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3019_; 
v_reuseFailAlloc_3019_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3019_, 0, v___x_3013_);
lean_ctor_set(v_reuseFailAlloc_3019_, 1, v_nextMacroScope_3001_);
lean_ctor_set(v_reuseFailAlloc_3019_, 2, v_ngen_3002_);
lean_ctor_set(v_reuseFailAlloc_3019_, 3, v_auxDeclNGen_3003_);
lean_ctor_set(v_reuseFailAlloc_3019_, 4, v_traceState_3004_);
lean_ctor_set(v_reuseFailAlloc_3019_, 5, v___x_3014_);
lean_ctor_set(v_reuseFailAlloc_3019_, 6, v_recordedDeps_3005_);
lean_ctor_set(v_reuseFailAlloc_3019_, 7, v_messages_3006_);
lean_ctor_set(v_reuseFailAlloc_3019_, 8, v_infoState_3007_);
lean_ctor_set(v_reuseFailAlloc_3019_, 9, v_snapshotTasks_3008_);
v___x_3016_ = v_reuseFailAlloc_3019_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
lean_object* v___x_3017_; uint8_t v_tag_3018_; 
v___x_3017_ = lean_st_ref_put(v___y_2995_, v___x_3016_);
v_tag_3018_ = 0;
struct lean_results_1 _res = {v___x_3012_, v_tag_3018_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___boxed(lean_object* v_ext_3022_, lean_object* v_b_3023_, lean_object* v_kind_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_){
_start:
{
uint8_t v_kind_boxed_3028_; lean_object* v_res_3029_; 
v_kind_boxed_3028_ = lean_unbox(v_kind_3024_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(v_ext_3022_, v_b_3023_, v_kind_boxed_3028_, v___y_3025_, v___y_3026_);
v_res_3029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3029_, 0, _res.v0);
}
lean_dec(v___y_3026_);
lean_dec_ref(v___y_3025_);
return v_res_3029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1(lean_object* v_00_u03b1_3030_, lean_object* v_00_u03b2_3031_, lean_object* v_00_u03c3_3032_, lean_object* v_ext_3033_, lean_object* v_b_3034_, uint8_t v_kind_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_){
_start:
{
return l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(v_ext_3033_, v_b_3034_, v_kind_3035_, v___y_3036_, v___y_3037_);
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___boxed(lean_object* v_00_u03b1_3041_, lean_object* v_00_u03b2_3042_, lean_object* v_00_u03c3_3043_, lean_object* v_ext_3044_, lean_object* v_b_3045_, lean_object* v_kind_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_){
_start:
{
uint8_t v_kind_boxed_3050_; lean_object* v_res_3051_; 
v_kind_boxed_3050_ = lean_unbox(v_kind_3046_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1(v_00_u03b1_3041_, v_00_u03b2_3042_, v_00_u03c3_3043_, v_ext_3044_, v_b_3045_, v_kind_boxed_3050_, v___y_3047_, v___y_3048_);
v_res_3051_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3051_, 0, _res.v0);
}
lean_dec(v___y_3048_);
lean_dec_ref(v___y_3047_);
return v_res_3051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(lean_object* v_x_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_){
_start:
{
if (lean_ptr_tag(v_x_3052_) == 0)
{
lean_object* v_a_3056_; lean_object* v___x_3057_; 
v_a_3056_ = lean_ctor_get(v_x_3052_, 0);
lean_inc(v_a_3056_);
lean_dec_ref_known(v_x_3052_, 1);
v___x_3057_ = l_Lean_stringToMessageData(v_a_3056_);
return l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_3057_, v___y_3053_, v___y_3054_);
}
else
{
lean_object* v_a_3060_; uint8_t v_tag_3061_; 
v_a_3060_ = lean_ctor_get(v_x_3052_, 0);
lean_inc(v_a_3060_);
lean_dec_ref_known(v_x_3052_, 1);
v_tag_3061_ = 0;
struct lean_results_1 _res = {v_a_3060_, v_tag_3061_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg___boxed(lean_object* v_x_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_){
_start:
{
lean_object* v_res_3066_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(v_x_3062_, v___y_3063_, v___y_3064_);
v_res_3066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3066_, 0, _res.v0);
}
lean_dec(v___y_3064_);
lean_dec_ref(v___y_3063_);
return v_res_3066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_addToken(lean_object* v_tk_3067_, uint8_t v_kind_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_){
_start:
{
lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v_env_3074_; lean_object* v___x_3075_; lean_object* v_ext_3076_; lean_object* v_toEnvExtension_3077_; lean_object* v_asyncMode_3078_; uint8_t v___x_3079_; lean_object* v___x_3080_; lean_object* v_tokens_3081_; lean_object* v___x_3082_; lean_object* v___y_3083_; uint8_t v___y_3084_; 
v___x_3072_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3073_ = lean_st_ref_get(v_a_3070_);
v_env_3074_ = lean_ctor_get(v___x_3073_, 0);
lean_inc_ref(v_env_3074_);
lean_dec(v___x_3073_);
v___x_3075_ = l_Lean_Parser_parserExtension;
v_ext_3076_ = lean_ctor_get(v___x_3075_, 1);
v_toEnvExtension_3077_ = lean_ctor_get(v_ext_3076_, 0);
v_asyncMode_3078_ = lean_ctor_get(v_toEnvExtension_3077_, 2);
v___x_3079_ = 0;
v___x_3080_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3072_, v___x_3075_, v_env_3074_, v_asyncMode_3078_, v___x_3079_);
lean_dec_ref(v_env_3074_);
v_tokens_3081_ = lean_ctor_get(v___x_3080_, 0);
lean_inc_ref(v_tokens_3081_);
lean_dec(v___x_3080_);
lean_inc_ref(v_tk_3067_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(v_tokens_3081_, v_tk_3067_);
v___x_3082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3082_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(v___x_3082_, v_a_3069_, v_a_3070_);
v___y_3083_ = _res.v0;
v___y_3084_ = _res.v1;
}
if (v___y_3084_ == 0)
{
lean_object* v___x_3085_; 
lean_dec(v___y_3083_);
v___x_3085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3085_, 0, v_tk_3067_);
return l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(v___x_3075_, v___x_3085_, v_kind_3068_, v_a_3069_, v_a_3070_);
}
else
{
uint8_t v_tag_3088_; 
lean_dec_ref(v_tk_3067_);
v_tag_3088_ = 1;
struct lean_results_1 _res = {v___y_3083_, v_tag_3088_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addToken___boxed(lean_object* v_tk_3089_, lean_object* v_kind_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_){
_start:
{
uint8_t v_kind_boxed_3094_; lean_object* v_res_3095_; 
v_kind_boxed_3094_ = lean_unbox(v_kind_3090_);
{
struct lean_results_1 _res = l_Lean_Parser_addToken(v_tk_3089_, v_kind_boxed_3094_, v_a_3091_, v_a_3092_);
v_res_3095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3095_, 0, _res.v0);
}
lean_dec(v_a_3092_);
lean_dec_ref(v_a_3091_);
return v_res_3095_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0(lean_object* v_00_u03b1_3096_, lean_object* v_x_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_){
_start:
{
return l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(v_x_3097_, v___y_3098_, v___y_3099_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___boxed(lean_object* v_00_u03b1_3103_, lean_object* v_x_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_){
_start:
{
lean_object* v_res_3108_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0(v_00_u03b1_3103_, v_x_3104_, v___y_3105_, v___y_3106_);
v_res_3108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3108_, 0, _res.v0);
}
lean_dec(v___y_3106_);
lean_dec_ref(v___y_3105_);
return v_res_3108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addSyntaxNodeKind(lean_object* v_env_3109_, lean_object* v_k_3110_){
_start:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; 
v___x_3111_ = l_Lean_Parser_parserExtension;
v___x_3112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3112_, 0, v_k_3110_);
v___x_3113_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v___x_3111_, v_env_3109_, v___x_3112_);
return v___x_3113_;
}
}
static uint8_t _init_l_Lean_Parser_isValidSyntaxNodeKind___closed__0(void){
_start:
{
lean_object* v___x_3114_; uint8_t v___x_3115_; 
v___x_3114_ = lean_box(0);
v___x_3115_ = lean_internal_is_stage0(v___x_3114_);
return v___x_3115_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isValidSyntaxNodeKind(lean_object* v_env_3116_, lean_object* v_k_3117_){
_start:
{
lean_object* v___x_3118_; lean_object* v_ext_3119_; lean_object* v_toEnvExtension_3120_; lean_object* v_asyncMode_3121_; lean_object* v___x_3122_; uint8_t v___x_3123_; lean_object* v___x_3124_; lean_object* v_kinds_3125_; uint8_t v___x_3126_; 
v___x_3118_ = l_Lean_Parser_parserExtension;
v_ext_3119_ = lean_ctor_get(v___x_3118_, 1);
v_toEnvExtension_3120_ = lean_ctor_get(v_ext_3119_, 0);
v_asyncMode_3121_ = lean_ctor_get(v_toEnvExtension_3120_, 2);
v___x_3122_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3123_ = 0;
v___x_3124_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3122_, v___x_3118_, v_env_3116_, v_asyncMode_3121_, v___x_3123_);
v_kinds_3125_ = lean_ctor_get(v___x_3124_, 1);
lean_inc_ref(v_kinds_3125_);
lean_dec(v___x_3124_);
v___x_3126_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_kinds_3125_, v_k_3117_);
lean_dec_ref(v_kinds_3125_);
if (v___x_3126_ == 0)
{
uint8_t v___x_3127_; 
v___x_3127_ = lean_uint8_once(&l_Lean_Parser_isValidSyntaxNodeKind___closed__0, &l_Lean_Parser_isValidSyntaxNodeKind___closed__0_once, _init_l_Lean_Parser_isValidSyntaxNodeKind___closed__0);
if (v___x_3127_ == 0)
{
return v___x_3123_;
}
else
{
uint8_t v___x_3128_; 
v___x_3128_ = l_Lean_Environment_contains(v_env_3116_, v_k_3117_, v___x_3127_);
return v___x_3128_;
}
}
else
{
return v___x_3126_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isValidSyntaxNodeKind___boxed(lean_object* v_env_3129_, lean_object* v_k_3130_){
_start:
{
uint8_t v_res_3131_; lean_object* v_r_3132_; 
v_res_3131_ = l_Lean_Parser_isValidSyntaxNodeKind(v_env_3129_, v_k_3130_);
lean_dec(v_k_3130_);
lean_dec_ref(v_env_3129_);
v_r_3132_ = lean_box(v_res_3131_);
return v_r_3132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds___lam__0(lean_object* v_ks_3133_, lean_object* v_k_3134_, lean_object* v_x_3135_){
_start:
{
lean_object* v___x_3136_; 
v___x_3136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3136_, 0, v_k_3134_);
lean_ctor_set(v___x_3136_, 1, v_ks_3133_);
return v___x_3136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_3137_, lean_object* v_keys_3138_, lean_object* v_vals_3139_, lean_object* v_i_3140_, lean_object* v_acc_3141_){
_start:
{
lean_object* v___x_3142_; uint8_t v___x_3143_; 
v___x_3142_ = lean_array_get_size(v_keys_3138_);
v___x_3143_ = lean_nat_dec_lt(v_i_3140_, v___x_3142_);
if (v___x_3143_ == 0)
{
lean_dec(v_i_3140_);
lean_dec(v_f_3137_);
return v_acc_3141_;
}
else
{
lean_object* v_k_3144_; lean_object* v_v_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; 
v_k_3144_ = lean_array_fget_borrowed(v_keys_3138_, v_i_3140_);
v_v_3145_ = lean_array_fget_borrowed(v_vals_3139_, v_i_3140_);
lean_inc(v_f_3137_);
lean_inc(v_v_3145_);
lean_inc(v_k_3144_);
v___x_3146_ = lean_apply_3(v_f_3137_, v_acc_3141_, v_k_3144_, v_v_3145_);
v___x_3147_ = lean_unsigned_to_nat(1u);
v___x_3148_ = lean_nat_add(v_i_3140_, v___x_3147_);
lean_dec(v_i_3140_);
v_i_3140_ = v___x_3148_;
v_acc_3141_ = v___x_3146_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_3150_, lean_object* v_keys_3151_, lean_object* v_vals_3152_, lean_object* v_i_3153_, lean_object* v_acc_3154_){
_start:
{
lean_object* v_res_3155_; 
v_res_3155_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(v_f_3150_, v_keys_3151_, v_vals_3152_, v_i_3153_, v_acc_3154_);
lean_dec_ref(v_vals_3152_);
lean_dec_ref(v_keys_3151_);
return v_res_3155_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3156_, lean_object* v_as_3157_, size_t v_i_3158_, size_t v_stop_3159_, lean_object* v_b_3160_){
_start:
{
lean_object* v___y_3162_; uint8_t v___x_3166_; 
v___x_3166_ = lean_usize_dec_eq(v_i_3158_, v_stop_3159_);
if (v___x_3166_ == 0)
{
lean_object* v___x_3167_; 
v___x_3167_ = lean_array_uget_borrowed(v_as_3157_, v_i_3158_);
switch(lean_obj_tag(v___x_3167_))
{
case 0:
{
lean_object* v_key_3168_; lean_object* v_val_3169_; lean_object* v___x_3170_; 
v_key_3168_ = lean_ctor_get(v___x_3167_, 0);
v_val_3169_ = lean_ctor_get(v___x_3167_, 1);
lean_inc(v_f_3156_);
lean_inc(v_val_3169_);
lean_inc(v_key_3168_);
v___x_3170_ = lean_apply_3(v_f_3156_, v_b_3160_, v_key_3168_, v_val_3169_);
v___y_3162_ = v___x_3170_;
goto v___jp_3161_;
}
case 1:
{
lean_object* v_node_3171_; lean_object* v___x_3172_; 
v_node_3171_ = lean_ctor_get(v___x_3167_, 0);
lean_inc(v_f_3156_);
v___x_3172_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3156_, v_node_3171_, v_b_3160_);
v___y_3162_ = v___x_3172_;
goto v___jp_3161_;
}
case 2:
{
v___y_3162_ = v_b_3160_;
goto v___jp_3161_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_3156_);
return v_b_3160_;
}
v___jp_3161_:
{
size_t v___x_3163_; size_t v___x_3164_; 
v___x_3163_ = ((size_t)1ULL);
v___x_3164_ = lean_usize_add(v_i_3158_, v___x_3163_);
v_i_3158_ = v___x_3164_;
v_b_3160_ = v___y_3162_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(lean_object* v_f_3173_, lean_object* v_x_3174_, lean_object* v_x_3175_){
_start:
{
if (lean_ptr_tag(v_x_3174_) == 0)
{
lean_object* v_es_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; uint8_t v___x_3179_; 
v_es_3176_ = lean_ctor_get(v_x_3174_, 0);
v___x_3177_ = lean_unsigned_to_nat(0u);
v___x_3178_ = lean_array_get_size(v_es_3176_);
v___x_3179_ = lean_nat_dec_lt(v___x_3177_, v___x_3178_);
if (v___x_3179_ == 0)
{
lean_dec(v_f_3173_);
return v_x_3175_;
}
else
{
size_t v___x_3180_; size_t v___x_3181_; lean_object* v___x_3182_; 
v___x_3180_ = ((size_t)0ULL);
v___x_3181_ = lean_usize_of_nat(v___x_3178_);
v___x_3182_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3173_, v_es_3176_, v___x_3180_, v___x_3181_, v_x_3175_);
return v___x_3182_;
}
}
else
{
lean_object* v_ks_3183_; lean_object* v_vs_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; 
v_ks_3183_ = lean_ctor_get(v_x_3174_, 0);
v_vs_3184_ = lean_ctor_get(v_x_3174_, 1);
v___x_3185_ = lean_unsigned_to_nat(0u);
v___x_3186_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(v_f_3173_, v_ks_3183_, v_vs_3184_, v___x_3185_, v_x_3175_);
return v___x_3186_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_3187_, lean_object* v_x_3188_, lean_object* v_x_3189_){
_start:
{
lean_object* v_res_3190_; 
v_res_3190_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3187_, v_x_3188_, v_x_3189_);
lean_dec_ref(v_x_3188_);
return v_res_3190_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3191_, lean_object* v_as_3192_, lean_object* v_i_3193_, lean_object* v_stop_3194_, lean_object* v_b_3195_){
_start:
{
size_t v_i_boxed_3196_; size_t v_stop_boxed_3197_; lean_object* v_res_3198_; 
v_i_boxed_3196_ = lean_unbox_usize(v_i_3193_);
lean_dec(v_i_3193_);
v_stop_boxed_3197_ = lean_unbox_usize(v_stop_3194_);
lean_dec(v_stop_3194_);
v_res_3198_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3191_, v_as_3192_, v_i_boxed_3196_, v_stop_boxed_3197_, v_b_3195_);
lean_dec_ref(v_as_3192_);
return v_res_3198_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg___lam__0(lean_object* v_f_3199_, lean_object* v_x1_3200_, lean_object* v_x2_3201_, lean_object* v_x3_3202_){
_start:
{
lean_object* v___x_3203_; 
v___x_3203_ = lean_apply_3(v_f_3199_, v_x1_3200_, v_x2_3201_, v_x3_3202_);
return v___x_3203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(lean_object* v_map_3204_, lean_object* v_f_3205_, lean_object* v_init_3206_){
_start:
{
lean_object* v___f_3207_; lean_object* v___x_3208_; 
v___f_3207_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3207_, 0, v_f_3205_);
v___x_3208_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v___f_3207_, v_map_3204_, v_init_3206_);
return v___x_3208_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg___boxed(lean_object* v_map_3209_, lean_object* v_f_3210_, lean_object* v_init_3211_){
_start:
{
lean_object* v_res_3212_; 
v_res_3212_ = l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(v_map_3209_, v_f_3210_, v_init_3211_);
lean_dec_ref(v_map_3209_);
return v_res_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds(lean_object* v_env_3214_){
_start:
{
lean_object* v___x_3215_; lean_object* v_ext_3216_; lean_object* v_toEnvExtension_3217_; lean_object* v_asyncMode_3218_; lean_object* v___x_3219_; uint8_t v___x_3220_; lean_object* v___x_3221_; lean_object* v_kinds_3222_; lean_object* v___f_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3215_ = l_Lean_Parser_parserExtension;
v_ext_3216_ = lean_ctor_get(v___x_3215_, 1);
v_toEnvExtension_3217_ = lean_ctor_get(v_ext_3216_, 0);
v_asyncMode_3218_ = lean_ctor_get(v_toEnvExtension_3217_, 2);
v___x_3219_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3220_ = 0;
v___x_3221_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3219_, v___x_3215_, v_env_3214_, v_asyncMode_3218_, v___x_3220_);
v_kinds_3222_ = lean_ctor_get(v___x_3221_, 1);
lean_inc_ref(v_kinds_3222_);
lean_dec(v___x_3221_);
v___f_3223_ = ((lean_object*)(l_Lean_Parser_getSyntaxNodeKinds___closed__0));
v___x_3224_ = lean_box(0);
v___x_3225_ = l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(v_kinds_3222_, v___f_3223_, v___x_3224_);
lean_dec_ref(v_kinds_3222_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds___boxed(lean_object* v_env_3226_){
_start:
{
lean_object* v_res_3227_; 
v_res_3227_ = l_Lean_Parser_getSyntaxNodeKinds(v_env_3226_);
lean_dec_ref(v_env_3226_);
return v_res_3227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0(lean_object* v_00_u03c3_3228_, lean_object* v_00_u03b2_3229_, lean_object* v_map_3230_, lean_object* v_f_3231_, lean_object* v_init_3232_){
_start:
{
lean_object* v___x_3233_; 
v___x_3233_ = l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(v_map_3230_, v_f_3231_, v_init_3232_);
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___boxed(lean_object* v_00_u03c3_3234_, lean_object* v_00_u03b2_3235_, lean_object* v_map_3236_, lean_object* v_f_3237_, lean_object* v_init_3238_){
_start:
{
lean_object* v_res_3239_; 
v_res_3239_ = l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0(v_00_u03c3_3234_, v_00_u03b2_3235_, v_map_3236_, v_f_3237_, v_init_3238_);
lean_dec_ref(v_map_3236_);
return v_res_3239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___redArg(lean_object* v_map_3240_, lean_object* v_f_3241_, lean_object* v_init_3242_){
_start:
{
lean_object* v___x_3243_; 
v___x_3243_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3241_, v_map_3240_, v_init_3242_);
return v___x_3243_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___redArg___boxed(lean_object* v_map_3244_, lean_object* v_f_3245_, lean_object* v_init_3246_){
_start:
{
lean_object* v_res_3247_; 
v_res_3247_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___redArg(v_map_3244_, v_f_3245_, v_init_3246_);
lean_dec_ref(v_map_3244_);
return v_res_3247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0(lean_object* v_00_u03c3_3248_, lean_object* v_00_u03b2_3249_, lean_object* v_map_3250_, lean_object* v_f_3251_, lean_object* v_init_3252_){
_start:
{
lean_object* v___x_3253_; 
v___x_3253_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3251_, v_map_3250_, v_init_3252_);
return v___x_3253_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___boxed(lean_object* v_00_u03c3_3254_, lean_object* v_00_u03b2_3255_, lean_object* v_map_3256_, lean_object* v_f_3257_, lean_object* v_init_3258_){
_start:
{
lean_object* v_res_3259_; 
v_res_3259_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0(v_00_u03c3_3254_, v_00_u03b2_3255_, v_map_3256_, v_f_3257_, v_init_3258_);
lean_dec_ref(v_map_3256_);
return v_res_3259_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_3260_, lean_object* v_00_u03b1_3261_, lean_object* v_00_u03b2_3262_, lean_object* v_f_3263_, lean_object* v_x_3264_, lean_object* v_x_3265_){
_start:
{
lean_object* v___x_3266_; 
v___x_3266_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3263_, v_x_3264_, v_x_3265_);
return v___x_3266_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_3267_, lean_object* v_00_u03b1_3268_, lean_object* v_00_u03b2_3269_, lean_object* v_f_3270_, lean_object* v_x_3271_, lean_object* v_x_3272_){
_start:
{
lean_object* v_res_3273_; 
v_res_3273_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1(v_00_u03c3_3267_, v_00_u03b1_3268_, v_00_u03b2_3269_, v_f_3270_, v_x_3271_, v_x_3272_);
lean_dec_ref(v_x_3271_);
return v_res_3273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3274_, lean_object* v_00_u03b2_3275_, lean_object* v_00_u03c3_3276_, lean_object* v_f_3277_, lean_object* v_as_3278_, size_t v_i_3279_, size_t v_stop_3280_, lean_object* v_b_3281_){
_start:
{
lean_object* v___x_3282_; 
v___x_3282_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3277_, v_as_3278_, v_i_3279_, v_stop_3280_, v_b_3281_);
return v___x_3282_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3283_, lean_object* v_00_u03b2_3284_, lean_object* v_00_u03c3_3285_, lean_object* v_f_3286_, lean_object* v_as_3287_, lean_object* v_i_3288_, lean_object* v_stop_3289_, lean_object* v_b_3290_){
_start:
{
size_t v_i_boxed_3291_; size_t v_stop_boxed_3292_; lean_object* v_res_3293_; 
v_i_boxed_3291_ = lean_unbox_usize(v_i_3288_);
lean_dec(v_i_3288_);
v_stop_boxed_3292_ = lean_unbox_usize(v_stop_3289_);
lean_dec(v_stop_3289_);
v_res_3293_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3283_, v_00_u03b2_3284_, v_00_u03c3_3285_, v_f_3286_, v_as_3287_, v_i_boxed_3291_, v_stop_boxed_3292_, v_b_3290_);
lean_dec_ref(v_as_3287_);
return v_res_3293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_3294_, lean_object* v_00_u03b1_3295_, lean_object* v_00_u03b2_3296_, lean_object* v_f_3297_, lean_object* v_keys_3298_, lean_object* v_vals_3299_, lean_object* v_heq_3300_, lean_object* v_i_3301_, lean_object* v_acc_3302_){
_start:
{
lean_object* v___x_3303_; 
v___x_3303_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(v_f_3297_, v_keys_3298_, v_vals_3299_, v_i_3301_, v_acc_3302_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03c3_3304_, lean_object* v_00_u03b1_3305_, lean_object* v_00_u03b2_3306_, lean_object* v_f_3307_, lean_object* v_keys_3308_, lean_object* v_vals_3309_, lean_object* v_heq_3310_, lean_object* v_i_3311_, lean_object* v_acc_3312_){
_start:
{
lean_object* v_res_3313_; 
v_res_3313_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_3304_, v_00_u03b1_3305_, v_00_u03b2_3306_, v_f_3307_, v_keys_3308_, v_vals_3309_, v_heq_3310_, v_i_3311_, v_acc_3312_);
lean_dec_ref(v_vals_3309_);
lean_dec_ref(v_keys_3308_);
return v_res_3313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getTokenTable(lean_object* v_env_3314_){
_start:
{
lean_object* v___x_3315_; lean_object* v_ext_3316_; lean_object* v_toEnvExtension_3317_; lean_object* v_asyncMode_3318_; lean_object* v___x_3319_; uint8_t v___x_3320_; lean_object* v___x_3321_; lean_object* v_tokens_3322_; 
v___x_3315_ = l_Lean_Parser_parserExtension;
v_ext_3316_ = lean_ctor_get(v___x_3315_, 1);
v_toEnvExtension_3317_ = lean_ctor_get(v_ext_3316_, 0);
v_asyncMode_3318_ = lean_ctor_get(v_toEnvExtension_3317_, 2);
v___x_3319_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3320_ = 0;
v___x_3321_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3319_, v___x_3315_, v_env_3314_, v_asyncMode_3318_, v___x_3320_);
v_tokens_3322_ = lean_ctor_get(v___x_3321_, 0);
lean_inc_ref(v_tokens_3322_);
lean_dec(v___x_3321_);
return v_tokens_3322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getTokenTable___boxed(lean_object* v_env_3323_){
_start:
{
lean_object* v_res_3324_; 
v_res_3324_ = l_Lean_Parser_getTokenTable(v_env_3323_);
lean_dec_ref(v_env_3323_);
return v_res_3324_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__10(void){
_start:
{
lean_object* v___x_3349_; lean_object* v___x_3350_; 
v___x_3349_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__8));
v___x_3350_ = l_Lean_mkAtom(v___x_3349_);
return v___x_3350_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__11(void){
_start:
{
lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; 
v___x_3351_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__10, &l_Lean_Parser_mkInputContext___auto__1___closed__10_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__10);
v___x_3352_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3353_ = lean_array_push(v___x_3352_, v___x_3351_);
return v___x_3353_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__15(void){
_start:
{
lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; 
v___x_3364_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3365_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3366_ = lean_array_push(v___x_3365_, v___x_3364_);
return v___x_3366_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__16(void){
_start:
{
lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3367_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__15, &l_Lean_Parser_mkInputContext___auto__1___closed__15_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__15);
v___x_3368_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__13));
v___x_3369_ = lean_box(2);
v___x_3370_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3370_, 0, v___x_3369_);
lean_ctor_set(v___x_3370_, 1, v___x_3368_);
lean_ctor_set(v___x_3370_, 2, v___x_3367_);
return v___x_3370_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__17(void){
_start:
{
lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; 
v___x_3371_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__16, &l_Lean_Parser_mkInputContext___auto__1___closed__16_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__16);
v___x_3372_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__11, &l_Lean_Parser_mkInputContext___auto__1___closed__11_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__11);
v___x_3373_ = lean_array_push(v___x_3372_, v___x_3371_);
return v___x_3373_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__18(void){
_start:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; 
v___x_3374_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3375_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__17, &l_Lean_Parser_mkInputContext___auto__1___closed__17_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__17);
v___x_3376_ = lean_array_push(v___x_3375_, v___x_3374_);
return v___x_3376_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__19(void){
_start:
{
lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; 
v___x_3377_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3378_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__18, &l_Lean_Parser_mkInputContext___auto__1___closed__18_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__18);
v___x_3379_ = lean_array_push(v___x_3378_, v___x_3377_);
return v___x_3379_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__20(void){
_start:
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; 
v___x_3380_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3381_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__19, &l_Lean_Parser_mkInputContext___auto__1___closed__19_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__19);
v___x_3382_ = lean_array_push(v___x_3381_, v___x_3380_);
return v___x_3382_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__21(void){
_start:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3383_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3384_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__20, &l_Lean_Parser_mkInputContext___auto__1___closed__20_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__20);
v___x_3385_ = lean_array_push(v___x_3384_, v___x_3383_);
return v___x_3385_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__22(void){
_start:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3386_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__21, &l_Lean_Parser_mkInputContext___auto__1___closed__21_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__21);
v___x_3387_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__9));
v___x_3388_ = lean_box(2);
v___x_3389_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3389_, 0, v___x_3388_);
lean_ctor_set(v___x_3389_, 1, v___x_3387_);
lean_ctor_set(v___x_3389_, 2, v___x_3386_);
return v___x_3389_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__23(void){
_start:
{
lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; 
v___x_3390_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__22, &l_Lean_Parser_mkInputContext___auto__1___closed__22_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__22);
v___x_3391_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3392_ = lean_array_push(v___x_3391_, v___x_3390_);
return v___x_3392_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__24(void){
_start:
{
lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; 
v___x_3393_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__23, &l_Lean_Parser_mkInputContext___auto__1___closed__23_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__23);
v___x_3394_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__7));
v___x_3395_ = lean_box(2);
v___x_3396_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3396_, 0, v___x_3395_);
lean_ctor_set(v___x_3396_, 1, v___x_3394_);
lean_ctor_set(v___x_3396_, 2, v___x_3393_);
return v___x_3396_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__25(void){
_start:
{
lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; 
v___x_3397_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__24, &l_Lean_Parser_mkInputContext___auto__1___closed__24_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__24);
v___x_3398_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3399_ = lean_array_push(v___x_3398_, v___x_3397_);
return v___x_3399_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__26(void){
_start:
{
lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; 
v___x_3400_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__25, &l_Lean_Parser_mkInputContext___auto__1___closed__25_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__25);
v___x_3401_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__5));
v___x_3402_ = lean_box(2);
v___x_3403_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3403_, 0, v___x_3402_);
lean_ctor_set(v___x_3403_, 1, v___x_3401_);
lean_ctor_set(v___x_3403_, 2, v___x_3400_);
return v___x_3403_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__27(void){
_start:
{
lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; 
v___x_3404_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__26, &l_Lean_Parser_mkInputContext___auto__1___closed__26_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__26);
v___x_3405_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3406_ = lean_array_push(v___x_3405_, v___x_3404_);
return v___x_3406_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__28(void){
_start:
{
lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; 
v___x_3407_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__27, &l_Lean_Parser_mkInputContext___auto__1___closed__27_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__27);
v___x_3408_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__2));
v___x_3409_ = lean_box(2);
v___x_3410_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3410_, 0, v___x_3409_);
lean_ctor_set(v___x_3410_, 1, v___x_3408_);
lean_ctor_set(v___x_3410_, 2, v___x_3407_);
return v___x_3410_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1(void){
_start:
{
lean_object* v___x_3411_; 
v___x_3411_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__28, &l_Lean_Parser_mkInputContext___auto__1___closed__28_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__28);
return v___x_3411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object* v_input_3412_, lean_object* v_fileName_3413_, uint8_t v_normalizeLineEndings_3414_, lean_object* v_endPos_3415_){
_start:
{
lean_object* v_fst_3417_; lean_object* v_snd_3418_; lean_object* v_text_3424_; 
v_text_3424_ = l_Lean_FileMap_ofString(v_input_3412_);
if (v_normalizeLineEndings_3414_ == 0)
{
v_fst_3417_ = v_text_3424_;
v_snd_3418_ = v_endPos_3415_;
goto v___jp_3416_;
}
else
{
lean_object* v_source_3425_; lean_object* v_endPos_x27_3426_; lean_object* v___x_3427_; lean_object* v_text_3428_; lean_object* v___x_3429_; 
v_source_3425_ = lean_ctor_get(v_text_3424_, 0);
lean_inc_ref(v_source_3425_);
v_endPos_x27_3426_ = l_Lean_FileMap_toPosition(v_text_3424_, v_endPos_3415_);
lean_dec(v_endPos_3415_);
v___x_3427_ = l_String_crlfToLf(v_source_3425_);
lean_dec_ref(v_source_3425_);
v_text_3428_ = l_Lean_FileMap_ofString(v___x_3427_);
v___x_3429_ = l_Lean_FileMap_ofPosition(v_text_3428_, v_endPos_x27_3426_);
v_fst_3417_ = v_text_3428_;
v_snd_3418_ = v___x_3429_;
goto v___jp_3416_;
}
v___jp_3416_:
{
lean_object* v_source_3419_; lean_object* v___x_3420_; uint8_t v___x_3421_; 
v_source_3419_ = lean_ctor_get(v_fst_3417_, 0);
lean_inc_ref(v_source_3419_);
v___x_3420_ = lean_string_utf8_byte_size(v_source_3419_);
v___x_3421_ = lean_nat_dec_le(v_snd_3418_, v___x_3420_);
if (v___x_3421_ == 0)
{
lean_object* v___x_3422_; 
lean_dec(v_snd_3418_);
v___x_3422_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3422_, 0, v_source_3419_);
lean_ctor_set(v___x_3422_, 1, v_fileName_3413_);
lean_ctor_set(v___x_3422_, 2, v_fst_3417_);
lean_ctor_set(v___x_3422_, 3, v___x_3420_);
return v___x_3422_;
}
else
{
lean_object* v___x_3423_; 
v___x_3423_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3423_, 0, v_source_3419_);
lean_ctor_set(v___x_3423_, 1, v_fileName_3413_);
lean_ctor_set(v___x_3423_, 2, v_fst_3417_);
lean_ctor_set(v___x_3423_, 3, v_snd_3418_);
return v___x_3423_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___redArg___boxed(lean_object* v_input_3430_, lean_object* v_fileName_3431_, lean_object* v_normalizeLineEndings_3432_, lean_object* v_endPos_3433_){
_start:
{
uint8_t v_normalizeLineEndings_boxed_3434_; lean_object* v_res_3435_; 
v_normalizeLineEndings_boxed_3434_ = lean_unbox(v_normalizeLineEndings_3432_);
v_res_3435_ = l_Lean_Parser_mkInputContext___redArg(v_input_3430_, v_fileName_3431_, v_normalizeLineEndings_boxed_3434_, v_endPos_3433_);
return v_res_3435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext(lean_object* v_input_3436_, lean_object* v_fileName_3437_, uint8_t v_normalizeLineEndings_3438_, lean_object* v_endPos_3439_, lean_object* v_endPos__valid_3440_){
_start:
{
lean_object* v___x_3441_; 
v___x_3441_ = l_Lean_Parser_mkInputContext___redArg(v_input_3436_, v_fileName_3437_, v_normalizeLineEndings_3438_, v_endPos_3439_);
return v___x_3441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___boxed(lean_object* v_input_3442_, lean_object* v_fileName_3443_, lean_object* v_normalizeLineEndings_3444_, lean_object* v_endPos_3445_, lean_object* v_endPos__valid_3446_){
_start:
{
uint8_t v_normalizeLineEndings_boxed_3447_; lean_object* v_res_3448_; 
v_normalizeLineEndings_boxed_3447_ = lean_unbox(v_normalizeLineEndings_3444_);
v_res_3448_ = l_Lean_Parser_mkInputContext(v_input_3442_, v_fileName_3443_, v_normalizeLineEndings_boxed_3447_, v_endPos_3445_, v_endPos__valid_3446_);
return v_res_3448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserState(lean_object* v_input_3451_){
_start:
{
lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; 
v___x_3452_ = l_Lean_Parser_SyntaxStack_empty;
v___x_3453_ = lean_unsigned_to_nat(0u);
v___x_3454_ = l_Lean_Parser_initCacheForInput(v_input_3451_);
v___x_3455_ = lean_box(0);
v___x_3456_ = ((lean_object*)(l_Lean_Parser_mkParserState___closed__0));
v___x_3457_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3457_, 0, v___x_3452_);
lean_ctor_set(v___x_3457_, 1, v___x_3453_);
lean_ctor_set(v___x_3457_, 2, v___x_3453_);
lean_ctor_set(v___x_3457_, 3, v___x_3454_);
lean_ctor_set(v___x_3457_, 4, v___x_3455_);
lean_ctor_set(v___x_3457_, 5, v___x_3456_);
return v___x_3457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserState___boxed(lean_object* v_input_3458_){
_start:
{
lean_object* v_res_3459_; 
v_res_3459_ = l_Lean_Parser_mkParserState(v_input_3458_);
lean_dec_ref(v_input_3458_);
return v_res_3459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_runParserCategory(lean_object* v_env_3462_, lean_object* v_catName_3463_, lean_object* v_input_3464_, lean_object* v_fileName_3465_){
_start:
{
lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v_p_3468_; uint8_t v___x_3469_; lean_object* v___x_3470_; lean_object* v_ictx_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v_s_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; uint8_t v___x_3482_; 
v___x_3466_ = ((lean_object*)(l_Lean_Parser_runParserCategory___closed__0));
v___x_3467_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParserFnImpl), 3, 1);
lean_closure_set(v___x_3467_, 0, v_catName_3463_);
v_p_3468_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v_p_3468_, 0, v___x_3466_);
lean_closure_set(v_p_3468_, 1, v___x_3467_);
v___x_3469_ = 1;
v___x_3470_ = lean_string_utf8_byte_size(v_input_3464_);
lean_inc_ref(v_input_3464_);
v_ictx_3471_ = l_Lean_Parser_mkInputContext___redArg(v_input_3464_, v_fileName_3465_, v___x_3469_, v___x_3470_);
v___x_3472_ = l_Lean_Options_empty;
v___x_3473_ = lean_box(0);
v___x_3474_ = lean_box(0);
lean_inc_ref(v_env_3462_);
v___x_3475_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3475_, 0, v_env_3462_);
lean_ctor_set(v___x_3475_, 1, v___x_3472_);
lean_ctor_set(v___x_3475_, 2, v___x_3473_);
lean_ctor_set(v___x_3475_, 3, v___x_3474_);
v___x_3476_ = l_Lean_Parser_getTokenTable(v_env_3462_);
lean_dec_ref(v_env_3462_);
v___x_3477_ = l_Lean_Parser_mkParserState(v_input_3464_);
lean_dec_ref(v_input_3464_);
lean_inc_ref(v_ictx_3471_);
v_s_3478_ = l_Lean_Parser_ParserFn_run(v_p_3468_, v_ictx_3471_, v___x_3475_, v___x_3476_, v___x_3477_);
lean_inc_ref(v_s_3478_);
v___x_3479_ = l_Lean_Parser_ParserState_allErrors(v_s_3478_);
v___x_3480_ = lean_array_get_size(v___x_3479_);
lean_dec_ref(v___x_3479_);
v___x_3481_ = lean_unsigned_to_nat(0u);
v___x_3482_ = lean_nat_dec_eq(v___x_3480_, v___x_3481_);
if (v___x_3482_ == 0)
{
lean_object* v___x_3483_; uint8_t v_tag_3484_; 
v___x_3483_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_3471_, v_s_3478_);
v_tag_3484_ = 0;
struct lean_results_1 _res = {v___x_3483_, v_tag_3484_};
return _res;
}
else
{
lean_object* v_stxStack_3485_; lean_object* v_pos_3486_; uint8_t v___x_3487_; 
v_stxStack_3485_ = lean_ctor_get(v_s_3478_, 0);
v_pos_3486_ = lean_ctor_get(v_s_3478_, 2);
v___x_3487_ = l_Lean_Parser_InputContext_atEnd(v_ictx_3471_, v_pos_3486_);
if (v___x_3487_ == 0)
{
lean_object* v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; uint8_t v_tag_3491_; 
v___x_3488_ = ((lean_object*)(l_Lean_Parser_runParserCategory___closed__1));
v___x_3489_ = l_Lean_Parser_ParserState_mkError(v_s_3478_, v___x_3488_);
v___x_3490_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_3471_, v___x_3489_);
v_tag_3491_ = 0;
struct lean_results_1 _res = {v___x_3490_, v_tag_3491_};
return _res;
}
else
{
lean_object* v___x_3492_; uint8_t v_tag_3493_; 
lean_inc_ref(v_stxStack_3485_);
lean_dec_ref(v_s_3478_);
lean_dec_ref(v_ictx_3471_);
v___x_3492_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3485_);
lean_dec_ref(v_stxStack_3485_);
v_tag_3493_ = 1;
struct lean_results_1 _res = {v___x_3492_, v_tag_3493_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_runParserCategory___boxed(lean_object* v_env_3494_, lean_object* v_catName_3495_, lean_object* v_input_3496_, lean_object* v_fileName_3497_){
_start:
{
lean_object* v_res_3498_; 
{
struct lean_results_1 _res = l_Lean_Parser_runParserCategory(v_env_3494_, v_catName_3495_, v_input_3496_, v_fileName_3497_);
v_res_3498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3498_, 0, _res.v0);
}
return v_res_3498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_declareBuiltinParser(lean_object* v_addFnName_3499_, lean_object* v_catName_3500_, lean_object* v_declName_3501_, lean_object* v_prio_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_){
_start:
{
lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v_val_3518_; 
v___x_3506_ = lean_box(0);
v___x_3507_ = l_Lean_mkConst(v_addFnName_3499_, v___x_3506_);
v___x_3508_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_catName_3500_);
lean_inc_n(v_declName_3501_, 2);
v___x_3509_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_declName_3501_);
v___x_3510_ = l_Lean_mkConst(v_declName_3501_, v___x_3506_);
v___x_3511_ = l_Lean_mkRawNatLit(v_prio_3502_);
v___x_3512_ = lean_unsigned_to_nat(4u);
v___x_3513_ = lean_mk_empty_array_with_capacity(v___x_3512_);
v___x_3514_ = lean_array_push(v___x_3513_, v___x_3508_);
v___x_3515_ = lean_array_push(v___x_3514_, v___x_3509_);
v___x_3516_ = lean_array_push(v___x_3515_, v___x_3510_);
v___x_3517_ = lean_array_push(v___x_3516_, v___x_3511_);
v_val_3518_ = l_Lean_mkAppN(v___x_3507_, v___x_3517_);
lean_dec_ref(v___x_3517_);
return l_Lean_declareBuiltin(v_declName_3501_, v_val_3518_, v_a_3503_, v_a_3504_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareBuiltinParser___boxed(lean_object* v_addFnName_3521_, lean_object* v_catName_3522_, lean_object* v_declName_3523_, lean_object* v_prio_3524_, lean_object* v_a_3525_, lean_object* v_a_3526_, lean_object* v_a_3527_){
_start:
{
lean_object* v_res_3528_; 
{
struct lean_results_1 _res = l_Lean_Parser_declareBuiltinParser(v_addFnName_3521_, v_catName_3522_, v_declName_3523_, v_prio_3524_, v_a_3525_, v_a_3526_);
v_res_3528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3528_, 0, _res.v0);
}
lean_dec(v_a_3526_);
lean_dec_ref(v_a_3525_);
return v_res_3528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_declareLeadingBuiltinParser(lean_object* v_catName_3534_, lean_object* v_declName_3535_, lean_object* v_prio_3536_, lean_object* v_a_3537_, lean_object* v_a_3538_){
_start:
{
lean_object* v___x_3540_; 
v___x_3540_ = ((lean_object*)(l_Lean_Parser_declareLeadingBuiltinParser___closed__1));
return l_Lean_Parser_declareBuiltinParser(v___x_3540_, v_catName_3534_, v_declName_3535_, v_prio_3536_, v_a_3537_, v_a_3538_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareLeadingBuiltinParser___boxed(lean_object* v_catName_3543_, lean_object* v_declName_3544_, lean_object* v_prio_3545_, lean_object* v_a_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_){
_start:
{
lean_object* v_res_3549_; 
{
struct lean_results_1 _res = l_Lean_Parser_declareLeadingBuiltinParser(v_catName_3543_, v_declName_3544_, v_prio_3545_, v_a_3546_, v_a_3547_);
v_res_3549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3549_, 0, _res.v0);
}
lean_dec(v_a_3547_);
lean_dec_ref(v_a_3546_);
return v_res_3549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_declareTrailingBuiltinParser(lean_object* v_catName_3555_, lean_object* v_declName_3556_, lean_object* v_prio_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_){
_start:
{
lean_object* v___x_3561_; 
v___x_3561_ = ((lean_object*)(l_Lean_Parser_declareTrailingBuiltinParser___closed__1));
return l_Lean_Parser_declareBuiltinParser(v___x_3561_, v_catName_3555_, v_declName_3556_, v_prio_3557_, v_a_3558_, v_a_3559_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareTrailingBuiltinParser___boxed(lean_object* v_catName_3564_, lean_object* v_declName_3565_, lean_object* v_prio_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_){
_start:
{
lean_object* v_res_3570_; 
{
struct lean_results_1 _res = l_Lean_Parser_declareTrailingBuiltinParser(v_catName_3564_, v_declName_3565_, v_prio_3566_, v_a_3567_, v_a_3568_);
v_res_3570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3570_, 0, _res.v0);
}
lean_dec(v_a_3568_);
lean_dec_ref(v_a_3567_);
return v_res_3570_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_getParserPriority(lean_object* v_args_3577_){
_start:
{
lean_object* v___x_3578_; lean_object* v___x_3579_; uint8_t v___x_3580_; 
v___x_3578_ = l_Lean_Syntax_getNumArgs(v_args_3577_);
v___x_3579_ = lean_unsigned_to_nat(0u);
v___x_3580_ = lean_nat_dec_eq(v___x_3578_, v___x_3579_);
if (v___x_3580_ == 0)
{
lean_object* v___x_3581_; uint8_t v___x_3582_; 
v___x_3581_ = lean_unsigned_to_nat(1u);
v___x_3582_ = lean_nat_dec_eq(v___x_3578_, v___x_3581_);
lean_dec(v___x_3578_);
if (v___x_3582_ == 0)
{
lean_object* v___x_3583_; 
v___x_3583_ = ((lean_object*)(l_Lean_Parser_getParserPriority___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3583_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3583_);
lean_dec_ref(v___x_3583_);
return _res;
}
else
{
lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3584_ = l_Lean_Syntax_getArg(v_args_3577_, v___x_3579_);
v___x_3585_ = l_Lean_Syntax_isNatLit_x3f(v___x_3584_);
if (!lean_is_scalar(v___x_3585_))
{
lean_object* v_val_3594_; uint8_t v_tag_3595_; 
lean_dec(v___x_3584_);
v_val_3594_ = lean_ctor_get(v___x_3585_, 0);
lean_inc(v_val_3594_);
lean_dec_ref_known(v___x_3585_, 1);
v_tag_3595_ = 1;
struct lean_results_1 _res = {v_val_3594_, v_tag_3595_};
return _res;
}
else
{
lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; uint8_t v_tag_3593_; 
v___x_3586_ = ((lean_object*)(l_Lean_Parser_getParserPriority___closed__2));
v___x_3587_ = l_Lean_Syntax_formatStx(v___x_3584_, v___x_3585_, v___x_3580_);
v___x_3588_ = l_Std_Format_defWidth;
v___x_3589_ = l_Std_Format_pretty(v___x_3587_, v___x_3588_, v___x_3579_, v___x_3579_);
v___x_3590_ = lean_string_append(v___x_3586_, v___x_3589_);
lean_dec_ref(v___x_3589_);
v___x_3591_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1));
v___x_3592_ = lean_string_append(v___x_3590_, v___x_3591_);
v_tag_3593_ = 0;
struct lean_results_1 _res = {v___x_3592_, v_tag_3593_};
return _res;
}
}
}
else
{
lean_object* v___x_3596_; 
lean_dec(v___x_3578_);
v___x_3596_ = ((lean_object*)(l_Lean_Parser_getParserPriority___closed__3));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3596_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3596_);
lean_dec_ref(v___x_3596_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserPriority___boxed(lean_object* v_args_3597_){
_start:
{
lean_object* v_res_3598_; 
{
struct lean_results_1 _res = l_Lean_Parser_getParserPriority(v_args_3597_);
v_res_3598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3598_, 0, _res.v0);
}
lean_dec(v_args_3597_);
return v_res_3598_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_3600_; lean_object* v___x_3601_; 
v___x_3600_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__0));
v___x_3601_ = l_Lean_stringToMessageData(v___x_3600_);
return v___x_3601_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_3603_; lean_object* v___x_3604_; 
v___x_3603_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__2));
v___x_3604_ = l_Lean_stringToMessageData(v___x_3603_);
return v___x_3604_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_3605_; lean_object* v___x_3606_; 
v___x_3605_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1));
v___x_3606_ = l_Lean_stringToMessageData(v___x_3605_);
return v___x_3606_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(lean_object* v_name_3610_, uint8_t v_kind_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_){
_start:
{
lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___y_3621_; 
v___x_3615_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1);
v___x_3616_ = l_Lean_MessageData_ofName(v_name_3610_);
v___x_3617_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3617_, 0, v___x_3615_);
lean_ctor_set(v___x_3617_, 1, v___x_3616_);
v___x_3618_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3);
v___x_3619_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3619_, 0, v___x_3617_);
lean_ctor_set(v___x_3619_, 1, v___x_3618_);
switch(v_kind_3611_)
{
case 0:
{
lean_object* v___x_3629_; 
v___x_3629_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__5));
v___y_3621_ = v___x_3629_;
goto v___jp_3620_;
}
case 1:
{
lean_object* v___x_3630_; 
v___x_3630_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__6));
v___y_3621_ = v___x_3630_;
goto v___jp_3620_;
}
case 2:
{
lean_object* v___x_3631_; 
v___x_3631_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__7));
v___y_3621_ = v___x_3631_;
goto v___jp_3620_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3620_:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; 
lean_inc_ref(v___y_3621_);
v___x_3622_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3622_, 0, v___y_3621_);
v___x_3623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3623_, 0, v___x_3622_);
v___x_3624_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3624_, 0, v___x_3619_);
lean_ctor_set(v___x_3624_, 1, v___x_3623_);
v___x_3625_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4);
v___x_3626_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3626_, 0, v___x_3624_);
lean_ctor_set(v___x_3626_, 1, v___x_3625_);
return l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_3626_, v___y_3612_, v___y_3613_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___boxed(lean_object* v_name_3632_, lean_object* v_kind_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_){
_start:
{
uint8_t v_kind_boxed_3637_; lean_object* v_res_3638_; 
v_kind_boxed_3637_ = lean_unbox(v_kind_3633_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(v_name_3632_, v_kind_boxed_3637_, v___y_3634_, v___y_3635_);
v_res_3638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3638_, 0, _res.v0);
}
lean_dec(v___y_3635_);
lean_dec_ref(v___y_3634_);
return v_res_3638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_ref_3639_, lean_object* v_msg_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_){
_start:
{
lean_object* v_toCold_3644_; lean_object* v_currRecDepth_3645_; lean_object* v_ref_3646_; uint16_t v_optionFlags_3647_; uint8_t v_suppressElabErrors_3648_; uint8_t v_checkDeprecated_3649_; uint8_t v_isRecordingDeps_3650_; lean_object* v_ref_3651_; lean_object* v___x_3652_; lean_object* v___y_3653_; uint8_t v___y_3654_; 
v_toCold_3644_ = lean_ctor_get(v___y_3641_, 0);
v_currRecDepth_3645_ = lean_ctor_get(v___y_3641_, 1);
v_ref_3646_ = lean_ctor_get(v___y_3641_, 2);
v_optionFlags_3647_ = lean_ctor_get_uint16(v___y_3641_, sizeof(void*)*3);
v_suppressElabErrors_3648_ = lean_ctor_get_uint8(v___y_3641_, sizeof(void*)*3 + 2);
v_checkDeprecated_3649_ = lean_ctor_get_uint8(v___y_3641_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3650_ = lean_ctor_get_uint8(v___y_3641_, sizeof(void*)*3 + 4);
v_ref_3651_ = l_Lean_replaceRef(v_ref_3639_, v_ref_3646_);
lean_inc(v_currRecDepth_3645_);
lean_inc_ref(v_toCold_3644_);
v___x_3652_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3652_, 0, v_toCold_3644_);
lean_ctor_set(v___x_3652_, 1, v_currRecDepth_3645_);
lean_ctor_set(v___x_3652_, 2, v_ref_3651_);
lean_ctor_set_uint16(v___x_3652_, sizeof(void*)*3, v_optionFlags_3647_);
lean_ctor_set_uint8(v___x_3652_, sizeof(void*)*3 + 2, v_suppressElabErrors_3648_);
lean_ctor_set_uint8(v___x_3652_, sizeof(void*)*3 + 3, v_checkDeprecated_3649_);
lean_ctor_set_uint8(v___x_3652_, sizeof(void*)*3 + 4, v_isRecordingDeps_3650_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v_msg_3640_, v___x_3652_, v___y_3642_);
v___y_3653_ = _res.v0;
v___y_3654_ = _res.v1;
}
lean_dec_ref_known(v___x_3652_, 3);
struct lean_results_1 _res = {v___y_3653_, v___y_3654_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_ref_3655_, lean_object* v_msg_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_){
_start:
{
lean_object* v_res_3660_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_3655_, v_msg_3656_, v___y_3657_, v___y_3658_);
v_res_3660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3660_, 0, _res.v0);
}
lean_dec(v___y_3658_);
lean_dec_ref(v___y_3657_);
lean_dec(v_ref_3655_);
return v_res_3660_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3662_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0));
v___x_3663_ = l_Lean_stringToMessageData(v___x_3662_);
return v___x_3663_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_3665_; lean_object* v___x_3666_; 
v___x_3665_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2));
v___x_3666_ = l_Lean_stringToMessageData(v___x_3665_);
return v___x_3666_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_3668_; lean_object* v___x_3669_; 
v___x_3668_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4));
v___x_3669_ = l_Lean_stringToMessageData(v___x_3668_);
return v___x_3669_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3671_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_3672_ = l_Lean_stringToMessageData(v___x_3671_);
return v___x_3672_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_3674_; lean_object* v___x_3675_; 
v___x_3674_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_3675_ = l_Lean_stringToMessageData(v___x_3674_);
return v___x_3675_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_3677_; lean_object* v___x_3678_; 
v___x_3677_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_3678_ = l_Lean_stringToMessageData(v___x_3677_);
return v___x_3678_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_3680_; lean_object* v___x_3681_; 
v___x_3680_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_3681_ = l_Lean_stringToMessageData(v___x_3680_);
return v___x_3681_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_3683_; lean_object* v___x_3684_; 
v___x_3683_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_3684_ = l_Lean_stringToMessageData(v___x_3683_);
return v___x_3684_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___x_3686_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_3687_ = l_Lean_stringToMessageData(v___x_3686_);
return v___x_3687_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_3689_; lean_object* v___x_3690_; 
v___x_3689_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_3690_ = l_Lean_stringToMessageData(v___x_3689_);
return v___x_3690_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_3692_; lean_object* v___x_3693_; 
v___x_3692_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_3693_ = l_Lean_stringToMessageData(v___x_3692_);
return v___x_3693_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_3694_, lean_object* v_declHint_3695_, lean_object* v___y_3696_){
_start:
{
lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v_env_3700_; uint8_t v___x_3701_; 
v___x_3698_ = lean_box(0);
v___x_3699_ = lean_st_ref_get(v___y_3696_);
v_env_3700_ = lean_ctor_get(v___x_3699_, 0);
lean_inc_ref(v_env_3700_);
lean_dec(v___x_3699_);
v___x_3701_ = l_Lean_Name_isAnonymous(v_declHint_3695_);
if (v___x_3701_ == 0)
{
uint8_t v_isExporting_3702_; 
v_isExporting_3702_ = lean_ctor_get_uint8(v_env_3700_, sizeof(void*)*13);
if (v_isExporting_3702_ == 0)
{
uint8_t v_tag_3703_; 
lean_dec_ref(v_env_3700_);
lean_dec(v_declHint_3695_);
v_tag_3703_ = 0;
struct lean_results_1 _res = {v_msg_3694_, v_tag_3703_};
return _res;
}
else
{
lean_object* v___x_3704_; uint8_t v___x_3705_; 
lean_inc_ref(v_env_3700_);
v___x_3704_ = l_Lean_Environment_setExporting(v_env_3700_, v___x_3701_);
v___x_3705_ = l_Lean_Environment_contains(v___x_3704_, v_declHint_3695_, v_isExporting_3702_);
if (v___x_3705_ == 0)
{
uint8_t v_tag_3706_; 
lean_dec_ref(v___x_3704_);
lean_dec_ref(v_env_3700_);
lean_dec(v_declHint_3695_);
v_tag_3706_ = 0;
struct lean_results_1 _res = {v_msg_3694_, v_tag_3706_};
return _res;
}
else
{
lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v_c_3712_; lean_object* v___x_3713_; 
v___x_3707_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_3708_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_3709_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3704_);
v___x_3710_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3710_, 0, v___x_3704_);
lean_ctor_set(v___x_3710_, 1, v___x_3707_);
lean_ctor_set(v___x_3710_, 2, v___x_3708_);
lean_ctor_set(v___x_3710_, 3, v___x_3709_);
lean_inc(v_declHint_3695_);
v___x_3711_ = l_Lean_MessageData_ofConstName(v_declHint_3695_, v___x_3701_);
v_c_3712_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_3712_, 0, v___x_3710_);
lean_ctor_set(v_c_3712_, 1, v___x_3711_);
v___x_3713_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3704_, v_declHint_3695_);
lean_dec_ref(v___x_3704_);
if (!lean_is_scalar(v___x_3713_))
{
lean_object* v_val_3721_; lean_object* v___x_3722_; lean_object* v_modules_3723_; lean_object* v_moduleNames_3724_; lean_object* v_mod_3725_; uint8_t v___x_3738_; 
v_val_3721_ = lean_ctor_get(v___x_3713_, 0);
lean_inc(v_val_3721_);
lean_dec_ref_known(v___x_3713_, 1);
v___x_3722_ = l_Lean_Environment_header(v_env_3700_);
lean_dec_ref(v_env_3700_);
v_modules_3723_ = lean_ctor_get(v___x_3722_, 3);
lean_inc_ref(v_modules_3723_);
v_moduleNames_3724_ = lean_ctor_get(v___x_3722_, 4);
lean_inc_ref(v_moduleNames_3724_);
lean_dec_ref(v___x_3722_);
v_mod_3725_ = lean_array_get(v___x_3698_, v_moduleNames_3724_, v_val_3721_);
lean_dec_ref(v_moduleNames_3724_);
v___x_3738_ = l_Lean_isPrivateName(v_declHint_3695_);
lean_dec(v_declHint_3695_);
if (v___x_3738_ == 0)
{
lean_object* v___x_3739_; uint8_t v___x_3740_; 
v___x_3739_ = lean_array_get_size(v_modules_3723_);
v___x_3740_ = lean_nat_dec_lt(v_val_3721_, v___x_3739_);
if (v___x_3740_ == 0)
{
lean_dec_ref(v_modules_3723_);
lean_dec(v_val_3721_);
goto v___jp_3726_;
}
else
{
lean_object* v___x_3741_; lean_object* v_toImport_3742_; uint8_t v_isExported_3743_; 
v___x_3741_ = lean_array_fget(v_modules_3723_, v_val_3721_);
lean_dec(v_val_3721_);
lean_dec_ref(v_modules_3723_);
v_toImport_3742_ = lean_ctor_get(v___x_3741_, 0);
lean_inc_ref(v_toImport_3742_);
lean_dec(v___x_3741_);
v_isExported_3743_ = lean_ctor_get_uint8(v_toImport_3742_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3742_);
if (v_isExported_3743_ == 0)
{
goto v___jp_3726_;
}
else
{
lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; uint8_t v_tag_3757_; 
v___x_3744_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_3745_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3745_, 0, v___x_3744_);
lean_ctor_set(v___x_3745_, 1, v_c_3712_);
v___x_3746_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_3747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3747_, 0, v___x_3745_);
lean_ctor_set(v___x_3747_, 1, v___x_3746_);
v___x_3748_ = l_Lean_MessageData_ofName(v_mod_3725_);
lean_inc_ref(v___x_3748_);
v___x_3749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3749_, 0, v___x_3747_);
lean_ctor_set(v___x_3749_, 1, v___x_3748_);
v___x_3750_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_3751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3751_, 0, v___x_3749_);
lean_ctor_set(v___x_3751_, 1, v___x_3750_);
v___x_3752_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3752_, 0, v___x_3751_);
lean_ctor_set(v___x_3752_, 1, v___x_3748_);
v___x_3753_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_3754_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3754_, 0, v___x_3752_);
lean_ctor_set(v___x_3754_, 1, v___x_3753_);
v___x_3755_ = l_Lean_MessageData_note(v___x_3754_);
v___x_3756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3756_, 0, v_msg_3694_);
lean_ctor_set(v___x_3756_, 1, v___x_3755_);
v_tag_3757_ = 0;
struct lean_results_1 _res = {v___x_3756_, v_tag_3757_};
return _res;
}
}
}
else
{
lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; uint8_t v_tag_3768_; 
lean_dec_ref(v_modules_3723_);
lean_dec(v_val_3721_);
v___x_3758_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_3759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3759_, 0, v___x_3758_);
lean_ctor_set(v___x_3759_, 1, v_c_3712_);
v___x_3760_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_3761_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3761_, 0, v___x_3759_);
lean_ctor_set(v___x_3761_, 1, v___x_3760_);
v___x_3762_ = l_Lean_MessageData_ofName(v_mod_3725_);
v___x_3763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3763_, 0, v___x_3761_);
lean_ctor_set(v___x_3763_, 1, v___x_3762_);
v___x_3764_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_3765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3765_, 0, v___x_3763_);
lean_ctor_set(v___x_3765_, 1, v___x_3764_);
v___x_3766_ = l_Lean_MessageData_note(v___x_3765_);
v___x_3767_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3767_, 0, v_msg_3694_);
lean_ctor_set(v___x_3767_, 1, v___x_3766_);
v_tag_3768_ = 0;
struct lean_results_1 _res = {v___x_3767_, v_tag_3768_};
return _res;
}
v___jp_3726_:
{
lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; uint8_t v_tag_3737_; 
v___x_3727_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_3728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3728_, 0, v___x_3727_);
lean_ctor_set(v___x_3728_, 1, v_c_3712_);
v___x_3729_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_3730_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3730_, 0, v___x_3728_);
lean_ctor_set(v___x_3730_, 1, v___x_3729_);
v___x_3731_ = l_Lean_MessageData_ofName(v_mod_3725_);
v___x_3732_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3732_, 0, v___x_3730_);
lean_ctor_set(v___x_3732_, 1, v___x_3731_);
v___x_3733_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_3734_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3734_, 0, v___x_3732_);
lean_ctor_set(v___x_3734_, 1, v___x_3733_);
v___x_3735_ = l_Lean_MessageData_note(v___x_3734_);
v___x_3736_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3736_, 0, v_msg_3694_);
lean_ctor_set(v___x_3736_, 1, v___x_3735_);
v_tag_3737_ = 0;
struct lean_results_1 _res = {v___x_3736_, v_tag_3737_};
return _res;
}
}
else
{
lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; uint8_t v_tag_3720_; 
lean_dec_ref(v_env_3700_);
lean_dec(v_declHint_3695_);
v___x_3714_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_3715_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3715_, 0, v___x_3714_);
lean_ctor_set(v___x_3715_, 1, v_c_3712_);
v___x_3716_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_3717_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3717_, 0, v___x_3715_);
lean_ctor_set(v___x_3717_, 1, v___x_3716_);
v___x_3718_ = l_Lean_MessageData_note(v___x_3717_);
v___x_3719_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3719_, 0, v_msg_3694_);
lean_ctor_set(v___x_3719_, 1, v___x_3718_);
v_tag_3720_ = 0;
struct lean_results_1 _res = {v___x_3719_, v_tag_3720_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3769_; 
lean_dec_ref(v_env_3700_);
lean_dec(v_declHint_3695_);
v_tag_3769_ = 0;
struct lean_results_1 _res = {v_msg_3694_, v_tag_3769_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_3770_, lean_object* v_declHint_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_){
_start:
{
lean_object* v_res_3774_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_3770_, v_declHint_3771_, v___y_3772_);
v_res_3774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3774_, 0, _res.v0);
}
lean_dec(v___y_3772_);
return v_res_3774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_msg_3775_, lean_object* v_declHint_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_){
_start:
{
lean_object* v___y_3780_; uint8_t v___y_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; uint8_t v_tag_3784_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_3775_, v_declHint_3776_, v___y_3778_);
v___y_3780_ = _res.v0;
v___y_3781_ = _res.v1;
}
v___x_3782_ = l_Lean_unknownIdentifierMessageTag;
v___x_3783_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3783_, 0, v___x_3782_);
lean_ctor_set(v___x_3783_, 1, v___y_3780_);
v_tag_3784_ = 0;
struct lean_results_1 _res = {v___x_3783_, v_tag_3784_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_msg_3785_, lean_object* v_declHint_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_){
_start:
{
lean_object* v_res_3790_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_3785_, v_declHint_3786_, v___y_3787_, v___y_3788_);
v_res_3790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3790_, 0, _res.v0);
}
lean_dec(v___y_3788_);
lean_dec_ref(v___y_3787_);
return v_res_3790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_ref_3791_, lean_object* v_msg_3792_, lean_object* v_declHint_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_){
_start:
{
lean_object* v___y_3797_; uint8_t v___y_3798_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_3792_, v_declHint_3793_, v___y_3794_, v___y_3795_);
v___y_3797_ = _res.v0;
v___y_3798_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_3791_, v___y_3797_, v___y_3794_, v___y_3795_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_ref_3801_, lean_object* v_msg_3802_, lean_object* v_declHint_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_){
_start:
{
lean_object* v_res_3807_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_3801_, v_msg_3802_, v_declHint_3803_, v___y_3804_, v___y_3805_);
v_res_3807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3807_, 0, _res.v0);
}
lean_dec(v___y_3805_);
lean_dec_ref(v___y_3804_);
lean_dec(v_ref_3801_);
return v_res_3807_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3808_; lean_object* v___x_3809_; 
v___x_3808_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__2));
v___x_3809_ = l_Lean_stringToMessageData(v___x_3808_);
return v___x_3809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_3810_, lean_object* v_constName_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_){
_start:
{
lean_object* v___x_3815_; uint8_t v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; 
v___x_3815_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_3816_ = 0;
lean_inc(v_constName_3811_);
v___x_3817_ = l_Lean_MessageData_ofConstName(v_constName_3811_, v___x_3816_);
v___x_3818_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3818_, 0, v___x_3815_);
lean_ctor_set(v___x_3818_, 1, v___x_3817_);
v___x_3819_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4);
v___x_3820_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3820_, 0, v___x_3818_);
lean_ctor_set(v___x_3820_, 1, v___x_3819_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_3810_, v___x_3820_, v_constName_3811_, v___y_3812_, v___y_3813_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_3823_, lean_object* v_constName_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_){
_start:
{
lean_object* v_res_3828_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(v_ref_3823_, v_constName_3824_, v___y_3825_, v___y_3826_);
v_res_3828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3828_, 0, _res.v0);
}
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3825_);
lean_dec(v_ref_3823_);
return v_res_3828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(lean_object* v_constName_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_){
_start:
{
lean_object* v_ref_3833_; 
v_ref_3833_ = lean_ctor_get(v___y_3830_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(v_ref_3833_, v_constName_3829_, v___y_3830_, v___y_3831_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg___boxed(lean_object* v_constName_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_){
_start:
{
lean_object* v_res_3840_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(v_constName_3836_, v___y_3837_, v___y_3838_);
v_res_3840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3840_, 0, _res.v0);
}
lean_dec(v___y_3838_);
lean_dec_ref(v___y_3837_);
return v_res_3840_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0(lean_object* v_constName_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_){
_start:
{
lean_object* v___x_3845_; lean_object* v_env_3846_; uint8_t v___x_3847_; lean_object* v___x_3848_; 
v___x_3845_ = lean_st_ref_get(v___y_3843_);
v_env_3846_ = lean_ctor_get(v___x_3845_, 0);
lean_inc_ref(v_env_3846_);
lean_dec(v___x_3845_);
v___x_3847_ = 0;
v___x_3848_ = l_Lean_Environment_find_x3f(v_env_3846_, v_constName_3841_, v___x_3847_);
lean_dec_ref(v_env_3846_);
if (!lean_is_scalar(v___x_3848_))
{
lean_object* v_val_3851_; uint8_t v_tag_3852_; 
lean_dec(v_constName_3841_);
v_val_3851_ = lean_ctor_get(v___x_3848_, 0);
lean_inc(v_val_3851_);
lean_dec_ref_known(v___x_3848_, 1);
v_tag_3852_ = 0;
struct lean_results_1 _res = {v_val_3851_, v_tag_3852_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(v_constName_3841_, v___y_3842_, v___y_3843_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0___boxed(lean_object* v_constName_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_){
_start:
{
lean_object* v_res_3857_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0(v_constName_3853_, v___y_3854_, v___y_3855_);
v_res_3857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3857_, 0, _res.v0);
}
lean_dec(v___y_3855_);
lean_dec_ref(v___y_3854_);
return v_res_3857_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1(void){
_start:
{
lean_object* v___x_3859_; lean_object* v___x_3860_; 
v___x_3859_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__0));
v___x_3860_ = l_Lean_stringToMessageData(v___x_3859_);
return v___x_3860_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3(void){
_start:
{
lean_object* v___x_3862_; lean_object* v___x_3863_; 
v___x_3862_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__2));
v___x_3863_ = l_Lean_stringToMessageData(v___x_3862_);
return v___x_3863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add(lean_object* v_attrName_3864_, lean_object* v_catName_3865_, lean_object* v_declName_3866_, lean_object* v_stx_3867_, uint8_t v_kind_3868_, lean_object* v_a_3869_, lean_object* v_a_3870_){
_start:
{
lean_object* v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3895_; uint8_t v___y_3896_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getPrio(v_stx_3867_, v_a_3869_, v_a_3870_);
v___y_3895_ = _res.v0;
v___y_3896_ = _res.v1;
}
if (v___y_3896_ == 0)
{
lean_object* v___y_3898_; lean_object* v___y_3899_; uint8_t v___x_3922_; uint8_t v___x_3923_; 
v___x_3922_ = 0;
v___x_3923_ = l_Lean_instBEqAttributeKind_beq(v_kind_3868_, v___x_3922_);
if (v___x_3923_ == 0)
{
lean_dec(v___y_3895_);
lean_dec(v_declName_3866_);
lean_dec(v_catName_3865_);
return l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(v_attrName_3864_, v_kind_3868_, v_a_3869_, v_a_3870_);
}
else
{
lean_dec(v_attrName_3864_);
v___y_3898_ = v_a_3869_;
v___y_3899_ = v_a_3870_;
goto v___jp_3897_;
}
v___jp_3897_:
{
lean_object* v___y_3900_; uint8_t v___y_3901_; 
lean_inc(v_declName_3866_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0(v_declName_3866_, v___y_3898_, v___y_3899_);
v___y_3900_ = _res.v0;
v___y_3901_ = _res.v1;
}
if (v___y_3901_ == 0)
{
lean_object* v___x_3902_; 
v___x_3902_ = l_Lean_ConstantInfo_type(v___y_3900_);
if (lean_ptr_tag(v___x_3902_) == 4)
{
lean_object* v_declName_3903_; 
v_declName_3903_ = lean_ctor_get(v___x_3902_, 0);
lean_inc(v_declName_3903_);
lean_dec_ref_known(v___x_3902_, 2);
if (lean_obj_tag(v_declName_3903_) == 1)
{
lean_object* v_pre_3904_; 
v_pre_3904_ = lean_ctor_get(v_declName_3903_, 0);
lean_inc(v_pre_3904_);
if (lean_obj_tag(v_pre_3904_) == 1)
{
lean_object* v_pre_3905_; 
v_pre_3905_ = lean_ctor_get(v_pre_3904_, 0);
lean_inc(v_pre_3905_);
if (lean_obj_tag(v_pre_3905_) == 1)
{
lean_object* v_pre_3906_; 
v_pre_3906_ = lean_ctor_get(v_pre_3905_, 0);
if (lean_obj_tag(v_pre_3906_) == 0)
{
lean_object* v_str_3907_; lean_object* v_str_3908_; lean_object* v_str_3909_; lean_object* v___x_3910_; uint8_t v___x_3911_; 
v_str_3907_ = lean_ctor_get(v_declName_3903_, 1);
lean_inc_ref(v_str_3907_);
lean_dec_ref_known(v_declName_3903_, 2);
v_str_3908_ = lean_ctor_get(v_pre_3904_, 1);
lean_inc_ref(v_str_3908_);
lean_dec_ref_known(v_pre_3904_, 2);
v_str_3909_ = lean_ctor_get(v_pre_3905_, 1);
lean_inc_ref(v_str_3909_);
lean_dec_ref_known(v_pre_3905_, 2);
v___x_3910_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_3911_ = lean_string_dec_eq(v_str_3909_, v___x_3910_);
lean_dec_ref(v_str_3909_);
if (v___x_3911_ == 0)
{
lean_dec_ref(v_str_3908_);
lean_dec_ref(v_str_3907_);
lean_dec(v___y_3895_);
lean_dec(v_catName_3865_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3899_;
goto v___jp_3880_;
}
else
{
lean_object* v___x_3912_; uint8_t v___x_3913_; 
v___x_3912_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__4));
v___x_3913_ = lean_string_dec_eq(v_str_3908_, v___x_3912_);
lean_dec_ref(v_str_3908_);
if (v___x_3913_ == 0)
{
lean_dec_ref(v_str_3907_);
lean_dec(v___y_3895_);
lean_dec(v_catName_3865_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3899_;
goto v___jp_3880_;
}
else
{
lean_object* v___x_3914_; uint8_t v___x_3915_; 
v___x_3914_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__5));
v___x_3915_ = lean_string_dec_eq(v_str_3907_, v___x_3914_);
if (v___x_3915_ == 0)
{
uint8_t v___x_3916_; 
v___x_3916_ = lean_string_dec_eq(v_str_3907_, v___x_3912_);
lean_dec_ref(v_str_3907_);
if (v___x_3916_ == 0)
{
lean_dec(v___y_3895_);
lean_dec(v_catName_3865_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3899_;
goto v___jp_3880_;
}
else
{
lean_object* v___y_3917_; uint8_t v___y_3918_; 
lean_dec(v___y_3900_);
lean_inc(v_declName_3866_);
lean_inc(v_catName_3865_);
{
struct lean_results_1 _res = l_Lean_Parser_declareLeadingBuiltinParser(v_catName_3865_, v_declName_3866_, v___y_3895_, v___y_3898_, v___y_3899_);
v___y_3917_ = _res.v0;
v___y_3918_ = _res.v1;
}
if (v___y_3918_ == 0)
{
lean_dec(v___y_3917_);
v___y_3873_ = v___y_3898_;
v___y_3874_ = v___y_3899_;
goto v___jp_3872_;
}
else
{
lean_dec(v_declName_3866_);
lean_dec(v_catName_3865_);
struct lean_results_1 _res = {v___y_3917_, v___y_3918_};
return _res;
}
}
}
else
{
lean_object* v___y_3919_; uint8_t v___y_3920_; 
lean_dec_ref(v_str_3907_);
lean_dec(v___y_3900_);
lean_inc(v_declName_3866_);
lean_inc(v_catName_3865_);
{
struct lean_results_1 _res = l_Lean_Parser_declareTrailingBuiltinParser(v_catName_3865_, v_declName_3866_, v___y_3895_, v___y_3898_, v___y_3899_);
v___y_3919_ = _res.v0;
v___y_3920_ = _res.v1;
}
if (v___y_3920_ == 0)
{
lean_dec(v___y_3919_);
v___y_3873_ = v___y_3898_;
v___y_3874_ = v___y_3899_;
goto v___jp_3872_;
}
else
{
lean_dec(v_declName_3866_);
lean_dec(v_catName_3865_);
struct lean_results_1 _res = {v___y_3919_, v___y_3920_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_3905_, 2);
lean_dec_ref_known(v_pre_3904_, 2);
lean_dec_ref_known(v_declName_3903_, 2);
lean_dec(v___y_3895_);
lean_dec(v_catName_3865_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3899_;
goto v___jp_3880_;
}
}
else
{
lean_dec_ref_known(v_pre_3904_, 2);
lean_dec(v_pre_3905_);
lean_dec_ref_known(v_declName_3903_, 2);
lean_dec(v___y_3895_);
lean_dec(v_catName_3865_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3899_;
goto v___jp_3880_;
}
}
else
{
lean_dec(v_pre_3904_);
lean_dec_ref_known(v_declName_3903_, 2);
lean_dec(v___y_3895_);
lean_dec(v_catName_3865_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3899_;
goto v___jp_3880_;
}
}
else
{
lean_dec(v_declName_3903_);
lean_dec(v___y_3895_);
lean_dec(v_catName_3865_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3899_;
goto v___jp_3880_;
}
}
else
{
lean_dec_ref(v___x_3902_);
lean_dec(v___y_3895_);
lean_dec(v_catName_3865_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3899_;
goto v___jp_3880_;
}
}
else
{
uint8_t v_tag_3921_; 
lean_dec(v___y_3895_);
lean_dec(v_declName_3866_);
lean_dec(v_catName_3865_);
v_tag_3921_ = 1;
struct lean_results_1 _res = {v___y_3900_, v_tag_3921_};
return _res;
}
}
}
else
{
uint8_t v_tag_3926_; 
lean_dec(v_declName_3866_);
lean_dec(v_catName_3865_);
lean_dec(v_attrName_3864_);
v_tag_3926_ = 1;
struct lean_results_1 _res = {v___y_3895_, v_tag_3926_};
return _res;
}
v___jp_3872_:
{
lean_object* v___y_3875_; uint8_t v___y_3876_; 
lean_inc(v_declName_3866_);
{
struct lean_results_1 _res = l_Lean_declareBuiltinDocStringAndRanges(v_declName_3866_, v___y_3873_, v___y_3874_);
v___y_3875_ = _res.v0;
v___y_3876_ = _res.v1;
}
if (v___y_3876_ == 0)
{
uint8_t v___x_3877_; 
lean_dec(v___y_3875_);
v___x_3877_ = 1;
return l_Lean_Parser_runParserAttributeHooks(v_catName_3865_, v_declName_3866_, v___x_3877_, v___y_3873_, v___y_3874_);
}
else
{
lean_dec(v_declName_3866_);
lean_dec(v_catName_3865_);
struct lean_results_1 _res = {v___y_3875_, v___y_3876_};
return _res;
}
}
v___jp_3880_:
{
lean_object* v___x_3884_; uint8_t v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___x_3884_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1, &l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1_once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1);
v___x_3885_ = 0;
v___x_3886_ = l_Lean_MessageData_ofConstName(v_declName_3866_, v___x_3885_);
v___x_3887_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3887_, 0, v___x_3884_);
lean_ctor_set(v___x_3887_, 1, v___x_3886_);
v___x_3888_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3, &l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3_once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3);
v___x_3889_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3889_, 0, v___x_3887_);
lean_ctor_set(v___x_3889_, 1, v___x_3888_);
v___x_3890_ = l_Lean_ConstantInfo_type(v___y_3881_);
lean_dec_ref(v___y_3881_);
v___x_3891_ = l_Lean_indentExpr(v___x_3890_);
v___x_3892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3892_, 0, v___x_3889_);
lean_ctor_set(v___x_3892_, 1, v___x_3891_);
return l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_3892_, v___y_3882_, v___y_3883_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___boxed(lean_object* v_attrName_3927_, lean_object* v_catName_3928_, lean_object* v_declName_3929_, lean_object* v_stx_3930_, lean_object* v_kind_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_){
_start:
{
uint8_t v_kind_boxed_3935_; lean_object* v_res_3936_; 
v_kind_boxed_3935_ = lean_unbox(v_kind_3931_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add(v_attrName_3927_, v_catName_3928_, v_declName_3929_, v_stx_3930_, v_kind_boxed_3935_, v_a_3932_, v_a_3933_);
v_res_3936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3936_, 0, _res.v0);
}
lean_dec(v_a_3933_);
lean_dec_ref(v_a_3932_);
return v_res_3936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1(lean_object* v_00_u03b1_3937_, lean_object* v_name_3938_, uint8_t v_kind_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_){
_start:
{
return l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(v_name_3938_, v_kind_3939_, v___y_3940_, v___y_3941_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___boxed(lean_object* v_00_u03b1_3945_, lean_object* v_name_3946_, lean_object* v_kind_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_){
_start:
{
uint8_t v_kind_boxed_3951_; lean_object* v_res_3952_; 
v_kind_boxed_3951_ = lean_unbox(v_kind_3947_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1(v_00_u03b1_3945_, v_name_3946_, v_kind_boxed_3951_, v___y_3948_, v___y_3949_);
v_res_3952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3952_, 0, _res.v0);
}
lean_dec(v___y_3949_);
lean_dec_ref(v___y_3948_);
return v_res_3952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0(lean_object* v_00_u03b1_3953_, lean_object* v_constName_3954_, lean_object* v___y_3955_, lean_object* v___y_3956_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(v_constName_3954_, v___y_3955_, v___y_3956_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3960_, lean_object* v_constName_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_){
_start:
{
lean_object* v_res_3965_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0(v_00_u03b1_3960_, v_constName_3961_, v___y_3962_, v___y_3963_);
v_res_3965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3965_, 0, _res.v0);
}
lean_dec(v___y_3963_);
lean_dec_ref(v___y_3962_);
return v_res_3965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3966_, lean_object* v_ref_3967_, lean_object* v_constName_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(v_ref_3967_, v_constName_3968_, v___y_3969_, v___y_3970_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3974_, lean_object* v_ref_3975_, lean_object* v_constName_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_){
_start:
{
lean_object* v_res_3980_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1(v_00_u03b1_3974_, v_ref_3975_, v_constName_3976_, v___y_3977_, v___y_3978_);
v_res_3980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3980_, 0, _res.v0);
}
lean_dec(v___y_3978_);
lean_dec_ref(v___y_3977_);
lean_dec(v_ref_3975_);
return v_res_3980_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_3981_, lean_object* v_ref_3982_, lean_object* v_msg_3983_, lean_object* v_declHint_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_3982_, v_msg_3983_, v_declHint_3984_, v___y_3985_, v___y_3986_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_3990_, lean_object* v_ref_3991_, lean_object* v_msg_3992_, lean_object* v_declHint_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_){
_start:
{
lean_object* v_res_3997_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_3990_, v_ref_3991_, v_msg_3992_, v_declHint_3993_, v___y_3994_, v___y_3995_);
v_res_3997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3997_, 0, _res.v0);
}
lean_dec(v___y_3995_);
lean_dec_ref(v___y_3994_);
lean_dec(v_ref_3991_);
return v_res_3997_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object* v_msg_3998_, lean_object* v_declHint_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_3998_, v_declHint_3999_, v___y_4001_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_4005_, lean_object* v_declHint_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_){
_start:
{
lean_object* v_res_4010_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(v_msg_4005_, v_declHint_4006_, v___y_4007_, v___y_4008_);
v_res_4010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4010_, 0, _res.v0);
}
lean_dec(v___y_4008_);
lean_dec_ref(v___y_4007_);
return v_res_4010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_4011_, lean_object* v_ref_4012_, lean_object* v_msg_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_4012_, v_msg_4013_, v___y_4014_, v___y_4015_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_4019_, lean_object* v_ref_4020_, lean_object* v_msg_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_){
_start:
{
lean_object* v_res_4025_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5(v_00_u03b1_4019_, v_ref_4020_, v_msg_4021_, v___y_4022_, v___y_4023_);
v_res_4025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4025_, 0, _res.v0);
}
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v_ref_4020_);
return v_res_4025_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2(void){
_start:
{
lean_object* v___x_4032_; lean_object* v___x_4033_; 
v___x_4032_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__0));
v___x_4033_ = l_Lean_mkAtom(v___x_4032_);
return v___x_4033_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3(void){
_start:
{
lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; 
v___x_4034_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2);
v___x_4035_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4036_ = lean_array_push(v___x_4035_, v___x_4034_);
return v___x_4036_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8(void){
_start:
{
lean_object* v___x_4045_; lean_object* v___x_4046_; 
v___x_4045_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__7));
v___x_4046_ = l_Lean_mkAtom(v___x_4045_);
return v___x_4046_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9(void){
_start:
{
lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; 
v___x_4047_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8);
v___x_4048_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4049_ = lean_array_push(v___x_4048_, v___x_4047_);
return v___x_4049_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10(void){
_start:
{
lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; 
v___x_4050_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9);
v___x_4051_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6));
v___x_4052_ = lean_box(2);
v___x_4053_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4053_, 0, v___x_4052_);
lean_ctor_set(v___x_4053_, 1, v___x_4051_);
lean_ctor_set(v___x_4053_, 2, v___x_4050_);
return v___x_4053_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11(void){
_start:
{
lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; 
v___x_4054_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10);
v___x_4055_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3);
v___x_4056_ = lean_array_push(v___x_4055_, v___x_4054_);
return v___x_4056_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12(void){
_start:
{
lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; 
v___x_4057_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11);
v___x_4058_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1));
v___x_4059_ = lean_box(2);
v___x_4060_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4060_, 0, v___x_4059_);
lean_ctor_set(v___x_4060_, 1, v___x_4058_);
lean_ctor_set(v___x_4060_, 2, v___x_4057_);
return v___x_4060_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13(void){
_start:
{
lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; 
v___x_4061_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12);
v___x_4062_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4063_ = lean_array_push(v___x_4062_, v___x_4061_);
return v___x_4063_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14(void){
_start:
{
lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; 
v___x_4064_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13);
v___x_4065_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__7));
v___x_4066_ = lean_box(2);
v___x_4067_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4066_);
lean_ctor_set(v___x_4067_, 1, v___x_4065_);
lean_ctor_set(v___x_4067_, 2, v___x_4064_);
return v___x_4067_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15(void){
_start:
{
lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; 
v___x_4068_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14);
v___x_4069_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4070_ = lean_array_push(v___x_4069_, v___x_4068_);
return v___x_4070_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16(void){
_start:
{
lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v___x_4074_; 
v___x_4071_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15);
v___x_4072_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__5));
v___x_4073_ = lean_box(2);
v___x_4074_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4074_, 0, v___x_4073_);
lean_ctor_set(v___x_4074_, 1, v___x_4072_);
lean_ctor_set(v___x_4074_, 2, v___x_4071_);
return v___x_4074_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17(void){
_start:
{
lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; 
v___x_4075_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16);
v___x_4076_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4077_ = lean_array_push(v___x_4076_, v___x_4075_);
return v___x_4077_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18(void){
_start:
{
lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; 
v___x_4078_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17);
v___x_4079_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__2));
v___x_4080_ = lean_box(2);
v___x_4081_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4081_, 0, v___x_4080_);
lean_ctor_set(v___x_4081_, 1, v___x_4079_);
lean_ctor_set(v___x_4081_, 2, v___x_4078_);
return v___x_4081_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1(void){
_start:
{
lean_object* v___x_4082_; 
v___x_4082_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18);
return v___x_4082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinParserAttribute___lam__0(lean_object* v_attrName_4083_, lean_object* v_decl_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_){
_start:
{
lean_object* v___x_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; 
v___x_4088_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_4089_ = l_Lean_MessageData_ofName(v_attrName_4083_);
v___x_4090_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4090_, 0, v___x_4088_);
lean_ctor_set(v___x_4090_, 1, v___x_4089_);
v___x_4091_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_4092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4092_, 0, v___x_4090_);
lean_ctor_set(v___x_4092_, 1, v___x_4091_);
return l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_4092_, v___y_4085_, v___y_4086_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed(lean_object* v_attrName_4095_, lean_object* v_decl_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_){
_start:
{
lean_object* v_res_4100_; 
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinParserAttribute___lam__0(v_attrName_4095_, v_decl_4096_, v___y_4097_, v___y_4098_);
v_res_4100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4100_, 0, _res.v0);
}
lean_dec(v___y_4098_);
lean_dec_ref(v___y_4097_);
lean_dec(v_decl_4096_);
return v_res_4100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinParserAttribute___lam__2(lean_object* v_attrName_4101_, lean_object* v_catName_4102_, lean_object* v_declName_4103_, lean_object* v_stx_4104_, uint8_t v_kind_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_){
_start:
{
return l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add(v_attrName_4101_, v_catName_4102_, v_declName_4103_, v_stx_4104_, v_kind_4105_, v___y_4106_, v___y_4107_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__2___boxed(lean_object* v_attrName_4111_, lean_object* v_catName_4112_, lean_object* v_declName_4113_, lean_object* v_stx_4114_, lean_object* v_kind_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_){
_start:
{
uint8_t v_kind_boxed_4119_; lean_object* v_res_4120_; 
v_kind_boxed_4119_ = lean_unbox(v_kind_4115_);
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinParserAttribute___lam__2(v_attrName_4111_, v_catName_4112_, v_declName_4113_, v_stx_4114_, v_kind_boxed_4119_, v___y_4116_, v___y_4117_);
v_res_4120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4120_, 0, _res.v0);
}
lean_dec(v___y_4117_);
lean_dec_ref(v___y_4116_);
return v_res_4120_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___closed__1(void){
_start:
{
lean_object* v___x_4122_; lean_object* v___x_4123_; 
v___x_4122_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___closed__0));
v___x_4123_ = lean_mk_io_user_error(v___x_4122_);
return v___x_4123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinParserAttribute(lean_object* v_attrName_4126_, lean_object* v_declName_4127_, uint8_t v_behavior_4128_, lean_object* v_ref_4129_){
_start:
{
if (lean_obj_tag(v_declName_4127_) == 1)
{
lean_object* v_pre_4134_; 
v_pre_4134_ = lean_ctor_get(v_declName_4127_, 0);
if (lean_obj_tag(v_pre_4134_) == 1)
{
lean_object* v_pre_4135_; 
v_pre_4135_ = lean_ctor_get(v_pre_4134_, 0);
if (lean_obj_tag(v_pre_4135_) == 1)
{
lean_object* v_pre_4136_; 
v_pre_4136_ = lean_ctor_get(v_pre_4135_, 0);
if (lean_obj_tag(v_pre_4136_) == 1)
{
lean_object* v_pre_4137_; 
v_pre_4137_ = lean_ctor_get(v_pre_4136_, 0);
if (lean_obj_tag(v_pre_4137_) == 0)
{
lean_object* v_str_4138_; lean_object* v_str_4139_; lean_object* v_str_4140_; lean_object* v_str_4141_; lean_object* v___x_4142_; uint8_t v___x_4143_; 
v_str_4138_ = lean_ctor_get(v_declName_4127_, 1);
v_str_4139_ = lean_ctor_get(v_pre_4134_, 1);
v_str_4140_ = lean_ctor_get(v_pre_4135_, 1);
v_str_4141_ = lean_ctor_get(v_pre_4136_, 1);
v___x_4142_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_4143_ = lean_string_dec_eq(v_str_4141_, v___x_4142_);
if (v___x_4143_ == 0)
{
lean_dec_ref_known(v_declName_4127_, 2);
lean_dec(v_ref_4129_);
lean_dec(v_attrName_4126_);
goto v___jp_4131_;
}
else
{
lean_object* v___x_4144_; uint8_t v___x_4145_; 
v___x_4144_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__4));
v___x_4145_ = lean_string_dec_eq(v_str_4140_, v___x_4144_);
if (v___x_4145_ == 0)
{
lean_dec_ref_known(v_declName_4127_, 2);
lean_dec(v_ref_4129_);
lean_dec(v_attrName_4126_);
goto v___jp_4131_;
}
else
{
lean_object* v___x_4146_; uint8_t v___x_4147_; 
v___x_4146_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___closed__2));
v___x_4147_ = lean_string_dec_eq(v_str_4139_, v___x_4146_);
if (v___x_4147_ == 0)
{
lean_dec_ref_known(v_declName_4127_, 2);
lean_dec(v_ref_4129_);
lean_dec(v_attrName_4126_);
goto v___jp_4131_;
}
else
{
lean_object* v___f_4148_; lean_object* v___f_4149_; lean_object* v___x_4150_; lean_object* v_catName_4151_; lean_object* v___f_4152_; lean_object* v___y_4153_; uint8_t v___y_4154_; 
lean_inc_n(v_attrName_4126_, 2);
v___f_4148_ = lean_alloc_closure((void*)(l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed), 5, 1);
lean_closure_set(v___f_4148_, 0, v_attrName_4126_);
v___f_4149_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4150_ = lean_box(0);
lean_inc_ref(v_str_4138_);
v_catName_4151_ = l_Lean_Name_str___override(v___x_4150_, v_str_4138_);
lean_inc(v_catName_4151_);
v___f_4152_ = lean_alloc_closure((void*)(l_Lean_Parser_registerBuiltinParserAttribute___lam__2___boxed), 8, 2);
lean_closure_set(v___f_4152_, 0, v_attrName_4126_);
lean_closure_set(v___f_4152_, 1, v_catName_4151_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory(v_catName_4151_, v_declName_4127_, v_behavior_4128_);
v___y_4153_ = _res.v0;
v___y_4154_ = _res.v1;
}
if (v___y_4154_ == 0)
{
lean_object* v___x_4155_; uint8_t v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; 
lean_dec(v___y_4153_);
v___x_4155_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___closed__3));
v___x_4156_ = 1;
v___x_4157_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4157_, 0, v_ref_4129_);
lean_ctor_set(v___x_4157_, 1, v_attrName_4126_);
lean_ctor_set(v___x_4157_, 2, v___x_4155_);
lean_ctor_set_uint8(v___x_4157_, sizeof(void*)*3, v___x_4156_);
v___x_4158_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4158_, 0, v___x_4157_);
lean_ctor_set(v___x_4158_, 1, v___f_4152_);
lean_ctor_set(v___x_4158_, 2, v___f_4148_);
lean_ctor_set(v___x_4158_, 3, v___f_4149_);
return l_Lean_registerBuiltinAttribute(v___x_4158_);
}
else
{
lean_dec_ref(v___f_4152_);
lean_dec_ref(v___f_4148_);
lean_dec(v_ref_4129_);
lean_dec(v_attrName_4126_);
struct lean_results_1 _res = {v___y_4153_, v___y_4154_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_declName_4127_, 2);
lean_dec(v_ref_4129_);
lean_dec(v_attrName_4126_);
goto v___jp_4131_;
}
}
else
{
lean_dec_ref_known(v_declName_4127_, 2);
lean_dec(v_ref_4129_);
lean_dec(v_attrName_4126_);
goto v___jp_4131_;
}
}
else
{
lean_dec_ref_known(v_declName_4127_, 2);
lean_dec(v_ref_4129_);
lean_dec(v_attrName_4126_);
goto v___jp_4131_;
}
}
else
{
lean_dec_ref_known(v_declName_4127_, 2);
lean_dec(v_ref_4129_);
lean_dec(v_attrName_4126_);
goto v___jp_4131_;
}
}
else
{
lean_dec(v_ref_4129_);
lean_dec(v_declName_4127_);
lean_dec(v_attrName_4126_);
goto v___jp_4131_;
}
v___jp_4131_:
{
lean_object* v___x_4132_; uint8_t v_tag_4133_; 
v___x_4132_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___closed__1, &l_Lean_Parser_registerBuiltinParserAttribute___closed__1_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___closed__1);
v_tag_4133_ = 1;
struct lean_results_1 _res = {v___x_4132_, v_tag_4133_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___boxed(lean_object* v_attrName_4161_, lean_object* v_declName_4162_, lean_object* v_behavior_4163_, lean_object* v_ref_4164_, lean_object* v_a_4165_){
_start:
{
uint8_t v_behavior_boxed_4166_; lean_object* v_res_4167_; 
v_behavior_boxed_4166_ = lean_unbox(v_behavior_4163_);
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinParserAttribute(v_attrName_4161_, v_declName_4162_, v_behavior_boxed_4166_, v_ref_4164_);
v_res_4167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4167_, 0, _res.v0);
}
return v_res_4167_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0(lean_object* v_kind_4168_, lean_object* v_x_4169_, lean_object* v___y_4170_, lean_object* v___y_4171_){
_start:
{
lean_object* v___x_4173_; lean_object* v_env_4174_; lean_object* v_nextMacroScope_4175_; lean_object* v_ngen_4176_; lean_object* v_auxDeclNGen_4177_; lean_object* v_traceState_4178_; lean_object* v_recordedDeps_4179_; lean_object* v_messages_4180_; lean_object* v_infoState_4181_; lean_object* v_snapshotTasks_4182_; lean_object* v___x_4184_; uint8_t v_isShared_4185_; uint8_t v_isSharedCheck_4194_; 
v___x_4173_ = lean_st_ref_take(v___y_4171_);
v_env_4174_ = lean_ctor_get(v___x_4173_, 0);
v_nextMacroScope_4175_ = lean_ctor_get(v___x_4173_, 1);
v_ngen_4176_ = lean_ctor_get(v___x_4173_, 2);
v_auxDeclNGen_4177_ = lean_ctor_get(v___x_4173_, 3);
v_traceState_4178_ = lean_ctor_get(v___x_4173_, 4);
v_recordedDeps_4179_ = lean_ctor_get(v___x_4173_, 6);
v_messages_4180_ = lean_ctor_get(v___x_4173_, 7);
v_infoState_4181_ = lean_ctor_get(v___x_4173_, 8);
v_snapshotTasks_4182_ = lean_ctor_get(v___x_4173_, 9);
v_isSharedCheck_4194_ = !lean_is_exclusive(v___x_4173_);
if (v_isSharedCheck_4194_ == 0)
{
lean_object* v_unused_4195_; 
v_unused_4195_ = lean_ctor_get(v___x_4173_, 5);
lean_dec(v_unused_4195_);
v___x_4184_ = v___x_4173_;
v_isShared_4185_ = v_isSharedCheck_4194_;
goto v_resetjp_4183_;
}
else
{
lean_inc(v_snapshotTasks_4182_);
lean_inc(v_infoState_4181_);
lean_inc(v_messages_4180_);
lean_inc(v_recordedDeps_4179_);
lean_inc(v_traceState_4178_);
lean_inc(v_auxDeclNGen_4177_);
lean_inc(v_ngen_4176_);
lean_inc(v_nextMacroScope_4175_);
lean_inc(v_env_4174_);
lean_dec(v___x_4173_);
v___x_4184_ = lean_box(0);
v_isShared_4185_ = v_isSharedCheck_4194_;
goto v_resetjp_4183_;
}
v_resetjp_4183_:
{
lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4190_; 
v___x_4186_ = lean_box(0);
v___x_4187_ = l_Lean_Parser_addSyntaxNodeKind(v_env_4174_, v_kind_4168_);
v___x_4188_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1);
if (v_isShared_4185_ == 0)
{
lean_ctor_set(v___x_4184_, 5, v___x_4188_);
lean_ctor_set(v___x_4184_, 0, v___x_4187_);
v___x_4190_ = v___x_4184_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4193_; 
v_reuseFailAlloc_4193_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4193_, 0, v___x_4187_);
lean_ctor_set(v_reuseFailAlloc_4193_, 1, v_nextMacroScope_4175_);
lean_ctor_set(v_reuseFailAlloc_4193_, 2, v_ngen_4176_);
lean_ctor_set(v_reuseFailAlloc_4193_, 3, v_auxDeclNGen_4177_);
lean_ctor_set(v_reuseFailAlloc_4193_, 4, v_traceState_4178_);
lean_ctor_set(v_reuseFailAlloc_4193_, 5, v___x_4188_);
lean_ctor_set(v_reuseFailAlloc_4193_, 6, v_recordedDeps_4179_);
lean_ctor_set(v_reuseFailAlloc_4193_, 7, v_messages_4180_);
lean_ctor_set(v_reuseFailAlloc_4193_, 8, v_infoState_4181_);
lean_ctor_set(v_reuseFailAlloc_4193_, 9, v_snapshotTasks_4182_);
v___x_4190_ = v_reuseFailAlloc_4193_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
lean_object* v___x_4191_; uint8_t v_tag_4192_; 
v___x_4191_ = lean_st_ref_put(v___y_4171_, v___x_4190_);
v_tag_4192_ = 0;
struct lean_results_1 _res = {v___x_4186_, v_tag_4192_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0___boxed(lean_object* v_kind_4196_, lean_object* v_x_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_){
_start:
{
lean_object* v_res_4201_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0(v_kind_4196_, v_x_4197_, v___y_4198_, v___y_4199_);
v_res_4201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4201_, 0, _res.v0);
}
lean_dec(v___y_4199_);
lean_dec_ref(v___y_4198_);
return v_res_4201_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(lean_object* v_f_4202_, lean_object* v_keys_4203_, lean_object* v_vals_4204_, lean_object* v_i_4205_, lean_object* v_acc_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_){
_start:
{
lean_object* v___x_4210_; uint8_t v___x_4211_; 
v___x_4210_ = lean_array_get_size(v_keys_4203_);
v___x_4211_ = lean_nat_dec_lt(v_i_4205_, v___x_4210_);
if (v___x_4211_ == 0)
{
uint8_t v_tag_4212_; 
lean_dec(v_i_4205_);
lean_dec_ref(v_f_4202_);
v_tag_4212_ = 0;
struct lean_results_1 _res = {v_acc_4206_, v_tag_4212_};
return _res;
}
else
{
lean_object* v_k_4213_; lean_object* v_v_4214_; lean_object* v___x_4215_; 
v_k_4213_ = lean_array_fget_borrowed(v_keys_4203_, v_i_4205_);
v_v_4214_ = lean_array_fget_borrowed(v_vals_4204_, v_i_4205_);
lean_inc_ref(v_f_4202_);
lean_inc(v___y_4208_);
lean_inc_ref(v___y_4207_);
lean_inc(v_v_4214_);
lean_inc(v_k_4213_);
v___x_4215_ = lean_apply_6(v_f_4202_, v_acc_4206_, v_k_4213_, v_v_4214_, v___y_4207_, v___y_4208_, lean_box(0));
if (lean_ptr_tag(v___x_4215_) == 0)
{
lean_object* v_a_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; 
v_a_4216_ = lean_ctor_get(v___x_4215_, 0);
lean_inc(v_a_4216_);
lean_dec_ref_known(v___x_4215_, 1);
v___x_4217_ = lean_unsigned_to_nat(1u);
v___x_4218_ = lean_nat_add(v_i_4205_, v___x_4217_);
lean_dec(v_i_4205_);
v_i_4205_ = v___x_4218_;
v_acc_4206_ = v_a_4216_;
goto _start;
}
else
{
lean_dec(v_i_4205_);
lean_dec_ref(v_f_4202_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4215_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4215_);
lean_dec_ref(v___x_4215_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_f_4221_, lean_object* v_keys_4222_, lean_object* v_vals_4223_, lean_object* v_i_4224_, lean_object* v_acc_4225_, lean_object* v___y_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_){
_start:
{
lean_object* v_res_4229_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(v_f_4221_, v_keys_4222_, v_vals_4223_, v_i_4224_, v_acc_4225_, v___y_4226_, v___y_4227_);
v_res_4229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4229_, 0, _res.v0);
}
lean_dec(v___y_4227_);
lean_dec_ref(v___y_4226_);
lean_dec_ref(v_vals_4223_);
lean_dec_ref(v_keys_4222_);
return v_res_4229_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(lean_object* v_f_4230_, lean_object* v_as_4231_, size_t v_i_4232_, size_t v_stop_4233_, lean_object* v_b_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_){
_start:
{
lean_object* v_a_4239_; lean_object* v___y_4245_; uint8_t v___x_4247_; 
v___x_4247_ = lean_usize_dec_eq(v_i_4232_, v_stop_4233_);
if (v___x_4247_ == 0)
{
lean_object* v___x_4248_; 
v___x_4248_ = lean_array_uget_borrowed(v_as_4231_, v_i_4232_);
switch(lean_obj_tag(v___x_4248_))
{
case 0:
{
lean_object* v_key_4249_; lean_object* v_val_4250_; lean_object* v___x_4251_; 
v_key_4249_ = lean_ctor_get(v___x_4248_, 0);
v_val_4250_ = lean_ctor_get(v___x_4248_, 1);
lean_inc_ref(v_f_4230_);
lean_inc(v___y_4236_);
lean_inc_ref(v___y_4235_);
lean_inc(v_val_4250_);
lean_inc(v_key_4249_);
v___x_4251_ = lean_apply_6(v_f_4230_, v_b_4234_, v_key_4249_, v_val_4250_, v___y_4235_, v___y_4236_, lean_box(0));
v___y_4245_ = v___x_4251_;
goto v___jp_4244_;
}
case 1:
{
lean_object* v_node_4252_; lean_object* v___x_4253_; 
v_node_4252_ = lean_ctor_get(v___x_4248_, 0);
lean_inc_ref(v_f_4230_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4230_, v_node_4252_, v_b_4234_, v___y_4235_, v___y_4236_);
v___x_4253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4253_, 0, _res.v0);
}
v___y_4245_ = v___x_4253_;
goto v___jp_4244_;
}
case 2:
{
v_a_4239_ = v_b_4234_;
goto v___jp_4238_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_4254_; 
lean_dec_ref(v_f_4230_);
v_tag_4254_ = 0;
struct lean_results_1 _res = {v_b_4234_, v_tag_4254_};
return _res;
}
v___jp_4238_:
{
size_t v___x_4240_; size_t v___x_4241_; 
v___x_4240_ = ((size_t)1ULL);
v___x_4241_ = lean_usize_add(v_i_4232_, v___x_4240_);
v_i_4232_ = v___x_4241_;
v_b_4234_ = v_a_4239_;
goto _start;
}
v___jp_4244_:
{
if (lean_ptr_tag(v___y_4245_) == 0)
{
lean_object* v_a_4246_; 
v_a_4246_ = lean_ctor_get(v___y_4245_, 0);
lean_inc(v_a_4246_);
lean_dec_ref_known(v___y_4245_, 1);
v_a_4239_ = v_a_4246_;
goto v___jp_4238_;
}
else
{
lean_dec_ref(v_f_4230_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_4245_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_4245_);
lean_dec_ref(v___y_4245_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(lean_object* v_f_4255_, lean_object* v_x_4256_, lean_object* v_x_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_){
_start:
{
if (lean_ptr_tag(v_x_4256_) == 0)
{
lean_object* v_es_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; uint8_t v___x_4264_; 
v_es_4261_ = lean_ctor_get(v_x_4256_, 0);
v___x_4262_ = lean_unsigned_to_nat(0u);
v___x_4263_ = lean_array_get_size(v_es_4261_);
v___x_4264_ = lean_nat_dec_lt(v___x_4262_, v___x_4263_);
if (v___x_4264_ == 0)
{
uint8_t v_tag_4265_; 
lean_dec_ref(v_f_4255_);
v_tag_4265_ = 0;
struct lean_results_1 _res = {v_x_4257_, v_tag_4265_};
return _res;
}
else
{
size_t v___x_4266_; size_t v___x_4267_; 
v___x_4266_ = ((size_t)0ULL);
v___x_4267_ = lean_usize_of_nat(v___x_4263_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(v_f_4255_, v_es_4261_, v___x_4266_, v___x_4267_, v_x_4257_, v___y_4258_, v___y_4259_);
}
}
else
{
lean_object* v_ks_4270_; lean_object* v_vs_4271_; lean_object* v___x_4272_; 
v_ks_4270_ = lean_ctor_get(v_x_4256_, 0);
v_vs_4271_ = lean_ctor_get(v_x_4256_, 1);
v___x_4272_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(v_f_4255_, v_ks_4270_, v_vs_4271_, v___x_4272_, v_x_4257_, v___y_4258_, v___y_4259_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_f_4275_, lean_object* v_x_4276_, lean_object* v_x_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_){
_start:
{
lean_object* v_res_4281_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4275_, v_x_4276_, v_x_4277_, v___y_4278_, v___y_4279_);
v_res_4281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4281_, 0, _res.v0);
}
lean_dec(v___y_4279_);
lean_dec_ref(v___y_4278_);
lean_dec_ref(v_x_4276_);
return v_res_4281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_f_4282_, lean_object* v_as_4283_, lean_object* v_i_4284_, lean_object* v_stop_4285_, lean_object* v_b_4286_, lean_object* v___y_4287_, lean_object* v___y_4288_, lean_object* v___y_4289_){
_start:
{
size_t v_i_boxed_4290_; size_t v_stop_boxed_4291_; lean_object* v_res_4292_; 
v_i_boxed_4290_ = lean_unbox_usize(v_i_4284_);
lean_dec(v_i_4284_);
v_stop_boxed_4291_ = lean_unbox_usize(v_stop_4285_);
lean_dec(v_stop_4285_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(v_f_4282_, v_as_4283_, v_i_boxed_4290_, v_stop_boxed_4291_, v_b_4286_, v___y_4287_, v___y_4288_);
v_res_4292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4292_, 0, _res.v0);
}
lean_dec(v___y_4288_);
lean_dec_ref(v___y_4287_);
lean_dec_ref(v_as_4283_);
return v_res_4292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0(lean_object* v_f_4293_, lean_object* v_x_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_){
_start:
{
lean_object* v___x_4300_; 
lean_inc(v___y_4298_);
lean_inc_ref(v___y_4297_);
v___x_4300_ = lean_apply_5(v_f_4293_, v___y_4295_, v___y_4296_, v___y_4297_, v___y_4298_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4300_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4300_);
lean_dec_ref(v___x_4300_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0___boxed(lean_object* v_f_4301_, lean_object* v_x_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_){
_start:
{
lean_object* v_res_4308_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0(v_f_4301_, v_x_4302_, v___y_4303_, v___y_4304_, v___y_4305_, v___y_4306_);
v_res_4308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4308_, 0, _res.v0);
}
lean_dec(v___y_4306_);
lean_dec_ref(v___y_4305_);
return v_res_4308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(lean_object* v_map_4309_, lean_object* v_f_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_){
_start:
{
lean_object* v___f_4314_; lean_object* v___x_4315_; 
v___f_4314_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_4314_, 0, v_f_4310_);
v___x_4315_ = lean_box(0);
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v___f_4314_, v_map_4309_, v___x_4315_, v___y_4311_, v___y_4312_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___boxed(lean_object* v_map_4318_, lean_object* v_f_4319_, lean_object* v___y_4320_, lean_object* v___y_4321_, lean_object* v___y_4322_){
_start:
{
lean_object* v_res_4323_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(v_map_4318_, v_f_4319_, v___y_4320_, v___y_4321_);
v_res_4323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4323_, 0, _res.v0);
}
lean_dec(v___y_4321_);
lean_dec_ref(v___y_4320_);
lean_dec_ref(v_map_4318_);
return v_res_4323_;
}
}
static lean_object* _init_l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1(void){
_start:
{
lean_object* v___x_4325_; lean_object* v___x_4326_; 
v___x_4325_ = ((lean_object*)(l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__0));
v___x_4326_ = l_Lean_stringToMessageData(v___x_4325_);
return v___x_4326_;
}
}
static lean_object* _init_l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2(void){
_start:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; 
v___x_4327_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1));
v___x_4328_ = l_Lean_stringToMessageData(v___x_4327_);
return v___x_4328_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0(uint8_t v_attrKind_4329_, lean_object* v_declName_4330_, lean_object* v_as_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_){
_start:
{
if (!lean_is_scalar(v_as_4331_))
{
lean_object* v_head_4337_; lean_object* v_tail_4338_; lean_object* v___x_4340_; uint8_t v_isShared_4341_; uint8_t v_isSharedCheck_4367_; 
v_head_4337_ = lean_ctor_get(v_as_4331_, 0);
v_tail_4338_ = lean_ctor_get(v_as_4331_, 1);
v_isSharedCheck_4367_ = !lean_is_exclusive(v_as_4331_);
if (v_isSharedCheck_4367_ == 0)
{
v___x_4340_ = v_as_4331_;
v_isShared_4341_ = v_isSharedCheck_4367_;
goto v_resetjp_4339_;
}
else
{
lean_inc(v_tail_4338_);
lean_inc(v_head_4337_);
lean_dec(v_as_4331_);
v___x_4340_ = lean_box(0);
v_isShared_4341_ = v_isSharedCheck_4367_;
goto v_resetjp_4339_;
}
v_resetjp_4339_:
{
uint8_t v___x_4342_; lean_object* v___y_4343_; uint8_t v___y_4344_; 
v___x_4342_ = 0;
{
struct lean_results_1 _res = l_Lean_Parser_addToken(v_head_4337_, v_attrKind_4329_, v___y_4332_, v___y_4333_);
v___y_4343_ = _res.v0;
v___y_4344_ = _res.v1;
}
if (v___y_4344_ == 0)
{
lean_dec(v___y_4343_);
lean_del_object(v___x_4340_);
v_as_4331_ = v_tail_4338_;
goto _start;
}
else
{
uint8_t v___x_4347_; 
lean_dec(v_tail_4338_);
v___x_4347_ = l_Lean_Exception_isInterrupt(v___y_4343_);
if (v___x_4347_ == 0)
{
uint8_t v___x_4348_; 
lean_inc(v___y_4343_);
v___x_4348_ = l_Lean_Exception_isRuntime(v___y_4343_);
if (v___x_4348_ == 0)
{
if (lean_obj_tag(v___y_4343_) == 0)
{
lean_object* v_msg_4349_; lean_object* v___x_4351_; uint8_t v_isShared_4352_; uint8_t v_isSharedCheck_4365_; 
v_msg_4349_ = lean_ctor_get(v___y_4343_, 1);
v_isSharedCheck_4365_ = !lean_is_exclusive(v___y_4343_);
if (v_isSharedCheck_4365_ == 0)
{
lean_object* v_unused_4366_; 
v_unused_4366_ = lean_ctor_get(v___y_4343_, 0);
lean_dec(v_unused_4366_);
v___x_4351_ = v___y_4343_;
v_isShared_4352_ = v_isSharedCheck_4365_;
goto v_resetjp_4350_;
}
else
{
lean_inc(v_msg_4349_);
lean_dec(v___y_4343_);
v___x_4351_ = lean_box(0);
v_isShared_4352_ = v_isSharedCheck_4365_;
goto v_resetjp_4350_;
}
v_resetjp_4350_:
{
lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4356_; 
v___x_4353_ = lean_obj_once(&l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1, &l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1_once, _init_l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1);
v___x_4354_ = l_Lean_MessageData_ofConstName(v_declName_4330_, v___x_4342_);
if (v_isShared_4352_ == 0)
{
lean_ctor_set_tag(v___x_4351_, 8);
lean_ctor_set(v___x_4351_, 1, v___x_4354_);
lean_ctor_set(v___x_4351_, 0, v___x_4353_);
v___x_4356_ = v___x_4351_;
goto v_reusejp_4355_;
}
else
{
lean_object* v_reuseFailAlloc_4364_; 
v_reuseFailAlloc_4364_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4364_, 0, v___x_4353_);
lean_ctor_set(v_reuseFailAlloc_4364_, 1, v___x_4354_);
v___x_4356_ = v_reuseFailAlloc_4364_;
goto v_reusejp_4355_;
}
v_reusejp_4355_:
{
lean_object* v___x_4357_; lean_object* v___x_4359_; 
v___x_4357_ = lean_obj_once(&l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2, &l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2_once, _init_l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2);
if (v_isShared_4341_ == 0)
{
lean_ctor_set_tag(v___x_4340_, 8);
lean_ctor_set(v___x_4340_, 1, v___x_4357_);
lean_ctor_set(v___x_4340_, 0, v___x_4356_);
v___x_4359_ = v___x_4340_;
goto v_reusejp_4358_;
}
else
{
lean_object* v_reuseFailAlloc_4363_; 
v_reuseFailAlloc_4363_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4363_, 0, v___x_4356_);
lean_ctor_set(v_reuseFailAlloc_4363_, 1, v___x_4357_);
v___x_4359_ = v_reuseFailAlloc_4363_;
goto v_reusejp_4358_;
}
v_reusejp_4358_:
{
lean_object* v___x_4360_; 
v___x_4360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4360_, 0, v___x_4359_);
lean_ctor_set(v___x_4360_, 1, v_msg_4349_);
return l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_4360_, v___y_4332_, v___y_4333_);
}
}
}
}
else
{
lean_del_object(v___x_4340_);
lean_dec(v_declName_4330_);
struct lean_results_1 _res = {v___y_4343_, v___y_4344_};
return _res;
}
}
else
{
lean_del_object(v___x_4340_);
lean_dec(v_declName_4330_);
struct lean_results_1 _res = {v___y_4343_, v___y_4344_};
return _res;
}
}
else
{
lean_del_object(v___x_4340_);
lean_dec(v_declName_4330_);
struct lean_results_1 _res = {v___y_4343_, v___y_4344_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4335_; uint8_t v_tag_4336_; 
lean_dec(v_declName_4330_);
v___x_4335_ = lean_box(0);
v_tag_4336_ = 0;
struct lean_results_1 _res = {v___x_4335_, v_tag_4336_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___boxed(lean_object* v_attrKind_4368_, lean_object* v_declName_4369_, lean_object* v_as_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_){
_start:
{
uint8_t v_attrKind_boxed_4374_; lean_object* v_res_4375_; 
v_attrKind_boxed_4374_ = lean_unbox(v_attrKind_4368_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0(v_attrKind_boxed_4374_, v_declName_4369_, v_as_4370_, v___y_4371_, v___y_4372_);
v_res_4375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4375_, 0, _res.v0);
}
lean_dec(v___y_4372_);
lean_dec_ref(v___y_4371_);
return v_res_4375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(lean_object* v_catName_4377_, lean_object* v_declName_4378_, lean_object* v_stx_4379_, uint8_t v_attrKind_4380_, lean_object* v_a_4381_, lean_object* v_a_4382_){
_start:
{
lean_object* v___f_4384_; lean_object* v___x_4385_; lean_object* v___y_4386_; uint8_t v___y_4387_; 
v___f_4384_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___closed__0));
v___x_4385_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getPrio(v_stx_4379_, v_a_4381_, v_a_4382_);
v___y_4386_ = _res.v0;
v___y_4387_ = _res.v1;
}
if (v___y_4387_ == 0)
{
lean_object* v___x_4388_; lean_object* v_env_4389_; lean_object* v___x_4390_; lean_object* v_ext_4391_; lean_object* v_toEnvExtension_4392_; lean_object* v_asyncMode_4393_; uint8_t v___x_4394_; lean_object* v___x_4395_; lean_object* v_categories_4396_; lean_object* v___x_4397_; lean_object* v_env_4398_; lean_object* v_ref_4399_; lean_object* v___x_4400_; lean_object* v___x_4401_; lean_object* v___y_4402_; uint8_t v___y_4403_; 
v___x_4388_ = lean_st_ref_get(v_a_4382_);
v_env_4389_ = lean_ctor_get(v___x_4388_, 0);
lean_inc_ref(v_env_4389_);
lean_dec(v___x_4388_);
v___x_4390_ = l_Lean_Parser_parserExtension;
v_ext_4391_ = lean_ctor_get(v___x_4390_, 1);
v_toEnvExtension_4392_ = lean_ctor_get(v_ext_4391_, 0);
v_asyncMode_4393_ = lean_ctor_get(v_toEnvExtension_4392_, 2);
v___x_4394_ = 0;
v___x_4395_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_4385_, v___x_4390_, v_env_4389_, v_asyncMode_4393_, v___x_4394_);
lean_dec_ref(v_env_4389_);
v_categories_4396_ = lean_ctor_get(v___x_4395_, 2);
lean_inc_ref_n(v_categories_4396_, 2);
lean_dec(v___x_4395_);
v___x_4397_ = lean_st_ref_get(v_a_4382_);
v_env_4398_ = lean_ctor_get(v___x_4397_, 0);
lean_inc_ref(v_env_4398_);
lean_dec(v___x_4397_);
v_ref_4399_ = lean_ctor_get(v_a_4381_, 2);
v___x_4400_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4381_);
v___x_4401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4401_, 0, v_env_4398_);
lean_ctor_set(v___x_4401_, 1, v___x_4400_);
lean_inc(v_declName_4378_);
{
struct lean_results_1 _res = l_Lean_Parser_mkParserOfConstant(v_categories_4396_, v_declName_4378_, v___x_4401_);
v___y_4402_ = _res.v0;
v___y_4403_ = _res.v1;
}
lean_dec_ref_known(v___x_4401_, 2);
if (v___y_4403_ == 0)
{
lean_object* v_snd_4404_; lean_object* v_info_4405_; lean_object* v_fst_4406_; lean_object* v_collectTokens_4407_; lean_object* v_collectKinds_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___y_4411_; uint8_t v___y_4412_; 
v_snd_4404_ = lean_ctor_get(v___y_4402_, 1);
lean_inc(v_snd_4404_);
v_info_4405_ = lean_ctor_get(v_snd_4404_, 0);
v_fst_4406_ = lean_ctor_get(v___y_4402_, 0);
lean_inc(v_fst_4406_);
lean_dec(v___y_4402_);
v_collectTokens_4407_ = lean_ctor_get(v_info_4405_, 0);
v_collectKinds_4408_ = lean_ctor_get(v_info_4405_, 1);
v___x_4409_ = lean_box(0);
lean_inc_ref(v_collectTokens_4407_);
v___x_4410_ = lean_apply_1(v_collectTokens_4407_, v___x_4409_);
lean_inc(v_declName_4378_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0(v_attrKind_4380_, v_declName_4378_, v___x_4410_, v_a_4381_, v_a_4382_);
v___y_4411_ = _res.v0;
v___y_4412_ = _res.v1;
}
if (v___y_4412_ == 0)
{
lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___y_4415_; uint8_t v___y_4416_; 
lean_dec(v___y_4411_);
v___x_4413_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
lean_inc_ref(v_collectKinds_4408_);
v___x_4414_ = lean_apply_1(v_collectKinds_4408_, v___x_4413_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(v___x_4414_, v___f_4384_, v_a_4381_, v_a_4382_);
v___y_4415_ = _res.v0;
v___y_4416_ = _res.v1;
}
lean_dec_ref(v___x_4414_);
if (v___y_4416_ == 0)
{
lean_object* v___x_4417_; uint8_t v___x_4418_; uint8_t v___x_4419_; lean_object* v___y_4420_; uint8_t v___y_4421_; 
lean_dec(v___y_4415_);
lean_inc(v___y_4386_);
lean_inc(v_snd_4404_);
lean_inc_n(v_declName_4378_, 2);
lean_inc_n(v_catName_4377_, 2);
v___x_4417_ = lean_alloc_ctor(3, 4, 1);
lean_ctor_set(v___x_4417_, 0, v_catName_4377_);
lean_ctor_set(v___x_4417_, 1, v_declName_4378_);
lean_ctor_set(v___x_4417_, 2, v_snd_4404_);
lean_ctor_set(v___x_4417_, 3, v___y_4386_);
v___x_4418_ = lean_unbox(v_fst_4406_);
lean_ctor_set_uint8(v___x_4417_, sizeof(void*)*4, v___x_4418_);
v___x_4419_ = lean_unbox(v_fst_4406_);
lean_dec(v_fst_4406_);
{
struct lean_results_1 _res = l_Lean_Parser_addParser(v_categories_4396_, v_catName_4377_, v_declName_4378_, v___x_4419_, v_snd_4404_, v___y_4386_);
v___y_4420_ = _res.v0;
v___y_4421_ = _res.v1;
}
if (v___y_4421_ == 0)
{
lean_object* v___x_4422_; lean_object* v___x_4423_; 
lean_dec_ref_known(v___x_4417_, 4);
lean_dec(v_declName_4378_);
lean_dec(v_catName_4377_);
v___x_4422_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4422_, 0, v___y_4420_);
v___x_4423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4423_, 0, v___x_4422_);
return l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_4423_, v_a_4381_, v_a_4382_);
}
else
{
lean_object* v___y_4426_; uint8_t v___y_4427_; 
lean_dec(v___y_4420_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(v___x_4390_, v___x_4417_, v_attrKind_4380_, v_a_4381_, v_a_4382_);
v___y_4426_ = _res.v0;
v___y_4427_ = _res.v1;
}
lean_dec(v___y_4426_);
return l_Lean_Parser_runParserAttributeHooks(v_catName_4377_, v_declName_4378_, v___x_4394_, v_a_4381_, v_a_4382_);
}
}
else
{
lean_dec(v_fst_4406_);
lean_dec(v_snd_4404_);
lean_dec_ref(v_categories_4396_);
lean_dec(v___y_4386_);
lean_dec(v_declName_4378_);
lean_dec(v_catName_4377_);
struct lean_results_1 _res = {v___y_4415_, v___y_4416_};
return _res;
}
}
else
{
lean_dec(v_fst_4406_);
lean_dec(v_snd_4404_);
lean_dec_ref(v_categories_4396_);
lean_dec(v___y_4386_);
lean_dec(v_declName_4378_);
lean_dec(v_catName_4377_);
struct lean_results_1 _res = {v___y_4411_, v___y_4412_};
return _res;
}
}
else
{
lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; uint8_t v_tag_4434_; 
lean_dec_ref(v_categories_4396_);
lean_dec(v___y_4386_);
lean_dec(v_declName_4378_);
lean_dec(v_catName_4377_);
v___x_4430_ = lean_io_error_to_string(v___y_4402_);
v___x_4431_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4431_, 0, v___x_4430_);
v___x_4432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4432_, 0, v___x_4431_);
lean_inc(v_ref_4399_);
v___x_4433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4433_, 0, v_ref_4399_);
lean_ctor_set(v___x_4433_, 1, v___x_4432_);
v_tag_4434_ = 1;
struct lean_results_1 _res = {v___x_4433_, v_tag_4434_};
return _res;
}
}
else
{
uint8_t v_tag_4435_; 
lean_dec(v_declName_4378_);
lean_dec(v_catName_4377_);
v_tag_4435_ = 1;
struct lean_results_1 _res = {v___y_4386_, v_tag_4435_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___boxed(lean_object* v_catName_4436_, lean_object* v_declName_4437_, lean_object* v_stx_4438_, lean_object* v_attrKind_4439_, lean_object* v_a_4440_, lean_object* v_a_4441_, lean_object* v_a_4442_){
_start:
{
uint8_t v_attrKind_boxed_4443_; lean_object* v_res_4444_; 
v_attrKind_boxed_4443_ = lean_unbox(v_attrKind_4439_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(v_catName_4436_, v_declName_4437_, v_stx_4438_, v_attrKind_boxed_4443_, v_a_4440_, v_a_4441_);
v_res_4444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4444_, 0, _res.v0);
}
lean_dec(v_a_4441_);
lean_dec_ref(v_a_4440_);
return v_res_4444_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add(lean_object* v___attrName_4445_, lean_object* v_catName_4446_, lean_object* v_declName_4447_, lean_object* v_stx_4448_, uint8_t v_attrKind_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_){
_start:
{
return l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(v_catName_4446_, v_declName_4447_, v_stx_4448_, v_attrKind_4449_, v_a_4450_, v_a_4451_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___boxed(lean_object* v___attrName_4455_, lean_object* v_catName_4456_, lean_object* v_declName_4457_, lean_object* v_stx_4458_, lean_object* v_attrKind_4459_, lean_object* v_a_4460_, lean_object* v_a_4461_, lean_object* v_a_4462_){
_start:
{
uint8_t v_attrKind_boxed_4463_; lean_object* v_res_4464_; 
v_attrKind_boxed_4463_ = lean_unbox(v_attrKind_4459_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add(v___attrName_4455_, v_catName_4456_, v_declName_4457_, v_stx_4458_, v_attrKind_boxed_4463_, v_a_4460_, v_a_4461_);
v_res_4464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4464_, 0, _res.v0);
}
lean_dec(v_a_4461_);
lean_dec_ref(v_a_4460_);
lean_dec(v___attrName_4455_);
return v_res_4464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1(lean_object* v_00_u03b2_4465_, lean_object* v_map_4466_, lean_object* v_f_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_){
_start:
{
return l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(v_map_4466_, v_f_4467_, v___y_4468_, v___y_4469_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___boxed(lean_object* v_00_u03b2_4473_, lean_object* v_map_4474_, lean_object* v_f_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_){
_start:
{
lean_object* v_res_4479_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1(v_00_u03b2_4473_, v_map_4474_, v_f_4475_, v___y_4476_, v___y_4477_);
v_res_4479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4479_, 0, _res.v0);
}
lean_dec(v___y_4477_);
lean_dec_ref(v___y_4476_);
lean_dec_ref(v_map_4474_);
return v_res_4479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg(lean_object* v_map_4480_, lean_object* v_f_4481_, lean_object* v_init_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4481_, v_map_4480_, v_init_4482_, v___y_4483_, v___y_4484_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg___boxed(lean_object* v_map_4488_, lean_object* v_f_4489_, lean_object* v_init_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_){
_start:
{
lean_object* v_res_4494_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg(v_map_4488_, v_f_4489_, v_init_4490_, v___y_4491_, v___y_4492_);
v_res_4494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4494_, 0, _res.v0);
}
lean_dec(v___y_4492_);
lean_dec_ref(v___y_4491_);
lean_dec_ref(v_map_4488_);
return v_res_4494_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1(lean_object* v_00_u03c3_4495_, lean_object* v_00_u03b2_4496_, lean_object* v_map_4497_, lean_object* v_f_4498_, lean_object* v_init_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4498_, v_map_4497_, v_init_4499_, v___y_4500_, v___y_4501_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___boxed(lean_object* v_00_u03c3_4505_, lean_object* v_00_u03b2_4506_, lean_object* v_map_4507_, lean_object* v_f_4508_, lean_object* v_init_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_){
_start:
{
lean_object* v_res_4513_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1(v_00_u03c3_4505_, v_00_u03b2_4506_, v_map_4507_, v_f_4508_, v_init_4509_, v___y_4510_, v___y_4511_);
v_res_4513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4513_, 0, _res.v0);
}
lean_dec(v___y_4511_);
lean_dec_ref(v___y_4510_);
lean_dec_ref(v_map_4507_);
return v_res_4513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2(lean_object* v_00_u03c3_4514_, lean_object* v_00_u03b1_4515_, lean_object* v_00_u03b2_4516_, lean_object* v_f_4517_, lean_object* v_x_4518_, lean_object* v_x_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4517_, v_x_4518_, v_x_4519_, v___y_4520_, v___y_4521_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03c3_4525_, lean_object* v_00_u03b1_4526_, lean_object* v_00_u03b2_4527_, lean_object* v_f_4528_, lean_object* v_x_4529_, lean_object* v_x_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_){
_start:
{
lean_object* v_res_4534_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2(v_00_u03c3_4525_, v_00_u03b1_4526_, v_00_u03b2_4527_, v_f_4528_, v_x_4529_, v_x_4530_, v___y_4531_, v___y_4532_);
v_res_4534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4534_, 0, _res.v0);
}
lean_dec(v___y_4532_);
lean_dec_ref(v___y_4531_);
lean_dec_ref(v_x_4529_);
return v_res_4534_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_4535_, lean_object* v_00_u03b2_4536_, lean_object* v_00_u03c3_4537_, lean_object* v_f_4538_, lean_object* v_as_4539_, size_t v_i_4540_, size_t v_stop_4541_, lean_object* v_b_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(v_f_4538_, v_as_4539_, v_i_4540_, v_stop_4541_, v_b_4542_, v___y_4543_, v___y_4544_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4548_, lean_object* v_00_u03b2_4549_, lean_object* v_00_u03c3_4550_, lean_object* v_f_4551_, lean_object* v_as_4552_, lean_object* v_i_4553_, lean_object* v_stop_4554_, lean_object* v_b_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_){
_start:
{
size_t v_i_boxed_4559_; size_t v_stop_boxed_4560_; lean_object* v_res_4561_; 
v_i_boxed_4559_ = lean_unbox_usize(v_i_4553_);
lean_dec(v_i_4553_);
v_stop_boxed_4560_ = lean_unbox_usize(v_stop_4554_);
lean_dec(v_stop_4554_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3(v_00_u03b1_4548_, v_00_u03b2_4549_, v_00_u03c3_4550_, v_f_4551_, v_as_4552_, v_i_boxed_4559_, v_stop_boxed_4560_, v_b_4555_, v___y_4556_, v___y_4557_);
v_res_4561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4561_, 0, _res.v0);
}
lean_dec(v___y_4557_);
lean_dec_ref(v___y_4556_);
lean_dec_ref(v_as_4552_);
return v_res_4561_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4(lean_object* v_00_u03c3_4562_, lean_object* v_00_u03b1_4563_, lean_object* v_00_u03b2_4564_, lean_object* v_f_4565_, lean_object* v_keys_4566_, lean_object* v_vals_4567_, lean_object* v_heq_4568_, lean_object* v_i_4569_, lean_object* v_acc_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(v_f_4565_, v_keys_4566_, v_vals_4567_, v_i_4569_, v_acc_4570_, v___y_4571_, v___y_4572_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03c3_4576_, lean_object* v_00_u03b1_4577_, lean_object* v_00_u03b2_4578_, lean_object* v_f_4579_, lean_object* v_keys_4580_, lean_object* v_vals_4581_, lean_object* v_heq_4582_, lean_object* v_i_4583_, lean_object* v_acc_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
lean_object* v_res_4588_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4(v_00_u03c3_4576_, v_00_u03b1_4577_, v_00_u03b2_4578_, v_f_4579_, v_keys_4580_, v_vals_4581_, v_heq_4582_, v_i_4583_, v_acc_4584_, v___y_4585_, v___y_4586_);
v_res_4588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4588_, 0, _res.v0);
}
lean_dec(v___y_4586_);
lean_dec_ref(v___y_4585_);
lean_dec_ref(v_vals_4581_);
lean_dec_ref(v_keys_4580_);
return v_res_4588_;
}
}
static lean_object* _init_l_Lean_Parser_mkParserAttributeImpl___auto__1(void){
_start:
{
lean_object* v___x_4589_; 
v___x_4589_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18);
return v___x_4589_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_mkParserAttributeImpl___lam__1(lean_object* v_catName_4590_, lean_object* v_declName_4591_, lean_object* v_stx_4592_, uint8_t v_attrKind_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_){
_start:
{
return l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(v_catName_4590_, v_declName_4591_, v_stx_4592_, v_attrKind_4593_, v___y_4594_, v___y_4595_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl___lam__1___boxed(lean_object* v_catName_4599_, lean_object* v_declName_4600_, lean_object* v_stx_4601_, lean_object* v_attrKind_4602_, lean_object* v___y_4603_, lean_object* v___y_4604_, lean_object* v___y_4605_){
_start:
{
uint8_t v_attrKind_boxed_4606_; lean_object* v_res_4607_; 
v_attrKind_boxed_4606_ = lean_unbox(v_attrKind_4602_);
{
struct lean_results_1 _res = l_Lean_Parser_mkParserAttributeImpl___lam__1(v_catName_4599_, v_declName_4600_, v_stx_4601_, v_attrKind_boxed_4606_, v___y_4603_, v___y_4604_);
v_res_4607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4607_, 0, _res.v0);
}
lean_dec(v___y_4604_);
lean_dec_ref(v___y_4603_);
return v_res_4607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl(lean_object* v_attrName_4609_, lean_object* v_catName_4610_, lean_object* v_ref_4611_){
_start:
{
lean_object* v___f_4612_; lean_object* v___f_4613_; lean_object* v___f_4614_; lean_object* v___x_4615_; uint8_t v___x_4616_; lean_object* v___x_4617_; lean_object* v___x_4618_; 
v___f_4612_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___f_4613_ = lean_alloc_closure((void*)(l_Lean_Parser_mkParserAttributeImpl___lam__1___boxed), 7, 1);
lean_closure_set(v___f_4613_, 0, v_catName_4610_);
lean_inc(v_attrName_4609_);
v___f_4614_ = lean_alloc_closure((void*)(l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed), 5, 1);
lean_closure_set(v___f_4614_, 0, v_attrName_4609_);
v___x_4615_ = ((lean_object*)(l_Lean_Parser_mkParserAttributeImpl___closed__0));
v___x_4616_ = 1;
v___x_4617_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4617_, 0, v_ref_4611_);
lean_ctor_set(v___x_4617_, 1, v_attrName_4609_);
lean_ctor_set(v___x_4617_, 2, v___x_4615_);
lean_ctor_set_uint8(v___x_4617_, sizeof(void*)*3, v___x_4616_);
v___x_4618_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4618_, 0, v___x_4617_);
lean_ctor_set(v___x_4618_, 1, v___f_4613_);
lean_ctor_set(v___x_4618_, 2, v___f_4614_);
lean_ctor_set(v___x_4618_, 3, v___f_4612_);
return v___x_4618_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinDynamicParserAttribute___auto__1(void){
_start:
{
lean_object* v___x_4619_; 
v___x_4619_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18);
return v___x_4619_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerBuiltinDynamicParserAttribute(lean_object* v_attrName_4620_, lean_object* v_catName_4621_, lean_object* v_ref_4622_){
_start:
{
lean_object* v___x_4624_; 
v___x_4624_ = l_Lean_Parser_mkParserAttributeImpl(v_attrName_4620_, v_catName_4621_, v_ref_4622_);
return l_Lean_registerBuiltinAttribute(v___x_4624_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinDynamicParserAttribute___boxed(lean_object* v_attrName_4627_, lean_object* v_catName_4628_, lean_object* v_ref_4629_, lean_object* v_a_4630_){
_start:
{
lean_object* v_res_4631_; 
{
struct lean_results_1 _res = l_Lean_Parser_registerBuiltinDynamicParserAttribute(v_attrName_4627_, v_catName_4628_, v_ref_4629_);
v_res_4631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4631_, 0, _res.v0);
}
return v_res_4631_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_(lean_object* v_ref_4635_, lean_object* v_args_4636_){
_start:
{
if (lean_obj_tag(v_args_4636_) == 1)
{
lean_object* v_head_4639_; 
v_head_4639_ = lean_ctor_get(v_args_4636_, 0);
lean_inc(v_head_4639_);
if (lean_obj_tag(v_head_4639_) == 2)
{
lean_object* v_tail_4640_; 
v_tail_4640_ = lean_ctor_get(v_args_4636_, 1);
lean_inc(v_tail_4640_);
lean_dec_ref_known(v_args_4636_, 2);
if (lean_obj_tag(v_tail_4640_) == 1)
{
lean_object* v_head_4641_; 
v_head_4641_ = lean_ctor_get(v_tail_4640_, 0);
lean_inc(v_head_4641_);
if (lean_obj_tag(v_head_4641_) == 2)
{
lean_object* v_tail_4642_; 
v_tail_4642_ = lean_ctor_get(v_tail_4640_, 1);
lean_inc(v_tail_4642_);
lean_dec_ref_known(v_tail_4640_, 2);
if (lean_obj_tag(v_tail_4642_) == 0)
{
lean_object* v_v_4643_; lean_object* v_v_4644_; lean_object* v___x_4645_; uint8_t v_tag_4646_; 
v_v_4643_ = lean_ctor_get(v_head_4639_, 0);
lean_inc(v_v_4643_);
lean_dec_ref_known(v_head_4639_, 1);
v_v_4644_ = lean_ctor_get(v_head_4641_, 0);
lean_inc(v_v_4644_);
lean_dec_ref_known(v_head_4641_, 1);
v___x_4645_ = l_Lean_Parser_mkParserAttributeImpl(v_v_4643_, v_v_4644_, v_ref_4635_);
v_tag_4646_ = 1;
struct lean_results_1 _res = {v___x_4645_, v_tag_4646_};
return _res;
}
else
{
lean_dec_ref_known(v_head_4641_, 1);
lean_dec(v_tail_4642_);
lean_dec_ref_known(v_head_4639_, 1);
lean_dec(v_ref_4635_);
goto v___jp_4637_;
}
}
else
{
lean_dec_ref_known(v_tail_4640_, 2);
lean_dec(v_head_4641_);
lean_dec_ref_known(v_head_4639_, 1);
lean_dec(v_ref_4635_);
goto v___jp_4637_;
}
}
else
{
lean_dec_ref_known(v_head_4639_, 1);
lean_dec(v_tail_4640_);
lean_dec(v_ref_4635_);
goto v___jp_4637_;
}
}
else
{
lean_dec_ref_known(v_args_4636_, 2);
lean_dec(v_head_4639_);
lean_dec(v_ref_4635_);
goto v___jp_4637_;
}
}
else
{
lean_dec(v_args_4636_);
lean_dec(v_ref_4635_);
goto v___jp_4637_;
}
v___jp_4637_:
{
lean_object* v___x_4638_; 
v___x_4638_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4638_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4638_);
lean_dec_ref(v___x_4638_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2____boxed(lean_object* v_ref_4647_, lean_object* v_args_4648_){
_start:
{
lean_object* v_res_4649_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_(v_ref_4647_, v_args_4648_);
v_res_4649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4649_, 0, _res.v0);
}
return v_res_4649_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4655_; lean_object* v___x_4656_; 
v___f_4655_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_));
v___x_4656_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_));
return l_Lean_registerAttributeImplBuilder(v___x_4656_, v___f_4655_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2____boxed(lean_object* v_a_4659_){
_start:
{
lean_object* v_res_4660_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_();
v_res_4660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4660_, 0, _res.v0);
}
return v_res_4660_;
}
}
static lean_object* _init_l_Lean_Parser_registerParserCategory___auto__1(void){
_start:
{
lean_object* v___x_4661_; 
v___x_4661_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18);
return v___x_4661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_registerParserCategory(lean_object* v_env_4662_, lean_object* v_attrName_4663_, lean_object* v_catName_4664_, uint8_t v_behavior_4665_, lean_object* v_ref_4666_){
_start:
{
lean_object* v___x_4668_; lean_object* v___y_4669_; uint8_t v___y_4670_; 
lean_inc(v_ref_4666_);
lean_inc(v_catName_4664_);
{
struct lean_results_1 _res = l_Lean_Parser_addParserCategory(v_env_4662_, v_catName_4664_, v_ref_4666_, v_behavior_4665_);
v___x_4668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4668_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_4668_);
v___y_4669_ = _res.v0;
v___y_4670_ = _res.v1;
}
if (v___y_4670_ == 0)
{
lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; 
v___x_4671_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_));
v___x_4672_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4672_, 0, v_attrName_4663_);
v___x_4673_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4673_, 0, v_catName_4664_);
v___x_4674_ = lean_box(0);
v___x_4675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4675_, 0, v___x_4673_);
lean_ctor_set(v___x_4675_, 1, v___x_4674_);
v___x_4676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4676_, 0, v___x_4672_);
lean_ctor_set(v___x_4676_, 1, v___x_4675_);
return l_Lean_registerAttributeOfBuilder(v___y_4669_, v___x_4671_, v_ref_4666_, v___x_4676_);
}
else
{
lean_dec(v_ref_4666_);
lean_dec(v_catName_4664_);
lean_dec(v_attrName_4663_);
struct lean_results_1 _res = {v___y_4669_, v___y_4670_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserCategory___boxed(lean_object* v_env_4679_, lean_object* v_attrName_4680_, lean_object* v_catName_4681_, lean_object* v_behavior_4682_, lean_object* v_ref_4683_, lean_object* v_a_4684_){
_start:
{
uint8_t v_behavior_boxed_4685_; lean_object* v_res_4686_; 
v_behavior_boxed_4685_ = lean_unbox(v_behavior_4682_);
{
struct lean_results_1 _res = l_Lean_Parser_registerParserCategory(v_env_4679_, v_attrName_4680_, v_catName_4681_, v_behavior_boxed_4685_, v_ref_4683_);
v_res_4686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4686_, 0, _res.v0);
}
return v_res_4686_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4709_; lean_object* v___x_4710_; uint8_t v___x_4711_; lean_object* v___x_4712_; 
v___x_4709_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_));
v___x_4710_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_));
v___x_4711_ = 0;
v___x_4712_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_));
return l_Lean_Parser_registerBuiltinParserAttribute(v___x_4709_, v___x_4710_, v___x_4711_, v___x_4712_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2____boxed(lean_object* v_a_4715_){
_start:
{
lean_object* v_res_4716_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_();
v_res_4716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4716_, 0, _res.v0);
}
return v_res_4716_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; 
v___x_4722_ = lean_unsigned_to_nat(3431364690u);
v___x_4723_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4724_ = l_Lean_Name_num___override(v___x_4723_, v___x_4722_);
return v___x_4724_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; 
v___x_4725_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4726_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_);
v___x_4727_ = l_Lean_Name_str___override(v___x_4726_, v___x_4725_);
return v___x_4727_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; 
v___x_4728_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4729_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_);
v___x_4730_ = l_Lean_Name_str___override(v___x_4729_, v___x_4728_);
return v___x_4730_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; 
v___x_4731_ = lean_unsigned_to_nat(2u);
v___x_4732_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_);
v___x_4733_ = l_Lean_Name_num___override(v___x_4732_, v___x_4731_);
return v___x_4733_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4735_; lean_object* v___x_4736_; lean_object* v___x_4737_; 
v___x_4735_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_));
v___x_4736_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_));
v___x_4737_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_);
return l_Lean_Parser_registerBuiltinDynamicParserAttribute(v___x_4735_, v___x_4736_, v___x_4737_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2____boxed(lean_object* v_a_4740_){
_start:
{
lean_object* v_res_4741_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_();
v_res_4741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4741_, 0, _res.v0);
}
return v_res_4741_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; 
v___x_4751_ = lean_unsigned_to_nat(2342493449u);
v___x_4752_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4753_ = l_Lean_Name_num___override(v___x_4752_, v___x_4751_);
return v___x_4753_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; 
v___x_4754_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4755_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_);
v___x_4756_ = l_Lean_Name_str___override(v___x_4755_, v___x_4754_);
return v___x_4756_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4757_; lean_object* v___x_4758_; lean_object* v___x_4759_; 
v___x_4757_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4758_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_);
v___x_4759_ = l_Lean_Name_str___override(v___x_4758_, v___x_4757_);
return v___x_4759_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4762_; 
v___x_4760_ = lean_unsigned_to_nat(2u);
v___x_4761_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_);
v___x_4762_ = l_Lean_Name_num___override(v___x_4761_, v___x_4760_);
return v___x_4762_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4764_; lean_object* v___x_4765_; uint8_t v___x_4766_; lean_object* v___x_4767_; 
v___x_4764_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_));
v___x_4765_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_));
v___x_4766_ = 0;
v___x_4767_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_);
return l_Lean_Parser_registerBuiltinParserAttribute(v___x_4764_, v___x_4765_, v___x_4766_, v___x_4767_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2____boxed(lean_object* v_a_4770_){
_start:
{
lean_object* v_res_4771_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_();
v_res_4771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4771_, 0, _res.v0);
}
return v_res_4771_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4777_; lean_object* v___x_4778_; lean_object* v___x_4779_; 
v___x_4777_ = lean_unsigned_to_nat(3226070615u);
v___x_4778_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4779_ = l_Lean_Name_num___override(v___x_4778_, v___x_4777_);
return v___x_4779_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; 
v___x_4780_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4781_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_);
v___x_4782_ = l_Lean_Name_str___override(v___x_4781_, v___x_4780_);
return v___x_4782_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; 
v___x_4783_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4784_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_);
v___x_4785_ = l_Lean_Name_str___override(v___x_4784_, v___x_4783_);
return v___x_4785_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; 
v___x_4786_ = lean_unsigned_to_nat(2u);
v___x_4787_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_);
v___x_4788_ = l_Lean_Name_num___override(v___x_4787_, v___x_4786_);
return v___x_4788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; 
v___x_4790_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_));
v___x_4791_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_));
v___x_4792_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_);
return l_Lean_Parser_registerBuiltinDynamicParserAttribute(v___x_4790_, v___x_4791_, v___x_4792_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2____boxed(lean_object* v_a_4795_){
_start:
{
lean_object* v_res_4796_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_();
v_res_4796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4796_, 0, _res.v0);
}
return v_res_4796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_commandParser(lean_object* v_rbp_4797_){
_start:
{
lean_object* v___x_4798_; lean_object* v___x_4799_; 
v___x_4798_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_));
v___x_4799_ = l_Lean_Parser_categoryParser(v___x_4798_, v_rbp_4797_);
return v___x_4799_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0(uint8_t v_addOpenSimple_4800_, lean_object* v_x_4801_, lean_object* v_x_4802_){
_start:
{
if (!lean_is_scalar(v_x_4802_))
{
lean_object* v_head_4803_; lean_object* v_tail_4804_; lean_object* v___x_4806_; uint8_t v_isShared_4807_; uint8_t v_isSharedCheck_4827_; 
v_head_4803_ = lean_ctor_get(v_x_4802_, 0);
v_tail_4804_ = lean_ctor_get(v_x_4802_, 1);
v_isSharedCheck_4827_ = !lean_is_exclusive(v_x_4802_);
if (v_isSharedCheck_4827_ == 0)
{
v___x_4806_ = v_x_4802_;
v_isShared_4807_ = v_isSharedCheck_4827_;
goto v_resetjp_4805_;
}
else
{
lean_inc(v_tail_4804_);
lean_inc(v_head_4803_);
lean_dec(v_x_4802_);
v___x_4806_ = lean_box(0);
v_isShared_4807_ = v_isSharedCheck_4827_;
goto v_resetjp_4805_;
}
v_resetjp_4805_:
{
lean_object* v_fst_4808_; lean_object* v_snd_4809_; lean_object* v___x_4811_; uint8_t v_isShared_4812_; uint8_t v_isSharedCheck_4826_; 
v_fst_4808_ = lean_ctor_get(v_x_4801_, 0);
v_snd_4809_ = lean_ctor_get(v_x_4801_, 1);
v_isSharedCheck_4826_ = !lean_is_exclusive(v_x_4801_);
if (v_isSharedCheck_4826_ == 0)
{
v___x_4811_ = v_x_4801_;
v_isShared_4812_ = v_isSharedCheck_4826_;
goto v_resetjp_4810_;
}
else
{
lean_inc(v_snd_4809_);
lean_inc(v_fst_4808_);
lean_dec(v_x_4801_);
v___x_4811_ = lean_box(0);
v_isShared_4812_ = v_isSharedCheck_4826_;
goto v_resetjp_4810_;
}
v_resetjp_4810_:
{
lean_object* v___y_4814_; 
if (v_addOpenSimple_4800_ == 0)
{
lean_del_object(v___x_4806_);
v___y_4814_ = v_snd_4809_;
goto v___jp_4813_;
}
else
{
lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4824_; 
v___x_4821_ = lean_box(0);
lean_inc(v_head_4803_);
v___x_4822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4822_, 0, v_head_4803_);
lean_ctor_set(v___x_4822_, 1, v___x_4821_);
if (v_isShared_4807_ == 0)
{
lean_ctor_set(v___x_4806_, 1, v_snd_4809_);
lean_ctor_set(v___x_4806_, 0, v___x_4822_);
v___x_4824_ = v___x_4806_;
goto v_reusejp_4823_;
}
else
{
lean_object* v_reuseFailAlloc_4825_; 
v_reuseFailAlloc_4825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4825_, 0, v___x_4822_);
lean_ctor_set(v_reuseFailAlloc_4825_, 1, v_snd_4809_);
v___x_4824_ = v_reuseFailAlloc_4825_;
goto v_reusejp_4823_;
}
v_reusejp_4823_:
{
v___y_4814_ = v___x_4824_;
goto v___jp_4813_;
}
}
v___jp_4813_:
{
lean_object* v___x_4815_; lean_object* v_env_4816_; lean_object* v___x_4818_; 
v___x_4815_ = l_Lean_Parser_parserExtension;
v_env_4816_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v___x_4815_, v_fst_4808_, v_head_4803_);
if (v_isShared_4812_ == 0)
{
lean_ctor_set(v___x_4811_, 1, v___y_4814_);
lean_ctor_set(v___x_4811_, 0, v_env_4816_);
v___x_4818_ = v___x_4811_;
goto v_reusejp_4817_;
}
else
{
lean_object* v_reuseFailAlloc_4820_; 
v_reuseFailAlloc_4820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4820_, 0, v_env_4816_);
lean_ctor_set(v_reuseFailAlloc_4820_, 1, v___y_4814_);
v___x_4818_ = v_reuseFailAlloc_4820_;
goto v_reusejp_4817_;
}
v_reusejp_4817_:
{
v_x_4801_ = v___x_4818_;
v_x_4802_ = v_tail_4804_;
goto _start;
}
}
}
}
}
else
{
return v_x_4801_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0___boxed(lean_object* v_addOpenSimple_4828_, lean_object* v_x_4829_, lean_object* v_x_4830_){
_start:
{
uint8_t v_addOpenSimple_boxed_4831_; lean_object* v_res_4832_; 
v_addOpenSimple_boxed_4831_ = lean_unbox(v_addOpenSimple_4828_);
v_res_4832_ = l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0(v_addOpenSimple_boxed_4831_, v_x_4829_, v_x_4830_);
return v_res_4832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1(uint8_t v_addOpenSimple_4833_, lean_object* v_as_4834_, size_t v_i_4835_, size_t v_stop_4836_, lean_object* v_b_4837_){
_start:
{
uint8_t v___x_4838_; 
v___x_4838_ = lean_usize_dec_eq(v_i_4835_, v_stop_4836_);
if (v___x_4838_ == 0)
{
lean_object* v_toParserModuleContext_4839_; lean_object* v_toInputContext_4840_; lean_object* v_toCacheableParserContext_4841_; lean_object* v_tokens_4842_; lean_object* v___x_4844_; uint8_t v_isShared_4845_; uint8_t v_isSharedCheck_4869_; 
v_toParserModuleContext_4839_ = lean_ctor_get(v_b_4837_, 1);
v_toInputContext_4840_ = lean_ctor_get(v_b_4837_, 0);
v_toCacheableParserContext_4841_ = lean_ctor_get(v_b_4837_, 2);
v_tokens_4842_ = lean_ctor_get(v_b_4837_, 3);
v_isSharedCheck_4869_ = !lean_is_exclusive(v_b_4837_);
if (v_isSharedCheck_4869_ == 0)
{
v___x_4844_ = v_b_4837_;
v_isShared_4845_ = v_isSharedCheck_4869_;
goto v_resetjp_4843_;
}
else
{
lean_inc(v_tokens_4842_);
lean_inc(v_toCacheableParserContext_4841_);
lean_inc(v_toParserModuleContext_4839_);
lean_inc(v_toInputContext_4840_);
lean_dec(v_b_4837_);
v___x_4844_ = lean_box(0);
v_isShared_4845_ = v_isSharedCheck_4869_;
goto v_resetjp_4843_;
}
v_resetjp_4843_:
{
lean_object* v_env_4846_; lean_object* v_options_4847_; lean_object* v_currNamespace_4848_; lean_object* v_openDecls_4849_; lean_object* v___x_4851_; uint8_t v_isShared_4852_; uint8_t v_isSharedCheck_4868_; 
v_env_4846_ = lean_ctor_get(v_toParserModuleContext_4839_, 0);
v_options_4847_ = lean_ctor_get(v_toParserModuleContext_4839_, 1);
v_currNamespace_4848_ = lean_ctor_get(v_toParserModuleContext_4839_, 2);
v_openDecls_4849_ = lean_ctor_get(v_toParserModuleContext_4839_, 3);
v_isSharedCheck_4868_ = !lean_is_exclusive(v_toParserModuleContext_4839_);
if (v_isSharedCheck_4868_ == 0)
{
v___x_4851_ = v_toParserModuleContext_4839_;
v_isShared_4852_ = v_isSharedCheck_4868_;
goto v_resetjp_4850_;
}
else
{
lean_inc(v_openDecls_4849_);
lean_inc(v_currNamespace_4848_);
lean_inc(v_options_4847_);
lean_inc(v_env_4846_);
lean_dec(v_toParserModuleContext_4839_);
v___x_4851_ = lean_box(0);
v_isShared_4852_ = v_isSharedCheck_4868_;
goto v_resetjp_4850_;
}
v_resetjp_4850_:
{
lean_object* v___x_4853_; lean_object* v_nss_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; lean_object* v_fst_4857_; lean_object* v_snd_4858_; lean_object* v___x_4860_; 
v___x_4853_ = lean_array_uget_borrowed(v_as_4834_, v_i_4835_);
lean_inc(v___x_4853_);
lean_inc(v_openDecls_4849_);
lean_inc(v_currNamespace_4848_);
v_nss_4854_ = l_Lean_ResolveName_resolveNamespace(v_env_4846_, v_currNamespace_4848_, v_openDecls_4849_, v___x_4853_);
v___x_4855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4855_, 0, v_env_4846_);
lean_ctor_set(v___x_4855_, 1, v_openDecls_4849_);
v___x_4856_ = l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0(v_addOpenSimple_4833_, v___x_4855_, v_nss_4854_);
v_fst_4857_ = lean_ctor_get(v___x_4856_, 0);
lean_inc(v_fst_4857_);
v_snd_4858_ = lean_ctor_get(v___x_4856_, 1);
lean_inc(v_snd_4858_);
lean_dec_ref(v___x_4856_);
if (v_isShared_4852_ == 0)
{
lean_ctor_set(v___x_4851_, 3, v_snd_4858_);
lean_ctor_set(v___x_4851_, 0, v_fst_4857_);
v___x_4860_ = v___x_4851_;
goto v_reusejp_4859_;
}
else
{
lean_object* v_reuseFailAlloc_4867_; 
v_reuseFailAlloc_4867_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4867_, 0, v_fst_4857_);
lean_ctor_set(v_reuseFailAlloc_4867_, 1, v_options_4847_);
lean_ctor_set(v_reuseFailAlloc_4867_, 2, v_currNamespace_4848_);
lean_ctor_set(v_reuseFailAlloc_4867_, 3, v_snd_4858_);
v___x_4860_ = v_reuseFailAlloc_4867_;
goto v_reusejp_4859_;
}
v_reusejp_4859_:
{
lean_object* v___x_4862_; 
if (v_isShared_4845_ == 0)
{
lean_ctor_set(v___x_4844_, 1, v___x_4860_);
v___x_4862_ = v___x_4844_;
goto v_reusejp_4861_;
}
else
{
lean_object* v_reuseFailAlloc_4866_; 
v_reuseFailAlloc_4866_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4866_, 0, v_toInputContext_4840_);
lean_ctor_set(v_reuseFailAlloc_4866_, 1, v___x_4860_);
lean_ctor_set(v_reuseFailAlloc_4866_, 2, v_toCacheableParserContext_4841_);
lean_ctor_set(v_reuseFailAlloc_4866_, 3, v_tokens_4842_);
v___x_4862_ = v_reuseFailAlloc_4866_;
goto v_reusejp_4861_;
}
v_reusejp_4861_:
{
size_t v___x_4863_; size_t v___x_4864_; 
v___x_4863_ = ((size_t)1ULL);
v___x_4864_ = lean_usize_add(v_i_4835_, v___x_4863_);
v_i_4835_ = v___x_4864_;
v_b_4837_ = v___x_4862_;
goto _start;
}
}
}
}
}
else
{
return v_b_4837_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1___boxed(lean_object* v_addOpenSimple_4870_, lean_object* v_as_4871_, lean_object* v_i_4872_, lean_object* v_stop_4873_, lean_object* v_b_4874_){
_start:
{
uint8_t v_addOpenSimple_boxed_4875_; size_t v_i_boxed_4876_; size_t v_stop_boxed_4877_; lean_object* v_res_4878_; 
v_addOpenSimple_boxed_4875_ = lean_unbox(v_addOpenSimple_4870_);
v_i_boxed_4876_ = lean_unbox_usize(v_i_4872_);
lean_dec(v_i_4872_);
v_stop_boxed_4877_ = lean_unbox_usize(v_stop_4873_);
lean_dec(v_stop_4873_);
v_res_4878_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1(v_addOpenSimple_boxed_4875_, v_as_4871_, v_i_boxed_4876_, v_stop_boxed_4877_, v_b_4874_);
lean_dec_ref(v_as_4871_);
return v_res_4878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0(lean_object* v___x_4879_, lean_object* v_ids_4880_, uint8_t v_addOpenSimple_4881_, lean_object* v_c_4882_){
_start:
{
lean_object* v___y_4884_; lean_object* v___x_4904_; lean_object* v___x_4905_; uint8_t v___x_4906_; 
v___x_4904_ = lean_unsigned_to_nat(0u);
v___x_4905_ = lean_array_get_size(v_ids_4880_);
v___x_4906_ = lean_nat_dec_lt(v___x_4904_, v___x_4905_);
if (v___x_4906_ == 0)
{
v___y_4884_ = v_c_4882_;
goto v___jp_4883_;
}
else
{
size_t v___x_4907_; size_t v___x_4908_; lean_object* v___x_4909_; 
v___x_4907_ = ((size_t)0ULL);
v___x_4908_ = lean_usize_of_nat(v___x_4905_);
v___x_4909_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1(v_addOpenSimple_4881_, v_ids_4880_, v___x_4907_, v___x_4908_, v_c_4882_);
v___y_4884_ = v___x_4909_;
goto v___jp_4883_;
}
v___jp_4883_:
{
lean_object* v_toParserModuleContext_4885_; lean_object* v_toInputContext_4886_; lean_object* v_toCacheableParserContext_4887_; lean_object* v___x_4889_; uint8_t v_isShared_4890_; uint8_t v_isSharedCheck_4902_; 
v_toParserModuleContext_4885_ = lean_ctor_get(v___y_4884_, 1);
v_toInputContext_4886_ = lean_ctor_get(v___y_4884_, 0);
v_toCacheableParserContext_4887_ = lean_ctor_get(v___y_4884_, 2);
v_isSharedCheck_4902_ = !lean_is_exclusive(v___y_4884_);
if (v_isSharedCheck_4902_ == 0)
{
lean_object* v_unused_4903_; 
v_unused_4903_ = lean_ctor_get(v___y_4884_, 3);
lean_dec(v_unused_4903_);
v___x_4889_ = v___y_4884_;
v_isShared_4890_ = v_isSharedCheck_4902_;
goto v_resetjp_4888_;
}
else
{
lean_inc(v_toCacheableParserContext_4887_);
lean_inc(v_toParserModuleContext_4885_);
lean_inc(v_toInputContext_4886_);
lean_dec(v___y_4884_);
v___x_4889_ = lean_box(0);
v_isShared_4890_ = v_isSharedCheck_4902_;
goto v_resetjp_4888_;
}
v_resetjp_4888_:
{
lean_object* v_env_4891_; lean_object* v___x_4892_; lean_object* v_ext_4893_; lean_object* v_toEnvExtension_4894_; lean_object* v_asyncMode_4895_; uint8_t v___x_4896_; lean_object* v___x_4897_; lean_object* v_tokens_4898_; lean_object* v___x_4900_; 
v_env_4891_ = lean_ctor_get(v_toParserModuleContext_4885_, 0);
v___x_4892_ = l_Lean_Parser_parserExtension;
v_ext_4893_ = lean_ctor_get(v___x_4892_, 1);
v_toEnvExtension_4894_ = lean_ctor_get(v_ext_4893_, 0);
v_asyncMode_4895_ = lean_ctor_get(v_toEnvExtension_4894_, 2);
v___x_4896_ = 0;
v___x_4897_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_4879_, v___x_4892_, v_env_4891_, v_asyncMode_4895_, v___x_4896_);
v_tokens_4898_ = lean_ctor_get(v___x_4897_, 0);
lean_inc_ref(v_tokens_4898_);
lean_dec(v___x_4897_);
if (v_isShared_4890_ == 0)
{
lean_ctor_set(v___x_4889_, 3, v_tokens_4898_);
v___x_4900_ = v___x_4889_;
goto v_reusejp_4899_;
}
else
{
lean_object* v_reuseFailAlloc_4901_; 
v_reuseFailAlloc_4901_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4901_, 0, v_toInputContext_4886_);
lean_ctor_set(v_reuseFailAlloc_4901_, 1, v_toParserModuleContext_4885_);
lean_ctor_set(v_reuseFailAlloc_4901_, 2, v_toCacheableParserContext_4887_);
lean_ctor_set(v_reuseFailAlloc_4901_, 3, v_tokens_4898_);
v___x_4900_ = v_reuseFailAlloc_4901_;
goto v_reusejp_4899_;
}
v_reusejp_4899_:
{
return v___x_4900_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0___boxed(lean_object* v___x_4910_, lean_object* v_ids_4911_, lean_object* v_addOpenSimple_4912_, lean_object* v_c_4913_){
_start:
{
uint8_t v_addOpenSimple_boxed_4914_; lean_object* v_res_4915_; 
v_addOpenSimple_boxed_4914_ = lean_unbox(v_addOpenSimple_4912_);
v_res_4915_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0(v___x_4910_, v_ids_4911_, v_addOpenSimple_boxed_4914_, v_c_4913_);
lean_dec_ref(v_ids_4911_);
lean_dec_ref(v___x_4910_);
return v_res_4915_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(lean_object* v_ids_4916_, uint8_t v_addOpenSimple_4917_, lean_object* v_p_4918_, lean_object* v_a_4919_, lean_object* v_a_4920_){
_start:
{
lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___f_4923_; lean_object* v___x_4924_; 
v___x_4921_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_4922_ = lean_box(v_addOpenSimple_4917_);
v___f_4923_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0___boxed), 4, 3);
lean_closure_set(v___f_4923_, 0, v___x_4921_);
lean_closure_set(v___f_4923_, 1, v_ids_4916_);
lean_closure_set(v___f_4923_, 2, v___x_4922_);
v___x_4924_ = l_Lean_Parser_adaptUncacheableContextFn(v___f_4923_, v_p_4918_, v_a_4919_, v_a_4920_);
return v___x_4924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___boxed(lean_object* v_ids_4925_, lean_object* v_addOpenSimple_4926_, lean_object* v_p_4927_, lean_object* v_a_4928_, lean_object* v_a_4929_){
_start:
{
uint8_t v_addOpenSimple_boxed_4930_; lean_object* v_res_4931_; 
v_addOpenSimple_boxed_4930_ = lean_unbox(v_addOpenSimple_4926_);
v_res_4931_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(v_ids_4925_, v_addOpenSimple_boxed_4930_, v_p_4927_, v_a_4928_, v_a_4929_);
return v_res_4931_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(size_t v_sz_4932_, size_t v_i_4933_, lean_object* v_bs_4934_){
_start:
{
uint8_t v___x_4935_; 
v___x_4935_ = lean_usize_dec_lt(v_i_4933_, v_sz_4932_);
if (v___x_4935_ == 0)
{
return v_bs_4934_;
}
else
{
lean_object* v_v_4936_; lean_object* v___x_4937_; lean_object* v_bs_x27_4938_; lean_object* v___x_4939_; size_t v___x_4940_; size_t v___x_4941_; lean_object* v___x_4942_; 
v_v_4936_ = lean_array_uget(v_bs_4934_, v_i_4933_);
v___x_4937_ = lean_unsigned_to_nat(0u);
v_bs_x27_4938_ = lean_array_uset(v_bs_4934_, v_i_4933_, v___x_4937_);
v___x_4939_ = l_Lean_Syntax_getId(v_v_4936_);
lean_dec(v_v_4936_);
v___x_4940_ = ((size_t)1ULL);
v___x_4941_ = lean_usize_add(v_i_4933_, v___x_4940_);
v___x_4942_ = lean_array_uset(v_bs_x27_4938_, v_i_4933_, v___x_4939_);
v_i_4933_ = v___x_4941_;
v_bs_4934_ = v___x_4942_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0___boxed(lean_object* v_sz_4944_, lean_object* v_i_4945_, lean_object* v_bs_4946_){
_start:
{
size_t v_sz_boxed_4947_; size_t v_i_boxed_4948_; lean_object* v_res_4949_; 
v_sz_boxed_4947_ = lean_unbox_usize(v_sz_4944_);
lean_dec(v_sz_4944_);
v_i_boxed_4948_ = lean_unbox_usize(v_i_4945_);
lean_dec(v_i_4945_);
v_res_4949_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(v_sz_boxed_4947_, v_i_boxed_4948_, v_bs_4946_);
return v_res_4949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDeclFnCore(lean_object* v_openDeclStx_4963_, lean_object* v_p_4964_, lean_object* v_c_4965_, lean_object* v_s_4966_){
_start:
{
lean_object* v___x_4967_; lean_object* v___x_4968_; uint8_t v___x_4969_; 
lean_inc(v_openDeclStx_4963_);
v___x_4967_ = l_Lean_Syntax_getKind(v_openDeclStx_4963_);
v___x_4968_ = ((lean_object*)(l_Lean_Parser_withOpenDeclFnCore___closed__2));
v___x_4969_ = lean_name_eq(v___x_4967_, v___x_4968_);
if (v___x_4969_ == 0)
{
lean_object* v___x_4970_; uint8_t v___x_4971_; 
v___x_4970_ = ((lean_object*)(l_Lean_Parser_withOpenDeclFnCore___closed__4));
v___x_4971_ = lean_name_eq(v___x_4967_, v___x_4970_);
lean_dec(v___x_4967_);
if (v___x_4971_ == 0)
{
lean_object* v___x_4972_; 
lean_dec(v_openDeclStx_4963_);
v___x_4972_ = lean_apply_2(v_p_4964_, v_c_4965_, v_s_4966_);
return v___x_4972_;
}
else
{
lean_object* v___x_4973_; lean_object* v___x_4974_; lean_object* v___x_4975_; size_t v_sz_4976_; size_t v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; 
v___x_4973_ = lean_unsigned_to_nat(1u);
v___x_4974_ = l_Lean_Syntax_getArg(v_openDeclStx_4963_, v___x_4973_);
lean_dec(v_openDeclStx_4963_);
v___x_4975_ = l_Lean_Syntax_getArgs(v___x_4974_);
lean_dec(v___x_4974_);
v_sz_4976_ = lean_array_size(v___x_4975_);
v___x_4977_ = ((size_t)0ULL);
v___x_4978_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(v_sz_4976_, v___x_4977_, v___x_4975_);
v___x_4979_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(v___x_4978_, v___x_4969_, v_p_4964_, v_c_4965_, v_s_4966_);
return v___x_4979_;
}
}
else
{
lean_object* v___x_4980_; lean_object* v___x_4981_; lean_object* v___x_4982_; size_t v_sz_4983_; size_t v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; 
lean_dec(v___x_4967_);
v___x_4980_ = lean_unsigned_to_nat(0u);
v___x_4981_ = l_Lean_Syntax_getArg(v_openDeclStx_4963_, v___x_4980_);
lean_dec(v_openDeclStx_4963_);
v___x_4982_ = l_Lean_Syntax_getArgs(v___x_4981_);
lean_dec(v___x_4981_);
v_sz_4983_ = lean_array_size(v___x_4982_);
v___x_4984_ = ((size_t)0ULL);
v___x_4985_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(v_sz_4983_, v___x_4984_, v___x_4982_);
v___x_4986_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(v___x_4985_, v___x_4969_, v_p_4964_, v_c_4965_, v_s_4966_);
return v___x_4986_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenFn(lean_object* v_p_4993_, lean_object* v_c_4994_, lean_object* v_s_4995_){
_start:
{
lean_object* v_stxStack_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; uint8_t v___x_4999_; 
v_stxStack_4996_ = lean_ctor_get(v_s_4995_, 0);
v___x_4997_ = lean_unsigned_to_nat(0u);
v___x_4998_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_4996_);
v___x_4999_ = lean_nat_dec_lt(v___x_4997_, v___x_4998_);
lean_dec(v___x_4998_);
if (v___x_4999_ == 0)
{
lean_object* v___x_5000_; 
v___x_5000_ = lean_apply_2(v_p_4993_, v_c_4994_, v_s_4995_);
return v___x_5000_;
}
else
{
lean_object* v_stx_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; uint8_t v___x_5004_; 
v_stx_5001_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_4996_);
lean_inc(v_stx_5001_);
v___x_5002_ = l_Lean_Syntax_getKind(v_stx_5001_);
v___x_5003_ = ((lean_object*)(l_Lean_Parser_withOpenFn___closed__1));
v___x_5004_ = lean_name_eq(v___x_5002_, v___x_5003_);
lean_dec(v___x_5002_);
if (v___x_5004_ == 0)
{
lean_object* v___x_5005_; 
lean_dec(v_stx_5001_);
v___x_5005_ = lean_apply_2(v_p_4993_, v_c_4994_, v_s_4995_);
return v___x_5005_;
}
else
{
lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; 
v___x_5006_ = lean_unsigned_to_nat(1u);
v___x_5007_ = l_Lean_Syntax_getArg(v_stx_5001_, v___x_5006_);
lean_dec(v_stx_5001_);
v___x_5008_ = l_Lean_Parser_withOpenDeclFnCore(v___x_5007_, v_p_4993_, v_c_4994_, v_s_4995_);
return v___x_5008_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpen(lean_object* v_p_5009_){
_start:
{
lean_object* v_info_5010_; lean_object* v_fn_5011_; lean_object* v___x_5013_; uint8_t v_isShared_5014_; uint8_t v_isSharedCheck_5019_; 
v_info_5010_ = lean_ctor_get(v_p_5009_, 0);
v_fn_5011_ = lean_ctor_get(v_p_5009_, 1);
v_isSharedCheck_5019_ = !lean_is_exclusive(v_p_5009_);
if (v_isSharedCheck_5019_ == 0)
{
v___x_5013_ = v_p_5009_;
v_isShared_5014_ = v_isSharedCheck_5019_;
goto v_resetjp_5012_;
}
else
{
lean_inc(v_fn_5011_);
lean_inc(v_info_5010_);
lean_dec(v_p_5009_);
v___x_5013_ = lean_box(0);
v_isShared_5014_ = v_isSharedCheck_5019_;
goto v_resetjp_5012_;
}
v_resetjp_5012_:
{
lean_object* v___x_5015_; lean_object* v___x_5017_; 
v___x_5015_ = lean_alloc_closure((void*)(l_Lean_Parser_withOpenFn), 3, 1);
lean_closure_set(v___x_5015_, 0, v_fn_5011_);
if (v_isShared_5014_ == 0)
{
lean_ctor_set(v___x_5013_, 1, v___x_5015_);
v___x_5017_ = v___x_5013_;
goto v_reusejp_5016_;
}
else
{
lean_object* v_reuseFailAlloc_5018_; 
v_reuseFailAlloc_5018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5018_, 0, v_info_5010_);
lean_ctor_set(v_reuseFailAlloc_5018_, 1, v___x_5015_);
v___x_5017_ = v_reuseFailAlloc_5018_;
goto v_reusejp_5016_;
}
v_reusejp_5016_:
{
return v___x_5017_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDeclFn(lean_object* v_p_5020_, lean_object* v_c_5021_, lean_object* v_s_5022_){
_start:
{
lean_object* v_stxStack_5023_; lean_object* v___x_5024_; lean_object* v___x_5025_; uint8_t v___x_5026_; 
v_stxStack_5023_ = lean_ctor_get(v_s_5022_, 0);
v___x_5024_ = lean_unsigned_to_nat(0u);
v___x_5025_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5023_);
v___x_5026_ = lean_nat_dec_lt(v___x_5024_, v___x_5025_);
lean_dec(v___x_5025_);
if (v___x_5026_ == 0)
{
lean_object* v___x_5027_; 
v___x_5027_ = lean_apply_2(v_p_5020_, v_c_5021_, v_s_5022_);
return v___x_5027_;
}
else
{
lean_object* v_stx_5028_; lean_object* v___x_5029_; 
v_stx_5028_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5023_);
v___x_5029_ = l_Lean_Parser_withOpenDeclFnCore(v_stx_5028_, v_p_5020_, v_c_5021_, v_s_5022_);
return v___x_5029_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDecl(lean_object* v_p_5030_){
_start:
{
lean_object* v_info_5031_; lean_object* v_fn_5032_; lean_object* v___x_5034_; uint8_t v_isShared_5035_; uint8_t v_isSharedCheck_5040_; 
v_info_5031_ = lean_ctor_get(v_p_5030_, 0);
v_fn_5032_ = lean_ctor_get(v_p_5030_, 1);
v_isSharedCheck_5040_ = !lean_is_exclusive(v_p_5030_);
if (v_isSharedCheck_5040_ == 0)
{
v___x_5034_ = v_p_5030_;
v_isShared_5035_ = v_isSharedCheck_5040_;
goto v_resetjp_5033_;
}
else
{
lean_inc(v_fn_5032_);
lean_inc(v_info_5031_);
lean_dec(v_p_5030_);
v___x_5034_ = lean_box(0);
v_isShared_5035_ = v_isSharedCheck_5040_;
goto v_resetjp_5033_;
}
v_resetjp_5033_:
{
lean_object* v___x_5036_; lean_object* v___x_5038_; 
v___x_5036_ = lean_alloc_closure((void*)(l_Lean_Parser_withOpenDeclFn), 3, 1);
lean_closure_set(v___x_5036_, 0, v_fn_5032_);
if (v_isShared_5035_ == 0)
{
lean_ctor_set(v___x_5034_, 1, v___x_5036_);
v___x_5038_ = v___x_5034_;
goto v_reusejp_5037_;
}
else
{
lean_object* v_reuseFailAlloc_5039_; 
v_reuseFailAlloc_5039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5039_, 0, v_info_5031_);
lean_ctor_set(v_reuseFailAlloc_5039_, 1, v___x_5036_);
v___x_5038_ = v_reuseFailAlloc_5039_;
goto v_reusejp_5037_;
}
v_reusejp_5037_:
{
return v___x_5038_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f(lean_object* v_val_5047_){
_start:
{
lean_object* v___x_5055_; 
v___x_5055_ = l_Lean_Syntax_isStrLit_x3f(v_val_5047_);
if (lean_obj_tag(v___x_5055_) == 1)
{
lean_object* v_val_5056_; lean_object* v___x_5058_; uint8_t v_isShared_5059_; uint8_t v_isSharedCheck_5064_; 
v_val_5056_ = lean_ctor_get(v___x_5055_, 0);
v_isSharedCheck_5064_ = !lean_is_exclusive(v___x_5055_);
if (v_isSharedCheck_5064_ == 0)
{
v___x_5058_ = v___x_5055_;
v_isShared_5059_ = v_isSharedCheck_5064_;
goto v_resetjp_5057_;
}
else
{
lean_inc(v_val_5056_);
lean_dec(v___x_5055_);
v___x_5058_ = lean_box(0);
v_isShared_5059_ = v_isSharedCheck_5064_;
goto v_resetjp_5057_;
}
v_resetjp_5057_:
{
lean_object* v___x_5060_; lean_object* v___x_5062_; 
v___x_5060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5060_, 0, v_val_5056_);
if (v_isShared_5059_ == 0)
{
lean_ctor_set(v___x_5058_, 0, v___x_5060_);
v___x_5062_ = v___x_5058_;
goto v_reusejp_5061_;
}
else
{
lean_object* v_reuseFailAlloc_5063_; 
v_reuseFailAlloc_5063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5063_, 0, v___x_5060_);
v___x_5062_ = v_reuseFailAlloc_5063_;
goto v_reusejp_5061_;
}
v_reusejp_5061_:
{
return v___x_5062_;
}
}
}
else
{
lean_object* v___x_5065_; 
lean_dec(v___x_5055_);
v___x_5065_ = l_Lean_Syntax_isNatLit_x3f(v_val_5047_);
if (lean_obj_tag(v___x_5065_) == 1)
{
lean_object* v_val_5066_; lean_object* v___x_5068_; uint8_t v_isShared_5069_; uint8_t v_isSharedCheck_5074_; 
v_val_5066_ = lean_ctor_get(v___x_5065_, 0);
v_isSharedCheck_5074_ = !lean_is_exclusive(v___x_5065_);
if (v_isSharedCheck_5074_ == 0)
{
v___x_5068_ = v___x_5065_;
v_isShared_5069_ = v_isSharedCheck_5074_;
goto v_resetjp_5067_;
}
else
{
lean_inc(v_val_5066_);
lean_dec(v___x_5065_);
v___x_5068_ = lean_box(0);
v_isShared_5069_ = v_isSharedCheck_5074_;
goto v_resetjp_5067_;
}
v_resetjp_5067_:
{
lean_object* v___x_5070_; lean_object* v___x_5072_; 
v___x_5070_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5070_, 0, v_val_5066_);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 0, v___x_5070_);
v___x_5072_ = v___x_5068_;
goto v_reusejp_5071_;
}
else
{
lean_object* v_reuseFailAlloc_5073_; 
v_reuseFailAlloc_5073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5073_, 0, v___x_5070_);
v___x_5072_ = v_reuseFailAlloc_5073_;
goto v_reusejp_5071_;
}
v_reusejp_5071_:
{
return v___x_5072_;
}
}
}
else
{
lean_dec(v___x_5065_);
if (lean_obj_tag(v_val_5047_) == 2)
{
lean_object* v_val_5075_; lean_object* v___x_5076_; uint8_t v___x_5077_; 
v_val_5075_ = lean_ctor_get(v_val_5047_, 1);
v___x_5076_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__3));
v___x_5077_ = lean_string_dec_eq(v_val_5075_, v___x_5076_);
if (v___x_5077_ == 0)
{
goto v___jp_5048_;
}
else
{
lean_object* v___x_5078_; lean_object* v___x_5079_; 
v___x_5078_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_5078_, 0, v___x_5077_);
v___x_5079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5079_, 0, v___x_5078_);
return v___x_5079_;
}
}
else
{
goto v___jp_5048_;
}
}
}
v___jp_5048_:
{
if (lean_obj_tag(v_val_5047_) == 2)
{
lean_object* v_val_5049_; lean_object* v___x_5050_; uint8_t v___x_5051_; 
v_val_5049_ = lean_ctor_get(v_val_5047_, 1);
v___x_5050_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__0));
v___x_5051_ = lean_string_dec_eq(v_val_5049_, v___x_5050_);
if (v___x_5051_ == 0)
{
lean_object* v___x_5052_; 
v___x_5052_ = lean_box(0);
return v___x_5052_;
}
else
{
lean_object* v___x_5053_; 
v___x_5053_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__2));
return v___x_5053_;
}
}
else
{
lean_object* v___x_5054_; 
v___x_5054_ = lean_box(0);
return v___x_5054_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___boxed(lean_object* v_val_5080_){
_start:
{
lean_object* v_res_5081_; 
v_res_5081_ = l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f(v_val_5080_);
lean_dec(v_val_5080_);
return v_res_5081_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption(lean_object* v_nameStx_5082_, lean_object* v_v_5083_, lean_object* v_c_5084_){
_start:
{
lean_object* v_toParserModuleContext_5085_; lean_object* v_toInputContext_5086_; lean_object* v_toCacheableParserContext_5087_; lean_object* v_tokens_5088_; lean_object* v___x_5090_; uint8_t v_isShared_5091_; uint8_t v_isSharedCheck_5125_; 
v_toParserModuleContext_5085_ = lean_ctor_get(v_c_5084_, 1);
v_toInputContext_5086_ = lean_ctor_get(v_c_5084_, 0);
v_toCacheableParserContext_5087_ = lean_ctor_get(v_c_5084_, 2);
v_tokens_5088_ = lean_ctor_get(v_c_5084_, 3);
v_isSharedCheck_5125_ = !lean_is_exclusive(v_c_5084_);
if (v_isSharedCheck_5125_ == 0)
{
v___x_5090_ = v_c_5084_;
v_isShared_5091_ = v_isSharedCheck_5125_;
goto v_resetjp_5089_;
}
else
{
lean_inc(v_tokens_5088_);
lean_inc(v_toCacheableParserContext_5087_);
lean_inc(v_toParserModuleContext_5085_);
lean_inc(v_toInputContext_5086_);
lean_dec(v_c_5084_);
v___x_5090_ = lean_box(0);
v_isShared_5091_ = v_isSharedCheck_5125_;
goto v_resetjp_5089_;
}
v_resetjp_5089_:
{
lean_object* v_env_5092_; lean_object* v_options_5093_; lean_object* v_currNamespace_5094_; lean_object* v_openDecls_5095_; lean_object* v___x_5097_; uint8_t v_isShared_5098_; uint8_t v_isSharedCheck_5124_; 
v_env_5092_ = lean_ctor_get(v_toParserModuleContext_5085_, 0);
v_options_5093_ = lean_ctor_get(v_toParserModuleContext_5085_, 1);
v_currNamespace_5094_ = lean_ctor_get(v_toParserModuleContext_5085_, 2);
v_openDecls_5095_ = lean_ctor_get(v_toParserModuleContext_5085_, 3);
v_isSharedCheck_5124_ = !lean_is_exclusive(v_toParserModuleContext_5085_);
if (v_isSharedCheck_5124_ == 0)
{
v___x_5097_ = v_toParserModuleContext_5085_;
v_isShared_5098_ = v_isSharedCheck_5124_;
goto v_resetjp_5096_;
}
else
{
lean_inc(v_openDecls_5095_);
lean_inc(v_currNamespace_5094_);
lean_inc(v_options_5093_);
lean_inc(v_env_5092_);
lean_dec(v_toParserModuleContext_5085_);
v___x_5097_ = lean_box(0);
v_isShared_5098_ = v_isSharedCheck_5124_;
goto v_resetjp_5096_;
}
v_resetjp_5096_:
{
lean_object* v___y_5100_; lean_object* v_map_5107_; uint8_t v_hasTrace_5108_; lean_object* v___x_5110_; uint8_t v_isShared_5111_; uint8_t v_isSharedCheck_5123_; 
v_map_5107_ = lean_ctor_get(v_options_5093_, 0);
v_hasTrace_5108_ = lean_ctor_get_uint8(v_options_5093_, sizeof(void*)*1);
v_isSharedCheck_5123_ = !lean_is_exclusive(v_options_5093_);
if (v_isSharedCheck_5123_ == 0)
{
v___x_5110_ = v_options_5093_;
v_isShared_5111_ = v_isSharedCheck_5123_;
goto v_resetjp_5109_;
}
else
{
lean_inc(v_map_5107_);
lean_dec(v_options_5093_);
v___x_5110_ = lean_box(0);
v_isShared_5111_ = v_isSharedCheck_5123_;
goto v_resetjp_5109_;
}
v___jp_5099_:
{
lean_object* v___x_5102_; 
if (v_isShared_5098_ == 0)
{
lean_ctor_set(v___x_5097_, 1, v___y_5100_);
v___x_5102_ = v___x_5097_;
goto v_reusejp_5101_;
}
else
{
lean_object* v_reuseFailAlloc_5106_; 
v_reuseFailAlloc_5106_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5106_, 0, v_env_5092_);
lean_ctor_set(v_reuseFailAlloc_5106_, 1, v___y_5100_);
lean_ctor_set(v_reuseFailAlloc_5106_, 2, v_currNamespace_5094_);
lean_ctor_set(v_reuseFailAlloc_5106_, 3, v_openDecls_5095_);
v___x_5102_ = v_reuseFailAlloc_5106_;
goto v_reusejp_5101_;
}
v_reusejp_5101_:
{
lean_object* v___x_5104_; 
if (v_isShared_5091_ == 0)
{
lean_ctor_set(v___x_5090_, 1, v___x_5102_);
v___x_5104_ = v___x_5090_;
goto v_reusejp_5103_;
}
else
{
lean_object* v_reuseFailAlloc_5105_; 
v_reuseFailAlloc_5105_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5105_, 0, v_toInputContext_5086_);
lean_ctor_set(v_reuseFailAlloc_5105_, 1, v___x_5102_);
lean_ctor_set(v_reuseFailAlloc_5105_, 2, v_toCacheableParserContext_5087_);
lean_ctor_set(v_reuseFailAlloc_5105_, 3, v_tokens_5088_);
v___x_5104_ = v_reuseFailAlloc_5105_;
goto v_reusejp_5103_;
}
v_reusejp_5103_:
{
return v___x_5104_;
}
}
}
v_resetjp_5109_:
{
lean_object* v___x_5112_; lean_object* v___x_5113_; lean_object* v___x_5114_; 
v___x_5112_ = l_Lean_Syntax_getId(v_nameStx_5082_);
v___x_5113_ = l_Lean_Name_eraseMacroScopes(v___x_5112_);
lean_dec(v___x_5112_);
lean_inc(v___x_5113_);
v___x_5114_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_5113_, v_v_5083_, v_map_5107_);
if (v_hasTrace_5108_ == 0)
{
lean_object* v___x_5115_; uint8_t v___x_5116_; lean_object* v___x_5118_; 
v___x_5115_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__1));
v___x_5116_ = l_Lean_Name_isPrefixOf(v___x_5115_, v___x_5113_);
lean_dec(v___x_5113_);
if (v_isShared_5111_ == 0)
{
lean_ctor_set(v___x_5110_, 0, v___x_5114_);
v___x_5118_ = v___x_5110_;
goto v_reusejp_5117_;
}
else
{
lean_object* v_reuseFailAlloc_5119_; 
v_reuseFailAlloc_5119_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_5119_, 0, v___x_5114_);
v___x_5118_ = v_reuseFailAlloc_5119_;
goto v_reusejp_5117_;
}
v_reusejp_5117_:
{
lean_ctor_set_uint8(v___x_5118_, sizeof(void*)*1, v___x_5116_);
v___y_5100_ = v___x_5118_;
goto v___jp_5099_;
}
}
else
{
lean_object* v___x_5121_; 
lean_dec(v___x_5113_);
if (v_isShared_5111_ == 0)
{
lean_ctor_set(v___x_5110_, 0, v___x_5114_);
v___x_5121_ = v___x_5110_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v___x_5114_);
lean_ctor_set_uint8(v_reuseFailAlloc_5122_, sizeof(void*)*1, v_hasTrace_5108_);
v___x_5121_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
v___y_5100_ = v___x_5121_;
goto v___jp_5099_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption___boxed(lean_object* v_nameStx_5126_, lean_object* v_v_5127_, lean_object* v_c_5128_){
_start:
{
lean_object* v_res_5129_; 
v_res_5129_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption(v_nameStx_5126_, v_v_5127_, v_c_5128_);
lean_dec(v_nameStx_5126_);
return v_res_5129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(lean_object* v_nameStx_5130_, lean_object* v_valStx_5131_, lean_object* v_p_5132_, lean_object* v_a_5133_, lean_object* v_a_5134_){
_start:
{
lean_object* v___x_5135_; 
v___x_5135_ = l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f(v_valStx_5131_);
if (!lean_is_scalar(v___x_5135_))
{
lean_object* v_val_5137_; lean_object* v___x_5138_; lean_object* v___x_5139_; 
v_val_5137_ = lean_ctor_get(v___x_5135_, 0);
lean_inc(v_val_5137_);
lean_dec_ref_known(v___x_5135_, 1);
v___x_5138_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption___boxed), 3, 2);
lean_closure_set(v___x_5138_, 0, v_nameStx_5130_);
lean_closure_set(v___x_5138_, 1, v_val_5137_);
v___x_5139_ = l_Lean_Parser_adaptUncacheableContextFn(v___x_5138_, v_p_5132_, v_a_5133_, v_a_5134_);
return v___x_5139_;
}
else
{
lean_object* v___x_5136_; 
lean_dec(v_nameStx_5130_);
v___x_5136_ = lean_apply_2(v_p_5132_, v_a_5133_, v_a_5134_);
return v___x_5136_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore___boxed(lean_object* v_nameStx_5140_, lean_object* v_valStx_5141_, lean_object* v_p_5142_, lean_object* v_a_5143_, lean_object* v_a_5144_){
_start:
{
lean_object* v_res_5145_; 
v_res_5145_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(v_nameStx_5140_, v_valStx_5141_, v_p_5142_, v_a_5143_, v_a_5144_);
lean_dec(v_valStx_5141_);
return v_res_5145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionFn(lean_object* v_p_5152_, lean_object* v_c_5153_, lean_object* v_s_5154_){
_start:
{
lean_object* v_stxStack_5155_; lean_object* v___x_5156_; lean_object* v___x_5157_; uint8_t v___x_5158_; 
v_stxStack_5155_ = lean_ctor_get(v_s_5154_, 0);
v___x_5156_ = lean_unsigned_to_nat(0u);
v___x_5157_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5155_);
v___x_5158_ = lean_nat_dec_lt(v___x_5156_, v___x_5157_);
lean_dec(v___x_5157_);
if (v___x_5158_ == 0)
{
lean_object* v___x_5159_; 
v___x_5159_ = lean_apply_2(v_p_5152_, v_c_5153_, v_s_5154_);
return v___x_5159_;
}
else
{
lean_object* v_stx_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; uint8_t v___x_5163_; 
v_stx_5160_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5155_);
lean_inc(v_stx_5160_);
v___x_5161_ = l_Lean_Syntax_getKind(v_stx_5160_);
v___x_5162_ = ((lean_object*)(l_Lean_Parser_withSetOptionFn___closed__1));
v___x_5163_ = lean_name_eq(v___x_5161_, v___x_5162_);
lean_dec(v___x_5161_);
if (v___x_5163_ == 0)
{
lean_object* v___x_5164_; 
lean_dec(v_stx_5160_);
v___x_5164_ = lean_apply_2(v_p_5152_, v_c_5153_, v_s_5154_);
return v___x_5164_;
}
else
{
lean_object* v___x_5165_; lean_object* v___x_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; 
v___x_5165_ = lean_unsigned_to_nat(1u);
v___x_5166_ = l_Lean_Syntax_getArg(v_stx_5160_, v___x_5165_);
v___x_5167_ = lean_unsigned_to_nat(3u);
v___x_5168_ = l_Lean_Syntax_getArg(v_stx_5160_, v___x_5167_);
lean_dec(v_stx_5160_);
v___x_5169_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(v___x_5166_, v___x_5168_, v_p_5152_, v_c_5153_, v_s_5154_);
lean_dec(v___x_5168_);
return v___x_5169_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOption(lean_object* v_p_5170_){
_start:
{
lean_object* v_info_5171_; lean_object* v_fn_5172_; lean_object* v___x_5174_; uint8_t v_isShared_5175_; uint8_t v_isSharedCheck_5180_; 
v_info_5171_ = lean_ctor_get(v_p_5170_, 0);
v_fn_5172_ = lean_ctor_get(v_p_5170_, 1);
v_isSharedCheck_5180_ = !lean_is_exclusive(v_p_5170_);
if (v_isSharedCheck_5180_ == 0)
{
v___x_5174_ = v_p_5170_;
v_isShared_5175_ = v_isSharedCheck_5180_;
goto v_resetjp_5173_;
}
else
{
lean_inc(v_fn_5172_);
lean_inc(v_info_5171_);
lean_dec(v_p_5170_);
v___x_5174_ = lean_box(0);
v_isShared_5175_ = v_isSharedCheck_5180_;
goto v_resetjp_5173_;
}
v_resetjp_5173_:
{
lean_object* v___x_5176_; lean_object* v___x_5178_; 
v___x_5176_ = lean_alloc_closure((void*)(l_Lean_Parser_withSetOptionFn), 3, 1);
lean_closure_set(v___x_5176_, 0, v_fn_5172_);
if (v_isShared_5175_ == 0)
{
lean_ctor_set(v___x_5174_, 1, v___x_5176_);
v___x_5178_ = v___x_5174_;
goto v_reusejp_5177_;
}
else
{
lean_object* v_reuseFailAlloc_5179_; 
v_reuseFailAlloc_5179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5179_, 0, v_info_5171_);
lean_ctor_set(v_reuseFailAlloc_5179_, 1, v___x_5176_);
v___x_5178_ = v_reuseFailAlloc_5179_;
goto v_reusejp_5177_;
}
v_reusejp_5177_:
{
return v___x_5178_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionValueFn(lean_object* v_p_5181_, lean_object* v_c_5182_, lean_object* v_s_5183_){
_start:
{
lean_object* v_stxStack_5184_; lean_object* v_sz_5185_; lean_object* v___x_5186_; uint8_t v___x_5187_; 
v_stxStack_5184_ = lean_ctor_get(v_s_5183_, 0);
v_sz_5185_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5184_);
v___x_5186_ = lean_unsigned_to_nat(3u);
v___x_5187_ = lean_nat_dec_le(v___x_5186_, v_sz_5185_);
if (v___x_5187_ == 0)
{
lean_object* v___x_5188_; 
lean_dec(v_sz_5185_);
v___x_5188_ = lean_apply_2(v_p_5181_, v_c_5182_, v_s_5183_);
return v___x_5188_;
}
else
{
lean_object* v___x_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___x_5192_; 
v___x_5189_ = lean_nat_sub(v_sz_5185_, v___x_5186_);
lean_dec(v_sz_5185_);
v___x_5190_ = l_Lean_Parser_SyntaxStack_get_x21(v_stxStack_5184_, v___x_5189_);
lean_dec(v___x_5189_);
v___x_5191_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5184_);
v___x_5192_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(v___x_5190_, v___x_5191_, v_p_5181_, v_c_5182_, v_s_5183_);
lean_dec(v___x_5191_);
return v___x_5192_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionValue(lean_object* v_p_5193_){
_start:
{
lean_object* v_info_5194_; lean_object* v_fn_5195_; lean_object* v___x_5197_; uint8_t v_isShared_5198_; uint8_t v_isSharedCheck_5203_; 
v_info_5194_ = lean_ctor_get(v_p_5193_, 0);
v_fn_5195_ = lean_ctor_get(v_p_5193_, 1);
v_isSharedCheck_5203_ = !lean_is_exclusive(v_p_5193_);
if (v_isSharedCheck_5203_ == 0)
{
v___x_5197_ = v_p_5193_;
v_isShared_5198_ = v_isSharedCheck_5203_;
goto v_resetjp_5196_;
}
else
{
lean_inc(v_fn_5195_);
lean_inc(v_info_5194_);
lean_dec(v_p_5193_);
v___x_5197_ = lean_box(0);
v_isShared_5198_ = v_isSharedCheck_5203_;
goto v_resetjp_5196_;
}
v_resetjp_5196_:
{
lean_object* v___x_5199_; lean_object* v___x_5201_; 
v___x_5199_ = lean_alloc_closure((void*)(l_Lean_Parser_withSetOptionValueFn), 3, 1);
lean_closure_set(v___x_5199_, 0, v_fn_5195_);
if (v_isShared_5198_ == 0)
{
lean_ctor_set(v___x_5197_, 1, v___x_5199_);
v___x_5201_ = v___x_5197_;
goto v_reusejp_5200_;
}
else
{
lean_object* v_reuseFailAlloc_5202_; 
v_reuseFailAlloc_5202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5202_, 0, v_info_5194_);
lean_ctor_set(v_reuseFailAlloc_5202_, 1, v___x_5199_);
v___x_5201_ = v_reuseFailAlloc_5202_;
goto v_reusejp_5200_;
}
v_reusejp_5200_:
{
return v___x_5201_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(lean_object* v___x_5204_){
_start:
{
lean_object* v___x_5206_; uint8_t v_tag_5207_; 
v___x_5206_ = lean_st_ref_get(v___x_5204_);
v_tag_5207_ = 0;
struct lean_results_1 _res = {v___x_5206_, v_tag_5207_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed(lean_object* v___x_5208_, lean_object* v___y_5209_){
_start:
{
lean_object* v_res_5210_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(v___x_5208_);
v_res_5210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5210_, 0, _res.v0);
}
lean_dec(v___x_5208_);
return v_res_5210_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5211_; lean_object* v___f_5212_; 
v___x_5211_ = l_Lean_Parser_parserAliasesRef;
v___f_5212_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_5212_, 0, v___x_5211_);
return v___f_5212_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5219_; lean_object* v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5222_; uint8_t v___x_5223_; 
v___f_5219_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_);
v___x_5220_ = lean_box(0);
v___x_5221_ = lean_box(2);
v___x_5222_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_));
v___x_5223_ = 0;
return l_Lean_registerEnvExtension___redArg(v___f_5219_, v___x_5220_, v___x_5221_, v___x_5222_, v___x_5223_, v___x_5223_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed(lean_object* v_a_5226_){
_start:
{
lean_object* v_res_5227_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_();
v_res_5227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5227_, 0, _res.v0);
}
return v_res_5227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorIdx___impl(lean_object* v_x_5228_){
_start:
{
lean_object* v___x_5229_; 
v___x_5229_ = lean_obj_tag_nat(v_x_5228_);
return v___x_5229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorIdx___impl___boxed(lean_object* v_x_5230_){
_start:
{
lean_object* v_res_5231_; 
v_res_5231_ = l_Lean_Parser_ParserResolution_ctorIdx___impl(v_x_5230_);
lean_dec_ref(v_x_5230_);
return v_res_5231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim___redArg(lean_object* v_t_5232_, lean_object* v_k_5233_){
_start:
{
switch(lean_ptr_tag(v_t_5232_))
{
case 0:
{
lean_object* v_cat_5234_; lean_object* v___x_5235_; 
v_cat_5234_ = lean_ctor_get(v_t_5232_, 0);
lean_inc(v_cat_5234_);
lean_dec_ref_known(v_t_5232_, 1);
v___x_5235_ = lean_apply_1(v_k_5233_, v_cat_5234_);
return v___x_5235_;
}
case 1:
{
lean_object* v_decl_5236_; uint8_t v_isDescr_5237_; lean_object* v___x_5238_; lean_object* v___x_5239_; 
v_decl_5236_ = lean_ctor_get(v_t_5232_, 0);
lean_inc(v_decl_5236_);
v_isDescr_5237_ = lean_ctor_get_uint8(v_t_5232_, sizeof(void*)*1);
lean_dec_ref_known(v_t_5232_, 1);
v___x_5238_ = lean_box(v_isDescr_5237_);
v___x_5239_ = lean_apply_2(v_k_5233_, v_decl_5236_, v___x_5238_);
return v___x_5239_;
}
case 2:
{
lean_object* v_p_5240_; lean_object* v___x_5241_; 
v_p_5240_ = lean_ctor_get(v_t_5232_, 0);
lean_inc_ref(v_p_5240_);
lean_dec_ref_known(v_t_5232_, 1);
v___x_5241_ = lean_apply_1(v_k_5233_, v_p_5240_);
return v___x_5241_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim(lean_object* v_motive_5242_, lean_object* v_ctorIdx_5243_, lean_object* v_t_5244_, lean_object* v_h_5245_, lean_object* v_k_5246_){
_start:
{
lean_object* v___x_5247_; 
v___x_5247_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5244_, v_k_5246_);
return v___x_5247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim___boxed(lean_object* v_motive_5248_, lean_object* v_ctorIdx_5249_, lean_object* v_t_5250_, lean_object* v_h_5251_, lean_object* v_k_5252_){
_start:
{
lean_object* v_res_5253_; 
v_res_5253_ = l_Lean_Parser_ParserResolution_ctorElim(v_motive_5248_, v_ctorIdx_5249_, v_t_5250_, v_h_5251_, v_k_5252_);
lean_dec(v_ctorIdx_5249_);
return v_res_5253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_category_elim___redArg(lean_object* v_t_5254_, lean_object* v_category_5255_){
_start:
{
lean_object* v___x_5256_; 
v___x_5256_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5254_, v_category_5255_);
return v___x_5256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_category_elim(lean_object* v_motive_5257_, lean_object* v_t_5258_, lean_object* v_h_5259_, lean_object* v_category_5260_){
_start:
{
lean_object* v___x_5261_; 
v___x_5261_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5258_, v_category_5260_);
return v___x_5261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_parser_elim___redArg(lean_object* v_t_5262_, lean_object* v_parser_5263_){
_start:
{
lean_object* v___x_5264_; 
v___x_5264_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5262_, v_parser_5263_);
return v___x_5264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_parser_elim(lean_object* v_motive_5265_, lean_object* v_t_5266_, lean_object* v_h_5267_, lean_object* v_parser_5268_){
_start:
{
lean_object* v___x_5269_; 
v___x_5269_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5266_, v_parser_5268_);
return v___x_5269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_alias_elim___redArg(lean_object* v_t_5270_, lean_object* v_alias_5271_){
_start:
{
lean_object* v___x_5272_; 
v___x_5272_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5270_, v_alias_5271_);
return v___x_5272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_alias_elim(lean_object* v_motive_5273_, lean_object* v_t_5274_, lean_object* v_h_5275_, lean_object* v_alias_5276_){
_start:
{
lean_object* v___x_5277_; 
v___x_5277_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5274_, v_alias_5276_);
return v___x_5277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(lean_object* v_env_5281_, lean_object* v_name_5282_){
_start:
{
uint8_t v___x_5283_; lean_object* v___x_5284_; 
v___x_5283_ = 0;
v___x_5284_ = l_Lean_Environment_find_x3f(v_env_5281_, v_name_5282_, v___x_5283_);
if (!lean_is_scalar(v___x_5284_))
{
lean_object* v_val_5286_; lean_object* v___x_5288_; uint8_t v_isShared_5289_; uint8_t v_isSharedCheck_5333_; 
v_val_5286_ = lean_ctor_get(v___x_5284_, 0);
v_isSharedCheck_5333_ = !lean_is_exclusive(v___x_5284_);
if (v_isSharedCheck_5333_ == 0)
{
v___x_5288_ = v___x_5284_;
v_isShared_5289_ = v_isSharedCheck_5333_;
goto v_resetjp_5287_;
}
else
{
lean_inc(v_val_5286_);
lean_dec(v___x_5284_);
v___x_5288_ = lean_box(0);
v_isShared_5289_ = v_isSharedCheck_5333_;
goto v_resetjp_5287_;
}
v_resetjp_5287_:
{
lean_object* v___x_5290_; 
v___x_5290_ = l_Lean_ConstantInfo_type(v_val_5286_);
lean_dec(v_val_5286_);
if (lean_ptr_tag(v___x_5290_) == 4)
{
lean_object* v_declName_5291_; 
v_declName_5291_ = lean_ctor_get(v___x_5290_, 0);
lean_inc(v_declName_5291_);
lean_dec_ref_known(v___x_5290_, 2);
if (lean_obj_tag(v_declName_5291_) == 1)
{
lean_object* v_pre_5292_; 
v_pre_5292_ = lean_ctor_get(v_declName_5291_, 0);
lean_inc(v_pre_5292_);
if (lean_obj_tag(v_pre_5292_) == 1)
{
lean_object* v_pre_5293_; 
v_pre_5293_ = lean_ctor_get(v_pre_5292_, 0);
switch(lean_obj_tag(v_pre_5293_))
{
case 1:
{
lean_object* v_pre_5294_; 
lean_inc_ref(v_pre_5293_);
lean_del_object(v___x_5288_);
v_pre_5294_ = lean_ctor_get(v_pre_5293_, 0);
if (lean_obj_tag(v_pre_5294_) == 0)
{
lean_object* v_str_5295_; lean_object* v_str_5296_; lean_object* v_str_5297_; lean_object* v___x_5298_; uint8_t v___x_5299_; 
v_str_5295_ = lean_ctor_get(v_declName_5291_, 1);
lean_inc_ref(v_str_5295_);
lean_dec_ref_known(v_declName_5291_, 2);
v_str_5296_ = lean_ctor_get(v_pre_5292_, 1);
lean_inc_ref(v_str_5296_);
lean_dec_ref_known(v_pre_5292_, 2);
v_str_5297_ = lean_ctor_get(v_pre_5293_, 1);
lean_inc_ref(v_str_5297_);
lean_dec_ref_known(v_pre_5293_, 2);
v___x_5298_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_5299_ = lean_string_dec_eq(v_str_5297_, v___x_5298_);
lean_dec_ref(v_str_5297_);
if (v___x_5299_ == 0)
{
lean_object* v___x_5300_; 
lean_dec_ref(v_str_5296_);
lean_dec_ref(v_str_5295_);
v___x_5300_ = lean_box(0);
return v___x_5300_;
}
else
{
lean_object* v___x_5301_; uint8_t v___x_5302_; 
v___x_5301_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__4));
v___x_5302_ = lean_string_dec_eq(v_str_5296_, v___x_5301_);
lean_dec_ref(v_str_5296_);
if (v___x_5302_ == 0)
{
lean_object* v___x_5303_; 
lean_dec_ref(v_str_5295_);
v___x_5303_ = lean_box(0);
return v___x_5303_;
}
else
{
uint8_t v___x_5304_; 
v___x_5304_ = lean_string_dec_eq(v_str_5295_, v___x_5301_);
if (v___x_5304_ == 0)
{
lean_object* v___x_5305_; uint8_t v___x_5306_; 
v___x_5305_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__5));
v___x_5306_ = lean_string_dec_eq(v_str_5295_, v___x_5305_);
lean_dec_ref(v_str_5295_);
if (v___x_5306_ == 0)
{
lean_object* v___x_5307_; 
v___x_5307_ = lean_box(0);
return v___x_5307_;
}
else
{
lean_object* v___x_5308_; 
v___x_5308_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___closed__0));
return v___x_5308_;
}
}
else
{
lean_object* v___x_5309_; 
lean_dec_ref(v_str_5295_);
v___x_5309_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___closed__0));
return v___x_5309_;
}
}
}
}
else
{
lean_object* v___x_5310_; 
lean_dec_ref_known(v_pre_5293_, 2);
lean_dec_ref_known(v_pre_5292_, 2);
lean_dec_ref_known(v_declName_5291_, 2);
v___x_5310_ = lean_box(0);
return v___x_5310_;
}
}
case 0:
{
lean_object* v_str_5311_; lean_object* v_str_5312_; lean_object* v___x_5313_; uint8_t v___x_5314_; 
v_str_5311_ = lean_ctor_get(v_declName_5291_, 1);
lean_inc_ref(v_str_5311_);
lean_dec_ref_known(v_declName_5291_, 2);
v_str_5312_ = lean_ctor_get(v_pre_5292_, 1);
lean_inc_ref(v_str_5312_);
lean_dec_ref_known(v_pre_5292_, 2);
v___x_5313_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_5314_ = lean_string_dec_eq(v_str_5312_, v___x_5313_);
lean_dec_ref(v_str_5312_);
if (v___x_5314_ == 0)
{
lean_object* v___x_5315_; 
lean_dec_ref(v_str_5311_);
lean_del_object(v___x_5288_);
v___x_5315_ = lean_box(0);
return v___x_5315_;
}
else
{
lean_object* v___x_5316_; uint8_t v___x_5317_; 
v___x_5316_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__6));
v___x_5317_ = lean_string_dec_eq(v_str_5311_, v___x_5316_);
if (v___x_5317_ == 0)
{
lean_object* v___x_5318_; uint8_t v___x_5319_; 
v___x_5318_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__7));
v___x_5319_ = lean_string_dec_eq(v_str_5311_, v___x_5318_);
lean_dec_ref(v_str_5311_);
if (v___x_5319_ == 0)
{
lean_object* v___x_5320_; 
lean_del_object(v___x_5288_);
v___x_5320_ = lean_box(0);
return v___x_5320_;
}
else
{
lean_object* v___x_5321_; lean_object* v___x_5323_; 
v___x_5321_ = lean_box(v___x_5314_);
if (v_isShared_5289_ == 0)
{
lean_ctor_set(v___x_5288_, 0, v___x_5321_);
v___x_5323_ = v___x_5288_;
goto v_reusejp_5322_;
}
else
{
lean_object* v_reuseFailAlloc_5324_; 
v_reuseFailAlloc_5324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5324_, 0, v___x_5321_);
v___x_5323_ = v_reuseFailAlloc_5324_;
goto v_reusejp_5322_;
}
v_reusejp_5322_:
{
return v___x_5323_;
}
}
}
else
{
lean_object* v___x_5325_; lean_object* v___x_5327_; 
lean_dec_ref(v_str_5311_);
v___x_5325_ = lean_box(v___x_5314_);
if (v_isShared_5289_ == 0)
{
lean_ctor_set(v___x_5288_, 0, v___x_5325_);
v___x_5327_ = v___x_5288_;
goto v_reusejp_5326_;
}
else
{
lean_object* v_reuseFailAlloc_5328_; 
v_reuseFailAlloc_5328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5328_, 0, v___x_5325_);
v___x_5327_ = v_reuseFailAlloc_5328_;
goto v_reusejp_5326_;
}
v_reusejp_5326_:
{
return v___x_5327_;
}
}
}
}
default: 
{
lean_object* v___x_5329_; 
lean_dec_ref_known(v_pre_5292_, 2);
lean_dec_ref_known(v_declName_5291_, 2);
lean_del_object(v___x_5288_);
v___x_5329_ = lean_box(0);
return v___x_5329_;
}
}
}
else
{
lean_object* v___x_5330_; 
lean_dec(v_pre_5292_);
lean_dec_ref_known(v_declName_5291_, 2);
lean_del_object(v___x_5288_);
v___x_5330_ = lean_box(0);
return v___x_5330_;
}
}
else
{
lean_object* v___x_5331_; 
lean_dec(v_declName_5291_);
lean_del_object(v___x_5288_);
v___x_5331_ = lean_box(0);
return v___x_5331_;
}
}
else
{
lean_object* v___x_5332_; 
lean_dec_ref(v___x_5290_);
lean_del_object(v___x_5288_);
v___x_5332_ = lean_box(0);
return v___x_5332_;
}
}
}
else
{
lean_object* v___x_5285_; 
v___x_5285_ = lean_box(0);
return v___x_5285_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___boxed(lean_object* v_env_5334_, lean_object* v_name_5335_){
_start:
{
lean_object* v_res_5336_; 
v_res_5336_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(v_env_5334_, v_name_5335_);
lean_dec(v_name_5335_);
lean_dec_ref(v_env_5334_);
return v_res_5336_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1(lean_object* v_env_5337_, lean_object* v_a_5338_, lean_object* v_a_5339_){
_start:
{
if (!lean_is_scalar(v_a_5338_))
{
lean_object* v_head_5341_; lean_object* v_snd_5342_; 
v_head_5341_ = lean_ctor_get(v_a_5338_, 0);
v_snd_5342_ = lean_ctor_get(v_head_5341_, 1);
if (lean_obj_tag(v_snd_5342_) == 0)
{
lean_object* v_tail_5343_; lean_object* v_fst_5344_; lean_object* v___x_5345_; 
v_tail_5343_ = lean_ctor_get(v_a_5338_, 1);
v_fst_5344_ = lean_ctor_get(v_head_5341_, 0);
v___x_5345_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(v_env_5337_, v_fst_5344_);
if (!lean_is_scalar(v___x_5345_))
{
lean_object* v_val_5347_; lean_object* v___x_5348_; uint8_t v___x_5349_; lean_object* v___x_5350_; 
v_val_5347_ = lean_ctor_get(v___x_5345_, 0);
lean_inc(v_val_5347_);
lean_dec_ref_known(v___x_5345_, 1);
lean_inc(v_fst_5344_);
v___x_5348_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_5348_, 0, v_fst_5344_);
v___x_5349_ = lean_unbox(v_val_5347_);
lean_dec(v_val_5347_);
lean_ctor_set_uint8(v___x_5348_, sizeof(void*)*1, v___x_5349_);
v___x_5350_ = lean_array_push(v_a_5339_, v___x_5348_);
v_a_5338_ = v_tail_5343_;
v_a_5339_ = v___x_5350_;
goto _start;
}
else
{
v_a_5338_ = v_tail_5343_;
goto _start;
}
}
else
{
lean_object* v_tail_5352_; 
v_tail_5352_ = lean_ctor_get(v_a_5338_, 1);
v_a_5338_ = v_tail_5352_;
goto _start;
}
}
else
{
lean_object* v___x_5340_; 
v___x_5340_ = lean_array_to_list(v_a_5339_);
return v___x_5340_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1___boxed(lean_object* v_env_5354_, lean_object* v_a_5355_, lean_object* v_a_5356_){
_start:
{
lean_object* v_res_5357_; 
v_res_5357_ = l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1(v_env_5354_, v_a_5355_, v_a_5356_);
lean_dec(v_a_5355_);
lean_dec_ref(v_env_5354_);
return v_res_5357_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(lean_object* v_env_5361_, lean_object* v_as_x27_5362_, lean_object* v_b_5363_){
_start:
{
if (!lean_is_scalar(v_as_x27_5362_))
{
lean_object* v_head_5364_; lean_object* v_tail_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; 
v_head_5364_ = lean_ctor_get(v_as_x27_5362_, 0);
v_tail_5365_ = lean_ctor_get(v_as_x27_5362_, 1);
v___x_5366_ = lean_box(0);
v___x_5367_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___closed__0));
if (lean_obj_tag(v_head_5364_) == 1)
{
lean_object* v_fields_5368_; 
v_fields_5368_ = lean_ctor_get(v_head_5364_, 1);
if (lean_obj_tag(v_fields_5368_) == 0)
{
lean_object* v_n_5369_; lean_object* v___x_5370_; 
v_n_5369_ = lean_ctor_get(v_head_5364_, 0);
v___x_5370_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(v_env_5361_, v_n_5369_);
if (lean_obj_tag(v___x_5370_) == 1)
{
lean_object* v_val_5371_; lean_object* v___x_5373_; uint8_t v_isShared_5374_; uint8_t v_isSharedCheck_5383_; 
v_val_5371_ = lean_ctor_get(v___x_5370_, 0);
v_isSharedCheck_5383_ = !lean_is_exclusive(v___x_5370_);
if (v_isSharedCheck_5383_ == 0)
{
v___x_5373_ = v___x_5370_;
v_isShared_5374_ = v_isSharedCheck_5383_;
goto v_resetjp_5372_;
}
else
{
lean_inc(v_val_5371_);
lean_dec(v___x_5370_);
v___x_5373_ = lean_box(0);
v_isShared_5374_ = v_isSharedCheck_5383_;
goto v_resetjp_5372_;
}
v_resetjp_5372_:
{
lean_object* v___x_5375_; uint8_t v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5380_; 
lean_inc(v_n_5369_);
v___x_5375_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_5375_, 0, v_n_5369_);
v___x_5376_ = lean_unbox(v_val_5371_);
lean_dec(v_val_5371_);
lean_ctor_set_uint8(v___x_5375_, sizeof(void*)*1, v___x_5376_);
v___x_5377_ = lean_box(0);
v___x_5378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5378_, 0, v___x_5375_);
lean_ctor_set(v___x_5378_, 1, v___x_5377_);
if (v_isShared_5374_ == 0)
{
lean_ctor_set(v___x_5373_, 0, v___x_5378_);
v___x_5380_ = v___x_5373_;
goto v_reusejp_5379_;
}
else
{
lean_object* v_reuseFailAlloc_5382_; 
v_reuseFailAlloc_5382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5382_, 0, v___x_5378_);
v___x_5380_ = v_reuseFailAlloc_5382_;
goto v_reusejp_5379_;
}
v_reusejp_5379_:
{
lean_object* v___x_5381_; 
v___x_5381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5381_, 0, v___x_5380_);
lean_ctor_set(v___x_5381_, 1, v___x_5366_);
return v___x_5381_;
}
}
}
else
{
lean_dec(v___x_5370_);
v_as_x27_5362_ = v_tail_5365_;
v_b_5363_ = v___x_5367_;
goto _start;
}
}
else
{
v_as_x27_5362_ = v_tail_5365_;
v_b_5363_ = v___x_5367_;
goto _start;
}
}
else
{
v_as_x27_5362_ = v_tail_5365_;
v_b_5363_ = v___x_5367_;
goto _start;
}
}
else
{
lean_inc_ref(v_b_5363_);
return v_b_5363_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___boxed(lean_object* v_env_5387_, lean_object* v_as_x27_5388_, lean_object* v_b_5389_){
_start:
{
lean_object* v_res_5390_; 
v_res_5390_ = l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(v_env_5387_, v_as_x27_5388_, v_b_5389_);
lean_dec_ref(v_b_5389_);
lean_dec(v_as_x27_5388_);
lean_dec_ref(v_env_5387_);
return v_res_5390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(lean_object* v_env_5393_, lean_object* v_opts_5394_, lean_object* v_currNamespace_5395_, lean_object* v_openDecls_5396_, lean_object* v_ident_5397_){
_start:
{
if (lean_obj_tag(v_ident_5397_) == 3)
{
lean_object* v_val_5398_; lean_object* v_preresolved_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v_fst_5402_; lean_object* v___x_5404_; uint8_t v_isShared_5405_; uint8_t v_isSharedCheck_5437_; 
v_val_5398_ = lean_ctor_get(v_ident_5397_, 2);
lean_inc(v_val_5398_);
v_preresolved_5399_ = lean_ctor_get(v_ident_5397_, 3);
lean_inc(v_preresolved_5399_);
lean_dec_ref_known(v_ident_5397_, 4);
v___x_5400_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___closed__0));
v___x_5401_ = l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(v_env_5393_, v_preresolved_5399_, v___x_5400_);
lean_dec(v_preresolved_5399_);
v_fst_5402_ = lean_ctor_get(v___x_5401_, 0);
v_isSharedCheck_5437_ = !lean_is_exclusive(v___x_5401_);
if (v_isSharedCheck_5437_ == 0)
{
lean_object* v_unused_5438_; 
v_unused_5438_ = lean_ctor_get(v___x_5401_, 1);
lean_dec(v_unused_5438_);
v___x_5404_ = v___x_5401_;
v_isShared_5405_ = v_isSharedCheck_5437_;
goto v_resetjp_5403_;
}
else
{
lean_inc(v_fst_5402_);
lean_dec(v___x_5401_);
v___x_5404_ = lean_box(0);
v_isShared_5405_ = v_isSharedCheck_5437_;
goto v_resetjp_5403_;
}
v_resetjp_5403_:
{
if (!lean_is_scalar(v_fst_5402_))
{
lean_object* v_val_5436_; 
lean_del_object(v___x_5404_);
lean_dec(v_val_5398_);
lean_dec(v_openDecls_5396_);
lean_dec(v_currNamespace_5395_);
v_val_5436_ = lean_ctor_get(v_fst_5402_, 0);
lean_inc(v_val_5436_);
lean_dec_ref_known(v_fst_5402_, 1);
return v_val_5436_;
}
else
{
lean_object* v___x_5406_; uint8_t v___x_5407_; 
v___x_5406_ = l_Lean_Name_eraseMacroScopes(v_val_5398_);
v___x_5407_ = l_Lean_Parser_isParserCategory(v_env_5393_, v___x_5406_);
if (v___x_5407_ == 0)
{
lean_object* v___x_5408_; lean_object* v___x_5409_; lean_object* v___x_5410_; uint8_t v___x_5411_; 
v___x_5408_ = l_Lean_ResolveName_resolveGlobalName(v_env_5393_, v_opts_5394_, v_currNamespace_5395_, v_openDecls_5396_, v_val_5398_);
v___x_5409_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore___closed__0));
v___x_5410_ = l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1(v_env_5393_, v___x_5408_, v___x_5409_);
lean_dec(v___x_5408_);
v___x_5411_ = l_List_isEmpty___redArg(v___x_5410_);
if (v___x_5411_ == 0)
{
lean_dec(v___x_5406_);
lean_del_object(v___x_5404_);
return v___x_5410_;
}
else
{
lean_object* v___x_5412_; lean_object* v_asyncMode_5413_; lean_object* v___x_5414_; lean_object* v___x_5415_; lean_object* v___x_5416_; lean_object* v___x_5417_; 
lean_dec(v___x_5410_);
v___x_5412_ = l_Lean_Parser_aliasExtension;
v_asyncMode_5413_ = lean_ctor_get(v___x_5412_, 2);
v___x_5414_ = lean_box(1);
v___x_5415_ = lean_box(0);
v___x_5416_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5414_, v___x_5412_, v_env_5393_, v_asyncMode_5413_, v___x_5415_, v___x_5407_);
v___x_5417_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_5416_, v___x_5406_);
lean_dec(v___x_5406_);
lean_dec(v___x_5416_);
if (lean_obj_tag(v___x_5417_) == 1)
{
lean_object* v_val_5418_; lean_object* v___x_5420_; uint8_t v_isShared_5421_; uint8_t v_isSharedCheck_5429_; 
v_val_5418_ = lean_ctor_get(v___x_5417_, 0);
v_isSharedCheck_5429_ = !lean_is_exclusive(v___x_5417_);
if (v_isSharedCheck_5429_ == 0)
{
v___x_5420_ = v___x_5417_;
v_isShared_5421_ = v_isSharedCheck_5429_;
goto v_resetjp_5419_;
}
else
{
lean_inc(v_val_5418_);
lean_dec(v___x_5417_);
v___x_5420_ = lean_box(0);
v_isShared_5421_ = v_isSharedCheck_5429_;
goto v_resetjp_5419_;
}
v_resetjp_5419_:
{
lean_object* v___x_5423_; 
if (v_isShared_5421_ == 0)
{
lean_ctor_set_tag(v___x_5420_, 2);
v___x_5423_ = v___x_5420_;
goto v_reusejp_5422_;
}
else
{
lean_object* v_reuseFailAlloc_5428_; 
v_reuseFailAlloc_5428_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5428_, 0, v_val_5418_);
v___x_5423_ = v_reuseFailAlloc_5428_;
goto v_reusejp_5422_;
}
v_reusejp_5422_:
{
lean_object* v___x_5424_; lean_object* v___x_5426_; 
v___x_5424_ = lean_box(0);
if (v_isShared_5405_ == 0)
{
lean_ctor_set_tag(v___x_5404_, 1);
lean_ctor_set(v___x_5404_, 1, v___x_5424_);
lean_ctor_set(v___x_5404_, 0, v___x_5423_);
v___x_5426_ = v___x_5404_;
goto v_reusejp_5425_;
}
else
{
lean_object* v_reuseFailAlloc_5427_; 
v_reuseFailAlloc_5427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5427_, 0, v___x_5423_);
lean_ctor_set(v_reuseFailAlloc_5427_, 1, v___x_5424_);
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
else
{
lean_object* v___x_5430_; 
lean_dec(v___x_5417_);
lean_del_object(v___x_5404_);
v___x_5430_ = lean_box(0);
return v___x_5430_;
}
}
}
else
{
lean_object* v___x_5431_; lean_object* v___x_5432_; lean_object* v___x_5434_; 
lean_dec(v_val_5398_);
lean_dec(v_openDecls_5396_);
lean_dec(v_currNamespace_5395_);
v___x_5431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5431_, 0, v___x_5406_);
v___x_5432_ = lean_box(0);
if (v_isShared_5405_ == 0)
{
lean_ctor_set_tag(v___x_5404_, 1);
lean_ctor_set(v___x_5404_, 1, v___x_5432_);
lean_ctor_set(v___x_5404_, 0, v___x_5431_);
v___x_5434_ = v___x_5404_;
goto v_reusejp_5433_;
}
else
{
lean_object* v_reuseFailAlloc_5435_; 
v_reuseFailAlloc_5435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5435_, 0, v___x_5431_);
lean_ctor_set(v_reuseFailAlloc_5435_, 1, v___x_5432_);
v___x_5434_ = v_reuseFailAlloc_5435_;
goto v_reusejp_5433_;
}
v_reusejp_5433_:
{
return v___x_5434_;
}
}
}
}
}
else
{
lean_object* v___x_5439_; 
lean_dec(v_ident_5397_);
lean_dec(v_openDecls_5396_);
lean_dec(v_currNamespace_5395_);
v___x_5439_ = lean_box(0);
return v___x_5439_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore___boxed(lean_object* v_env_5440_, lean_object* v_opts_5441_, lean_object* v_currNamespace_5442_, lean_object* v_openDecls_5443_, lean_object* v_ident_5444_){
_start:
{
lean_object* v_res_5445_; 
v_res_5445_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(v_env_5440_, v_opts_5441_, v_currNamespace_5442_, v_openDecls_5443_, v_ident_5444_);
lean_dec_ref(v_opts_5441_);
lean_dec_ref(v_env_5440_);
return v_res_5445_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0(lean_object* v_env_5446_, lean_object* v_as_5447_, lean_object* v_as_x27_5448_, lean_object* v_b_5449_, lean_object* v_a_5450_){
_start:
{
lean_object* v___x_5451_; 
v___x_5451_ = l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(v_env_5446_, v_as_x27_5448_, v_b_5449_);
return v___x_5451_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___boxed(lean_object* v_env_5452_, lean_object* v_as_5453_, lean_object* v_as_x27_5454_, lean_object* v_b_5455_, lean_object* v_a_5456_){
_start:
{
lean_object* v_res_5457_; 
v_res_5457_ = l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0(v_env_5452_, v_as_5453_, v_as_x27_5454_, v_b_5455_, v_a_5456_);
lean_dec_ref(v_b_5455_);
lean_dec(v_as_x27_5454_);
lean_dec(v_as_5453_);
lean_dec_ref(v_env_5452_);
return v_res_5457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_resolveParserName(lean_object* v_ctx_5458_, lean_object* v_id_5459_, uint8_t v_unsetExporting_5460_){
_start:
{
lean_object* v___y_5462_; 
if (v_unsetExporting_5460_ == 0)
{
lean_object* v_toParserModuleContext_5468_; lean_object* v_env_5469_; 
v_toParserModuleContext_5468_ = lean_ctor_get(v_ctx_5458_, 1);
v_env_5469_ = lean_ctor_get(v_toParserModuleContext_5468_, 0);
lean_inc_ref(v_env_5469_);
v___y_5462_ = v_env_5469_;
goto v___jp_5461_;
}
else
{
lean_object* v_toParserModuleContext_5470_; lean_object* v_env_5471_; uint8_t v___x_5472_; lean_object* v___x_5473_; 
v_toParserModuleContext_5470_ = lean_ctor_get(v_ctx_5458_, 1);
v_env_5471_ = lean_ctor_get(v_toParserModuleContext_5470_, 0);
v___x_5472_ = 0;
lean_inc_ref(v_env_5471_);
v___x_5473_ = l_Lean_Environment_setExporting(v_env_5471_, v___x_5472_);
v___y_5462_ = v___x_5473_;
goto v___jp_5461_;
}
v___jp_5461_:
{
lean_object* v_toParserModuleContext_5463_; lean_object* v_options_5464_; lean_object* v_currNamespace_5465_; lean_object* v_openDecls_5466_; lean_object* v___x_5467_; 
v_toParserModuleContext_5463_ = lean_ctor_get(v_ctx_5458_, 1);
lean_inc_ref(v_toParserModuleContext_5463_);
lean_dec_ref(v_ctx_5458_);
v_options_5464_ = lean_ctor_get(v_toParserModuleContext_5463_, 1);
lean_inc_ref(v_options_5464_);
v_currNamespace_5465_ = lean_ctor_get(v_toParserModuleContext_5463_, 2);
lean_inc(v_currNamespace_5465_);
v_openDecls_5466_ = lean_ctor_get(v_toParserModuleContext_5463_, 3);
lean_inc(v_openDecls_5466_);
lean_dec_ref(v_toParserModuleContext_5463_);
v___x_5467_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(v___y_5462_, v_options_5464_, v_currNamespace_5465_, v_openDecls_5466_, v_id_5459_);
lean_dec_ref(v_options_5464_);
lean_dec_ref(v___y_5462_);
return v___x_5467_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_resolveParserName___boxed(lean_object* v_ctx_5474_, lean_object* v_id_5475_, lean_object* v_unsetExporting_5476_){
_start:
{
uint8_t v_unsetExporting_boxed_5477_; lean_object* v_res_5478_; 
v_unsetExporting_boxed_5477_ = lean_unbox(v_unsetExporting_5476_);
v_res_5478_ = l_Lean_Parser_ParserContext_resolveParserName(v_ctx_5474_, v_id_5475_, v_unsetExporting_boxed_5477_);
return v_res_5478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_resolveParserName(lean_object* v_id_5479_, lean_object* v_a_5480_, lean_object* v_a_5481_){
_start:
{
lean_object* v___x_5483_; lean_object* v_toCold_5484_; lean_object* v_env_5485_; lean_object* v_currNamespace_5486_; lean_object* v_openDecls_5487_; lean_object* v___x_5488_; lean_object* v___x_5489_; uint8_t v_tag_5490_; 
v___x_5483_ = lean_st_ref_get(v_a_5481_);
v_toCold_5484_ = lean_ctor_get(v_a_5480_, 0);
v_env_5485_ = lean_ctor_get(v___x_5483_, 0);
lean_inc_ref(v_env_5485_);
lean_dec(v___x_5483_);
v_currNamespace_5486_ = lean_ctor_get(v_toCold_5484_, 4);
v_openDecls_5487_ = lean_ctor_get(v_toCold_5484_, 5);
v___x_5488_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_5480_);
lean_inc(v_openDecls_5487_);
lean_inc(v_currNamespace_5486_);
v___x_5489_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(v_env_5485_, v___x_5488_, v_currNamespace_5486_, v_openDecls_5487_, v_id_5479_);
lean_dec_ref(v___x_5488_);
lean_dec_ref(v_env_5485_);
v_tag_5490_ = 0;
struct lean_results_1 _res = {v___x_5489_, v_tag_5490_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_resolveParserName___boxed(lean_object* v_id_5491_, lean_object* v_a_5492_, lean_object* v_a_5493_, lean_object* v_a_5494_){
_start:
{
lean_object* v_res_5495_; 
{
struct lean_results_1 _res = l_Lean_Parser_resolveParserName(v_id_5491_, v_a_5492_, v_a_5493_);
v_res_5495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5495_, 0, _res.v0);
}
lean_dec(v_a_5493_);
lean_dec_ref(v_a_5492_);
return v_res_5495_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0(lean_object* v_x_5496_, lean_object* v_x_5497_){
_start:
{
if (!lean_is_scalar(v_x_5496_))
{
if (!lean_is_scalar(v_x_5497_))
{
lean_object* v_val_5501_; lean_object* v_val_5502_; uint8_t v___x_5503_; 
v_val_5501_ = lean_ctor_get(v_x_5496_, 0);
v_val_5502_ = lean_ctor_get(v_x_5497_, 0);
v___x_5503_ = l_Lean_Parser_instBEqError_beq(v_val_5501_, v_val_5502_);
return v___x_5503_;
}
else
{
uint8_t v___x_5500_; 
v___x_5500_ = 0;
return v___x_5500_;
}
}
else
{
if (!lean_is_scalar(v_x_5497_))
{
uint8_t v___x_5499_; 
v___x_5499_ = 0;
return v___x_5499_;
}
else
{
uint8_t v___x_5498_; 
v___x_5498_ = 1;
return v___x_5498_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0___boxed(lean_object* v_x_5504_, lean_object* v_x_5505_){
_start:
{
uint8_t v_res_5506_; lean_object* v_r_5507_; 
v_res_5506_ = l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0(v_x_5504_, v_x_5505_);
lean_dec(v_x_5505_);
lean_dec(v_x_5504_);
v_r_5507_ = lean_box(v_res_5506_);
return v_r_5507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___lam__0(uint8_t v___x_5508_, lean_object* v_ctx_5509_){
_start:
{
lean_object* v_toParserModuleContext_5510_; lean_object* v_toInputContext_5511_; lean_object* v_toCacheableParserContext_5512_; lean_object* v_tokens_5513_; lean_object* v___x_5515_; uint8_t v_isShared_5516_; uint8_t v_isSharedCheck_5538_; 
v_toParserModuleContext_5510_ = lean_ctor_get(v_ctx_5509_, 1);
v_toInputContext_5511_ = lean_ctor_get(v_ctx_5509_, 0);
v_toCacheableParserContext_5512_ = lean_ctor_get(v_ctx_5509_, 2);
v_tokens_5513_ = lean_ctor_get(v_ctx_5509_, 3);
v_isSharedCheck_5538_ = !lean_is_exclusive(v_ctx_5509_);
if (v_isSharedCheck_5538_ == 0)
{
v___x_5515_ = v_ctx_5509_;
v_isShared_5516_ = v_isSharedCheck_5538_;
goto v_resetjp_5514_;
}
else
{
lean_inc(v_tokens_5513_);
lean_inc(v_toCacheableParserContext_5512_);
lean_inc(v_toParserModuleContext_5510_);
lean_inc(v_toInputContext_5511_);
lean_dec(v_ctx_5509_);
v___x_5515_ = lean_box(0);
v_isShared_5516_ = v_isSharedCheck_5538_;
goto v_resetjp_5514_;
}
v_resetjp_5514_:
{
lean_object* v_env_5517_; lean_object* v_options_5518_; lean_object* v_currNamespace_5519_; lean_object* v_openDecls_5520_; lean_object* v___x_5522_; uint8_t v_isShared_5523_; uint8_t v_isSharedCheck_5537_; 
v_env_5517_ = lean_ctor_get(v_toParserModuleContext_5510_, 0);
v_options_5518_ = lean_ctor_get(v_toParserModuleContext_5510_, 1);
v_currNamespace_5519_ = lean_ctor_get(v_toParserModuleContext_5510_, 2);
v_openDecls_5520_ = lean_ctor_get(v_toParserModuleContext_5510_, 3);
v_isSharedCheck_5537_ = !lean_is_exclusive(v_toParserModuleContext_5510_);
if (v_isSharedCheck_5537_ == 0)
{
v___x_5522_ = v_toParserModuleContext_5510_;
v_isShared_5523_ = v_isSharedCheck_5537_;
goto v_resetjp_5521_;
}
else
{
lean_inc(v_openDecls_5520_);
lean_inc(v_currNamespace_5519_);
lean_inc(v_options_5518_);
lean_inc(v_env_5517_);
lean_dec(v_toParserModuleContext_5510_);
v___x_5522_ = lean_box(0);
v_isShared_5523_ = v_isSharedCheck_5537_;
goto v_resetjp_5521_;
}
v_resetjp_5521_:
{
lean_object* v___x_5524_; uint8_t v___y_5526_; lean_object* v___x_5534_; uint8_t v___x_5535_; 
v___x_5524_ = ((lean_object*)(l_Lean_Parser_evalInsideQuot___lam__0___closed__2));
v___x_5534_ = l_Lean_Parser_internal_parseQuotWithCurrentStage;
v___x_5535_ = l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(v_options_5518_, v___x_5534_);
if (v___x_5535_ == 0)
{
uint8_t v___x_5536_; 
v___x_5536_ = 1;
v___y_5526_ = v___x_5536_;
goto v___jp_5525_;
}
else
{
v___y_5526_ = v___x_5508_;
goto v___jp_5525_;
}
v___jp_5525_:
{
lean_object* v___x_5527_; lean_object* v___x_5529_; 
v___x_5527_ = l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(v_options_5518_, v___x_5524_, v___y_5526_);
if (v_isShared_5523_ == 0)
{
lean_ctor_set(v___x_5522_, 1, v___x_5527_);
v___x_5529_ = v___x_5522_;
goto v_reusejp_5528_;
}
else
{
lean_object* v_reuseFailAlloc_5533_; 
v_reuseFailAlloc_5533_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5533_, 0, v_env_5517_);
lean_ctor_set(v_reuseFailAlloc_5533_, 1, v___x_5527_);
lean_ctor_set(v_reuseFailAlloc_5533_, 2, v_currNamespace_5519_);
lean_ctor_set(v_reuseFailAlloc_5533_, 3, v_openDecls_5520_);
v___x_5529_ = v_reuseFailAlloc_5533_;
goto v_reusejp_5528_;
}
v_reusejp_5528_:
{
lean_object* v___x_5531_; 
if (v_isShared_5516_ == 0)
{
lean_ctor_set(v___x_5515_, 1, v___x_5529_);
v___x_5531_ = v___x_5515_;
goto v_reusejp_5530_;
}
else
{
lean_object* v_reuseFailAlloc_5532_; 
v_reuseFailAlloc_5532_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5532_, 0, v_toInputContext_5511_);
lean_ctor_set(v_reuseFailAlloc_5532_, 1, v___x_5529_);
lean_ctor_set(v_reuseFailAlloc_5532_, 2, v_toCacheableParserContext_5512_);
lean_ctor_set(v_reuseFailAlloc_5532_, 3, v_tokens_5513_);
v___x_5531_ = v_reuseFailAlloc_5532_;
goto v_reusejp_5530_;
}
v_reusejp_5530_:
{
return v___x_5531_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___lam__0___boxed(lean_object* v___x_5539_, lean_object* v_ctx_5540_){
_start:
{
uint8_t v___x_815__boxed_5541_; lean_object* v_res_5542_; 
v___x_815__boxed_5541_ = lean_unbox(v___x_5539_);
v_res_5542_ = l_Lean_Parser_parserOfStackFn___lam__0(v___x_815__boxed_5541_, v_ctx_5540_);
return v_res_5542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn(lean_object* v_offset_5550_, lean_object* v_ctx_5551_, lean_object* v_s_5552_){
_start:
{
lean_object* v_stxStack_5553_; lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5556_; uint8_t v___x_5557_; 
v_stxStack_5553_ = lean_ctor_get(v_s_5552_, 0);
v___x_5554_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5553_);
v___x_5555_ = lean_unsigned_to_nat(1u);
v___x_5556_ = lean_nat_add(v_offset_5550_, v___x_5555_);
v___x_5557_ = lean_nat_dec_lt(v___x_5554_, v___x_5556_);
lean_dec(v___x_5556_);
if (v___x_5557_ == 0)
{
lean_object* v___x_5558_; lean_object* v___x_5559_; lean_object* v___x_5560_; 
v___x_5558_ = lean_nat_sub(v___x_5554_, v_offset_5550_);
lean_dec(v___x_5554_);
v___x_5559_ = lean_nat_sub(v___x_5558_, v___x_5555_);
lean_dec(v___x_5558_);
v___x_5560_ = l_Lean_Parser_SyntaxStack_get_x21(v_stxStack_5553_, v___x_5559_);
lean_dec(v___x_5559_);
if (lean_obj_tag(v___x_5560_) == 3)
{
uint8_t v___x_5572_; lean_object* v___x_5573_; 
v___x_5572_ = 1;
lean_inc_ref(v___x_5560_);
lean_inc_ref(v_ctx_5551_);
v___x_5573_ = l_Lean_Parser_ParserContext_resolveParserName(v_ctx_5551_, v___x_5560_, v___x_5572_);
if (!lean_is_scalar(v___x_5573_))
{
lean_object* v_head_5583_; lean_object* v_tail_5584_; lean_object* v_iniSz_5585_; lean_object* v_s_5587_; 
v_head_5583_ = lean_ctor_get(v___x_5573_, 0);
lean_inc(v_head_5583_);
v_tail_5584_ = lean_ctor_get(v___x_5573_, 1);
lean_inc(v_tail_5584_);
lean_dec_ref_known(v___x_5573_, 2);
v_iniSz_5585_ = l_Lean_Parser_ParserState_stackSize(v_s_5552_);
switch(lean_obj_tag(v_head_5583_))
{
case 0:
{
if (!lean_is_scalar(v_tail_5584_))
{
lean_dec_ref_known(v_tail_5584_, 2);
lean_dec_ref_known(v_head_5583_, 1);
lean_dec(v_iniSz_5585_);
lean_dec_ref(v_ctx_5551_);
goto v___jp_5561_;
}
else
{
lean_object* v_cat_5597_; lean_object* v___x_5598_; 
lean_dec_ref_known(v___x_5560_, 4);
v_cat_5597_ = lean_ctor_get(v_head_5583_, 0);
lean_inc(v_cat_5597_);
lean_dec_ref_known(v_head_5583_, 1);
v___x_5598_ = l_Lean_Parser_categoryParserFn(v_cat_5597_, v_ctx_5551_, v_s_5552_);
v_s_5587_ = v___x_5598_;
goto v___jp_5586_;
}
}
case 1:
{
if (!lean_is_scalar(v_tail_5584_))
{
lean_dec_ref_known(v_tail_5584_, 2);
lean_dec_ref_known(v_head_5583_, 1);
lean_dec(v_iniSz_5585_);
lean_dec_ref(v_ctx_5551_);
goto v___jp_5561_;
}
else
{
lean_object* v_decl_5599_; lean_object* v___x_5600_; lean_object* v___f_5601_; lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5604_; 
lean_dec_ref_known(v___x_5560_, 4);
v_decl_5599_ = lean_ctor_get(v_head_5583_, 0);
lean_inc(v_decl_5599_);
lean_dec_ref_known(v_head_5583_, 1);
v___x_5600_ = lean_box(v___x_5557_);
v___f_5601_ = lean_alloc_closure((void*)(l_Lean_Parser_parserOfStackFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5601_, 0, v___x_5600_);
v___x_5602_ = lean_box(0);
v___x_5603_ = lean_alloc_closure((void*)(l_Lean_Parser_evalParserConst), 4, 2);
lean_closure_set(v___x_5603_, 0, v_decl_5599_);
lean_closure_set(v___x_5603_, 1, v___x_5602_);
v___x_5604_ = l_Lean_Parser_adaptUncacheableContextFn(v___f_5601_, v___x_5603_, v_ctx_5551_, v_s_5552_);
v_s_5587_ = v___x_5604_;
goto v___jp_5586_;
}
}
case 2:
{
if (!lean_is_scalar(v_tail_5584_))
{
lean_dec_ref_known(v_tail_5584_, 2);
lean_dec_ref_known(v_head_5583_, 1);
lean_dec(v_iniSz_5585_);
lean_dec_ref(v_ctx_5551_);
goto v___jp_5561_;
}
else
{
lean_object* v_p_5605_; 
v_p_5605_ = lean_ctor_get(v_head_5583_, 0);
lean_inc_ref(v_p_5605_);
lean_dec_ref_known(v_head_5583_, 1);
if (lean_ptr_tag(v_p_5605_) == 0)
{
lean_object* v_p_5606_; lean_object* v_fn_5607_; lean_object* v___x_5608_; 
lean_dec_ref_known(v___x_5560_, 4);
v_p_5606_ = lean_ctor_get(v_p_5605_, 0);
lean_inc(v_p_5606_);
lean_dec_ref_known(v_p_5605_, 1);
v_fn_5607_ = lean_ctor_get(v_p_5606_, 1);
lean_inc_ref(v_fn_5607_);
lean_dec(v_p_5606_);
v___x_5608_ = lean_apply_2(v_fn_5607_, v_ctx_5551_, v_s_5552_);
v_s_5587_ = v___x_5608_;
goto v___jp_5586_;
}
else
{
lean_object* v___x_5609_; lean_object* v___x_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; lean_object* v___x_5618_; lean_object* v___x_5619_; 
lean_dec_ref(v_p_5605_);
lean_dec(v_iniSz_5585_);
lean_dec_ref(v_ctx_5551_);
v___x_5609_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__3));
v___x_5610_ = lean_box(0);
v___x_5611_ = l_Lean_Syntax_formatStx(v___x_5560_, v___x_5610_, v___x_5557_);
v___x_5612_ = l_Std_Format_defWidth;
v___x_5613_ = lean_unsigned_to_nat(0u);
v___x_5614_ = l_Std_Format_pretty(v___x_5611_, v___x_5612_, v___x_5613_, v___x_5613_);
v___x_5615_ = lean_string_append(v___x_5609_, v___x_5614_);
lean_dec_ref(v___x_5614_);
v___x_5616_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__4));
v___x_5617_ = lean_string_append(v___x_5615_, v___x_5616_);
v___x_5618_ = lean_box(0);
v___x_5619_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5552_, v___x_5617_, v___x_5618_, v___x_5572_);
return v___x_5619_;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_5586_:
{
lean_object* v_errorMsg_5588_; lean_object* v___x_5589_; uint8_t v___x_5590_; 
v_errorMsg_5588_ = lean_ctor_get(v_s_5587_, 4);
v___x_5589_ = lean_box(0);
v___x_5590_ = l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0(v_errorMsg_5588_, v___x_5589_);
if (v___x_5590_ == 0)
{
lean_dec(v_iniSz_5585_);
return v_s_5587_;
}
else
{
lean_object* v___x_5591_; lean_object* v___x_5592_; uint8_t v___x_5593_; 
v___x_5591_ = l_Lean_Parser_ParserState_stackSize(v_s_5587_);
v___x_5592_ = lean_nat_add(v_iniSz_5585_, v___x_5555_);
lean_dec(v_iniSz_5585_);
v___x_5593_ = lean_nat_dec_eq(v___x_5591_, v___x_5592_);
lean_dec(v___x_5592_);
lean_dec(v___x_5591_);
if (v___x_5593_ == 0)
{
lean_object* v___x_5594_; lean_object* v___x_5595_; lean_object* v___x_5596_; 
v___x_5594_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__2));
v___x_5595_ = lean_box(0);
v___x_5596_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5587_, v___x_5594_, v___x_5595_, v___x_5590_);
return v___x_5596_;
}
else
{
return v_s_5587_;
}
}
}
}
else
{
lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v___x_5579_; lean_object* v___x_5580_; lean_object* v___x_5581_; lean_object* v___x_5582_; 
lean_dec_ref(v_ctx_5551_);
v___x_5574_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__1));
v___x_5575_ = lean_box(0);
v___x_5576_ = l_Lean_Syntax_formatStx(v___x_5560_, v___x_5575_, v___x_5557_);
v___x_5577_ = l_Std_Format_defWidth;
v___x_5578_ = lean_unsigned_to_nat(0u);
v___x_5579_ = l_Std_Format_pretty(v___x_5576_, v___x_5577_, v___x_5578_, v___x_5578_);
v___x_5580_ = lean_string_append(v___x_5574_, v___x_5579_);
lean_dec_ref(v___x_5579_);
v___x_5581_ = lean_box(0);
v___x_5582_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5552_, v___x_5580_, v___x_5581_, v___x_5572_);
return v___x_5582_;
}
}
else
{
lean_object* v___x_5620_; lean_object* v___x_5621_; uint8_t v___x_5622_; lean_object* v___x_5623_; 
lean_dec(v___x_5560_);
lean_dec_ref(v_ctx_5551_);
v___x_5620_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__5));
v___x_5621_ = lean_box(0);
v___x_5622_ = 1;
v___x_5623_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5552_, v___x_5620_, v___x_5621_, v___x_5622_);
return v___x_5623_;
}
v___jp_5561_:
{
lean_object* v___x_5562_; lean_object* v___x_5563_; lean_object* v___x_5564_; lean_object* v___x_5565_; lean_object* v___x_5566_; lean_object* v___x_5567_; lean_object* v___x_5568_; lean_object* v___x_5569_; uint8_t v___x_5570_; lean_object* v___x_5571_; 
v___x_5562_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__0));
v___x_5563_ = lean_box(0);
v___x_5564_ = l_Lean_Syntax_formatStx(v___x_5560_, v___x_5563_, v___x_5557_);
v___x_5565_ = l_Std_Format_defWidth;
v___x_5566_ = lean_unsigned_to_nat(0u);
v___x_5567_ = l_Std_Format_pretty(v___x_5564_, v___x_5565_, v___x_5566_, v___x_5566_);
v___x_5568_ = lean_string_append(v___x_5562_, v___x_5567_);
lean_dec_ref(v___x_5567_);
v___x_5569_ = lean_box(0);
v___x_5570_ = 1;
v___x_5571_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5552_, v___x_5568_, v___x_5569_, v___x_5570_);
return v___x_5571_;
}
}
else
{
lean_object* v___x_5624_; lean_object* v___x_5625_; lean_object* v___x_5626_; 
lean_dec(v___x_5554_);
lean_dec_ref(v_ctx_5551_);
v___x_5624_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__6));
v___x_5625_ = lean_box(0);
v___x_5626_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5552_, v___x_5624_, v___x_5625_, v___x_5557_);
return v___x_5626_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___boxed(lean_object* v_offset_5627_, lean_object* v_ctx_5628_, lean_object* v_s_5629_){
_start:
{
lean_object* v_res_5630_; 
v_res_5630_ = l_Lean_Parser_parserOfStackFn(v_offset_5627_, v_ctx_5628_, v_s_5629_);
lean_dec(v_offset_5627_);
return v_res_5630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__0(lean_object* v_prec_5631_, lean_object* v_x_5632_){
_start:
{
lean_object* v_quotDepth_5633_; uint8_t v_suppressInsideQuot_5634_; lean_object* v_savedPos_x3f_5635_; lean_object* v_forbiddenTks_5636_; lean_object* v___x_5638_; uint8_t v_isShared_5639_; uint8_t v_isSharedCheck_5643_; 
v_quotDepth_5633_ = lean_ctor_get(v_x_5632_, 1);
v_suppressInsideQuot_5634_ = lean_ctor_get_uint8(v_x_5632_, sizeof(void*)*4);
v_savedPos_x3f_5635_ = lean_ctor_get(v_x_5632_, 2);
v_forbiddenTks_5636_ = lean_ctor_get(v_x_5632_, 3);
v_isSharedCheck_5643_ = !lean_is_exclusive(v_x_5632_);
if (v_isSharedCheck_5643_ == 0)
{
lean_object* v_unused_5644_; 
v_unused_5644_ = lean_ctor_get(v_x_5632_, 0);
lean_dec(v_unused_5644_);
v___x_5638_ = v_x_5632_;
v_isShared_5639_ = v_isSharedCheck_5643_;
goto v_resetjp_5637_;
}
else
{
lean_inc(v_forbiddenTks_5636_);
lean_inc(v_savedPos_x3f_5635_);
lean_inc(v_quotDepth_5633_);
lean_dec(v_x_5632_);
v___x_5638_ = lean_box(0);
v_isShared_5639_ = v_isSharedCheck_5643_;
goto v_resetjp_5637_;
}
v_resetjp_5637_:
{
lean_object* v___x_5641_; 
if (v_isShared_5639_ == 0)
{
lean_ctor_set(v___x_5638_, 0, v_prec_5631_);
v___x_5641_ = v___x_5638_;
goto v_reusejp_5640_;
}
else
{
lean_object* v_reuseFailAlloc_5642_; 
v_reuseFailAlloc_5642_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_5642_, 0, v_prec_5631_);
lean_ctor_set(v_reuseFailAlloc_5642_, 1, v_quotDepth_5633_);
lean_ctor_set(v_reuseFailAlloc_5642_, 2, v_savedPos_x3f_5635_);
lean_ctor_set(v_reuseFailAlloc_5642_, 3, v_forbiddenTks_5636_);
lean_ctor_set_uint8(v_reuseFailAlloc_5642_, sizeof(void*)*4, v_suppressInsideQuot_5634_);
v___x_5641_ = v_reuseFailAlloc_5642_;
goto v_reusejp_5640_;
}
v_reusejp_5640_:
{
return v___x_5641_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__1(lean_object* v___y_5645_){
_start:
{
lean_inc(v___y_5645_);
return v___y_5645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__1___boxed(lean_object* v___y_5646_){
_start:
{
lean_object* v_res_5647_; 
v_res_5647_ = l_Lean_Parser_parserOfStack___lam__1(v___y_5646_);
lean_dec(v___y_5646_);
return v_res_5647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__2(lean_object* v___y_5648_){
_start:
{
lean_inc_ref(v___y_5648_);
return v___y_5648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__2___boxed(lean_object* v___y_5649_){
_start:
{
lean_object* v_res_5650_; 
v_res_5650_ = l_Lean_Parser_parserOfStack___lam__2(v___y_5649_);
lean_dec_ref(v___y_5649_);
return v_res_5650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack(lean_object* v_offset_5657_, lean_object* v_prec_5658_){
_start:
{
lean_object* v___f_5659_; lean_object* v___x_5660_; lean_object* v___x_5661_; lean_object* v___x_5662_; lean_object* v___x_5663_; 
v___f_5659_ = lean_alloc_closure((void*)(l_Lean_Parser_parserOfStack___lam__0), 2, 1);
lean_closure_set(v___f_5659_, 0, v_prec_5658_);
v___x_5660_ = ((lean_object*)(l_Lean_Parser_parserOfStack___closed__2));
v___x_5661_ = lean_alloc_closure((void*)(l_Lean_Parser_parserOfStackFn___boxed), 3, 1);
lean_closure_set(v___x_5661_, 0, v_offset_5657_);
v___x_5662_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptCacheableContextFn), 4, 2);
lean_closure_set(v___x_5662_, 0, v___f_5659_);
lean_closure_set(v___x_5662_, 1, v___x_5661_);
v___x_5663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5663_, 0, v___x_5660_);
lean_ctor_set(v___x_5663_, 1, v___x_5662_);
return v___x_5663_;
}
}
lean_object* runtime_initialize_Lean_Parser_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_ScopedEnvExtension(uint8_t builtin);
lean_object* runtime_initialize_Lean_BuiltinDocAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Parser_Extension(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Parser_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ScopedEnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_BuiltinDocAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_builtinTokenTable = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_builtinTokenTable);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_builtinSyntaxNodeKindSetRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_builtinSyntaxNodeKindSetRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_builtinParserCategoriesRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_builtinParserCategoriesRef);
lean_dec_ref(res);
l_Lean_Parser_ParserExtension_instInhabitedState_default = _init_l_Lean_Parser_ParserExtension_instInhabitedState_default();
lean_mark_persistent(l_Lean_Parser_ParserExtension_instInhabitedState_default);
l_Lean_Parser_ParserExtension_instInhabitedState = _init_l_Lean_Parser_ParserExtension_instInhabitedState();
lean_mark_persistent(l_Lean_Parser_ParserExtension_instInhabitedState);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserAliasesRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserAliasesRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserAlias2kindRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserAlias2kindRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserAliases2infoRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserAliases2infoRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserAttributeHooks = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserAttributeHooks);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserExtension);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_internal_parseQuotWithCurrentStage = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_internal_parseQuotWithCurrentStage);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_aliasExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_aliasExtension);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Parser_Extension(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_Parser_mkInputContext___auto__1 = _init_l_Lean_Parser_mkInputContext___auto__1();
lean_mark_persistent(l_Lean_Parser_mkInputContext___auto__1);
l_Lean_Parser_registerBuiltinParserAttribute___auto__1 = _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1();
lean_mark_persistent(l_Lean_Parser_registerBuiltinParserAttribute___auto__1);
l_Lean_Parser_mkParserAttributeImpl___auto__1 = _init_l_Lean_Parser_mkParserAttributeImpl___auto__1();
lean_mark_persistent(l_Lean_Parser_mkParserAttributeImpl___auto__1);
l_Lean_Parser_registerBuiltinDynamicParserAttribute___auto__1 = _init_l_Lean_Parser_registerBuiltinDynamicParserAttribute___auto__1();
lean_mark_persistent(l_Lean_Parser_registerBuiltinDynamicParserAttribute___auto__1);
l_Lean_Parser_registerParserCategory___auto__1 = _init_l_Lean_Parser_registerParserCategory___auto__1();
lean_mark_persistent(l_Lean_Parser_registerParserCategory___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Parser_Basic(uint8_t builtin);
lean_object* initialize_Lean_ScopedEnvExtension(uint8_t builtin);
lean_object* initialize_Lean_BuiltinDocAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Parser_Extension(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Parser_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ScopedEnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_BuiltinDocAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Parser_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Parser_Extension(builtin);
}
#ifdef __cplusplus
}
#endif
