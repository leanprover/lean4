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
lean_object* l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_nodeWithAntiquot(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_withCache(lean_object*, lean_object*);
lean_object* l_Lean_Parser_sepBy(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_sepBy1(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_unicodeSymbol___redArg(lean_object*, lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerScopedEnvExtension___redArg(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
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
lean_object* l_Lean_Attribute_Builtin_getPrio(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_registerBuiltinAttribute(lean_object*);
lean_object* l_Lean_registerAttributeImplBuilder(lean_object*, lean_object*);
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
lean_object* l_Lean_Attribute_Builtin_ensureNoArgs(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l___private_Lean_ToExpr_0__Lean_Name_toExprAux(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_declareBuiltin(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_declareBuiltinDocStringAndRanges(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_registerAttributeOfBuilder(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_andthenFn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserFn_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_allErrors(lean_object*);
lean_object* l_Lean_Parser_ParserState_toErrorMsg(lean_object*, lean_object*);
uint8_t l_Lean_Parser_InputContext_atEnd(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkError(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_builtinTokenTable;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_builtinSyntaxNodeKindSetRef;
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinNodeKind(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_builtinParserCategoriesRef;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "parser category `"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` has already been defined"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__1 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory(lean_object*, lean_object*, uint8_t);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_throwUnknownParserCategory___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "unknown parser category `"};
static const lean_object* l_Lean_Parser_throwUnknownParserCategory___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_throwUnknownParserCategory___redArg___closed__0_value;
static const lean_string_object l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1 = (const lean_object*)&l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_throwUnknownParserCategory___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_throwUnknownParserCategory(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Parser_addLeadingParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addTrailingParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addParser(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addParserTokens(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "invalid builtin parser `"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`, "};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_AliasTable_getConst___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "parser `"};
static const lean_object* l_Lean_Parser_AliasTable_getConst___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_AliasTable_getConst___redArg___closed__0_value;
static const lean_string_object l_Lean_Parser_AliasTable_getConst___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "` was not found"};
static const lean_object* l_Lean_Parser_AliasTable_getConst___redArg___closed__1 = (const lean_object*)&l_Lean_Parser_AliasTable_getConst___redArg___closed__1_value;
static const lean_string_object l_Lean_Parser_AliasTable_getConst___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "` is not a constant, it takes one argument"};
static const lean_object* l_Lean_Parser_AliasTable_getConst___redArg___closed__2 = (const lean_object*)&l_Lean_Parser_AliasTable_getConst___redArg___closed__2_value;
static const lean_string_object l_Lean_Parser_AliasTable_getConst___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "` is not a constant, it takes two arguments"};
static const lean_object* l_Lean_Parser_AliasTable_getConst___redArg___closed__3 = (const lean_object*)&l_Lean_Parser_AliasTable_getConst___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_AliasTable_getUnary___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "` does not take one argument"};
static const lean_object* l_Lean_Parser_AliasTable_getUnary___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_AliasTable_getUnary___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_AliasTable_getBinary___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "` does not take two arguments"};
static const lean_object* l_Lean_Parser_AliasTable_getBinary___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_AliasTable_getBinary___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserAliasesRef;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserAlias2kindRef;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserAliases2infoRef;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Parser_getParserAliasInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Parser_getParserAliasInfo___closed__0 = (const lean_object*)&l_Lean_Parser_getParserAliasInfo___closed__0_value;
static const lean_ctor_object l_Lean_Parser_getParserAliasInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_getParserAliasInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Parser_getParserAliasInfo___closed__1 = (const lean_object*)&l_Lean_Parser_getParserAliasInfo___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_getParserAliasInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getParserAliasInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerAlias(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Parser_isParserAlias(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_isParserAlias___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxKindOfParserAlias_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxKindOfParserAlias_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ensureUnaryParserAlias(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ensureUnaryParserAlias___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ensureBinaryParserAlias(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ensureBinaryParserAlias___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ensureConstantParserAlias(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantUnsafe(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescrCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstant(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstant___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserAttributeHooks;
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserAttributeHook(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserAttributeHook___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_runParserAttributeHooks(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_runParserAttributeHooks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "failed to load parser `"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`: "};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parserExtension;
LEAN_EXPORT lean_object* l_Lean_Parser_getParserCategory_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getParserCategory_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_isParserCategory(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_isParserCategory___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Parser_getSyntaxNodeKindCategories___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___closed__0 = (const lean_object*)&l_Lean_Parser_getSyntaxNodeKindCategories___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addParserCategory(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_addParserCategory___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_leadingIdentBehavior(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_leadingIdentBehavior___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Parser_evalParserConst_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_evalParserConst___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_evalParserConst(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinParser(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinLeadingParser(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinLeadingParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinTrailingParser(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addToken(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_addToken___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Parser_runParserCategory(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_declareBuiltinParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_declareBuiltinParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_declareLeadingBuiltinParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "addBuiltinLeadingParser"};
static const lean_object* l_Lean_Parser_declareLeadingBuiltinParser___closed__0 = (const lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__0_value;
static const lean_ctor_object l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value_aux_1),((lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 143, 237, 9, 185, 72, 31, 190)}};
static const lean_object* l_Lean_Parser_declareLeadingBuiltinParser___closed__1 = (const lean_object*)&l_Lean_Parser_declareLeadingBuiltinParser___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_declareLeadingBuiltinParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_declareLeadingBuiltinParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_declareTrailingBuiltinParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "addBuiltinTrailingParser"};
static const lean_object* l_Lean_Parser_declareTrailingBuiltinParser___closed__0 = (const lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__0_value;
static const lean_ctor_object l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value_aux_1),((lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 81, 8, 5, 195, 158, 30, 32)}};
static const lean_object* l_Lean_Parser_declareTrailingBuiltinParser___closed__1 = (const lean_object*)&l_Lean_Parser_declareTrailingBuiltinParser___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_declareTrailingBuiltinParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_declareTrailingBuiltinParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_getParserPriority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "Invalid parser attribute: No argument or numeral expected"};
static const lean_object* l_Lean_Parser_getParserPriority___closed__0 = (const lean_object*)&l_Lean_Parser_getParserPriority___closed__0_value;
static const lean_ctor_object l_Lean_Parser_getParserPriority___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_getParserPriority___closed__0_value)}};
static const lean_object* l_Lean_Parser_getParserPriority___closed__1 = (const lean_object*)&l_Lean_Parser_getParserPriority___closed__1_value;
static const lean_string_object l_Lean_Parser_getParserPriority___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "Invalid parser attribute: Numeral expected, but found `"};
static const lean_object* l_Lean_Parser_getParserPriority___closed__2 = (const lean_object*)&l_Lean_Parser_getParserPriority___closed__2_value;
static const lean_ctor_object l_Lean_Parser_getParserPriority___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_getParserPriority___closed__3 = (const lean_object*)&l_Lean_Parser_getParserPriority___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Parser_getParserPriority(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 99, .m_capacity = 99, .m_length = 98, .m_data = "Unexpected type for parser declaration: Parsers must have type `Parser` or `TrailingParser`, but `"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__0_value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` has type"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__2 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__2_value;
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "`declName` should be in Lean.Parser.Category"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___closed__0 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___closed__0_value;
static lean_once_cell_t l_Lean_Parser_registerBuiltinParserAttribute___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_registerBuiltinParserAttribute___closed__1;
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Category"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___closed__2 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___closed__2_value;
static const lean_string_object l_Lean_Parser_registerBuiltinParserAttribute___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Builtin parser"};
static const lean_object* l_Lean_Parser_registerBuiltinParserAttribute___closed__3 = (const lean_object*)&l_Lean_Parser_registerBuiltinParserAttribute___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "invalid parser `"};
static const lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__0 = (const lean_object*)&l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__0_value;
static lean_once_cell_t l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1;
static lean_once_cell_t l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2;
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___closed__0 = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl___auto__1;
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_mkParserAttributeImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "parser"};
static const lean_object* l_Lean_Parser_mkParserAttributeImpl___closed__0 = (const lean_object*)&l_Lean_Parser_mkParserAttributeImpl___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinDynamicParserAttribute___auto__1;
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinDynamicParserAttribute(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinDynamicParserAttribute___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "invalid parser attribute implementation builder arguments"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "parserAttr"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(126, 245, 154, 169, 111, 55, 1, 167)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserCategory___auto__1;
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserCategory(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "aliasExtension"};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Parser_mkParserOfConstantUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(10, 155, 76, 129, 210, 58, 191, 8)}};
static const lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_Parser_resolveParserName(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_3_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_);
v___x_4_ = lean_st_mk_ref(v___x_3_);
v___x_5_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5_, 0, v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2____boxed(lean_object* v_a_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_12_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_13_ = lean_st_mk_ref(v___x_12_);
v___x_14_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2____boxed(lean_object* v_a_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_();
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinNodeKind(lean_object* v_k_17_){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_19_ = l_Lean_Parser_builtinSyntaxNodeKindSetRef;
v___x_20_ = lean_st_ref_take(v___x_19_);
v___x_21_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v___x_20_, v_k_17_);
v___x_22_ = lean_st_ref_put(v___x_19_, v___x_21_);
v___x_23_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_23_, 0, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinNodeKind___boxed(lean_object* v_k_24_, lean_object* v_a_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_Lean_Parser_registerBuiltinNodeKind(v_k_24_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_61_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_62_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_61_);
lean_dec_ref(v___x_62_);
v___x_63_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_64_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_63_);
lean_dec_ref(v___x_64_);
v___x_65_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_66_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_65_);
lean_dec_ref(v___x_66_);
v___x_67_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_68_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_67_);
lean_dec_ref(v___x_68_);
v___x_69_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_70_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_69_);
lean_dec_ref(v___x_70_);
v___x_71_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__11_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_72_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_71_);
lean_dec_ref(v___x_72_);
v___x_73_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__13_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_74_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_73_);
lean_dec_ref(v___x_74_);
v___x_75_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__15_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_76_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_75_);
lean_dec_ref(v___x_76_);
v___x_77_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_78_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_77_);
lean_dec_ref(v___x_78_);
v___x_79_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_80_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_79_);
lean_dec_ref(v___x_80_);
v___x_81_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_));
v___x_82_ = l_Lean_Parser_registerBuiltinNodeKind(v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2____boxed(lean_object* v_a_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_();
return v_res_84_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_85_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_86_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_86_, 0, v___x_85_);
return v___x_86_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_88_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_);
v___x_89_ = lean_st_mk_ref(v___x_88_);
v___x_90_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2____boxed(lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_();
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(lean_object* v_catName_95_){
_start:
{
lean_object* v___x_96_; uint8_t v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_96_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__0));
v___x_97_ = 1;
v___x_98_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_catName_95_, v___x_97_);
v___x_99_ = lean_string_append(v___x_96_, v___x_98_);
lean_dec_ref(v___x_98_);
v___x_100_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg___closed__1));
v___x_101_ = lean_string_append(v___x_99_, v___x_100_);
v___x_102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined(lean_object* v_00_u03b1_103_, lean_object* v_catName_104_){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(v_catName_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_106_, lean_object* v_x_107_, lean_object* v_x_108_, lean_object* v_x_109_){
_start:
{
lean_object* v_ks_110_; lean_object* v_vs_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_135_; 
v_ks_110_ = lean_ctor_get(v_x_106_, 0);
v_vs_111_ = lean_ctor_get(v_x_106_, 1);
v_isSharedCheck_135_ = !lean_is_exclusive(v_x_106_);
if (v_isSharedCheck_135_ == 0)
{
v___x_113_ = v_x_106_;
v_isShared_114_ = v_isSharedCheck_135_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_vs_111_);
lean_inc(v_ks_110_);
lean_dec(v_x_106_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_135_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_115_ = lean_array_get_size(v_ks_110_);
v___x_116_ = lean_nat_dec_lt(v_x_107_, v___x_115_);
if (v___x_116_ == 0)
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_120_; 
lean_dec(v_x_107_);
v___x_117_ = lean_array_push(v_ks_110_, v_x_108_);
v___x_118_ = lean_array_push(v_vs_111_, v_x_109_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 1, v___x_118_);
lean_ctor_set(v___x_113_, 0, v___x_117_);
v___x_120_ = v___x_113_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_121_, 1, v___x_118_);
v___x_120_ = v_reuseFailAlloc_121_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
return v___x_120_;
}
}
else
{
lean_object* v_k_x27_122_; uint8_t v___x_123_; 
v_k_x27_122_ = lean_array_fget_borrowed(v_ks_110_, v_x_107_);
v___x_123_ = lean_name_eq(v_x_108_, v_k_x27_122_);
if (v___x_123_ == 0)
{
lean_object* v___x_125_; 
if (v_isShared_114_ == 0)
{
v___x_125_ = v___x_113_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_ks_110_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_vs_111_);
v___x_125_ = v_reuseFailAlloc_129_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = lean_unsigned_to_nat(1u);
v___x_127_ = lean_nat_add(v_x_107_, v___x_126_);
lean_dec(v_x_107_);
v_x_106_ = v___x_125_;
v_x_107_ = v___x_127_;
goto _start;
}
}
else
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
v___x_130_ = lean_array_fset(v_ks_110_, v_x_107_, v_x_108_);
v___x_131_ = lean_array_fset(v_vs_111_, v_x_107_, v_x_109_);
lean_dec(v_x_107_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 1, v___x_131_);
lean_ctor_set(v___x_113_, 0, v___x_130_);
v___x_133_ = v___x_113_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v___x_131_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4___redArg(lean_object* v_n_136_, lean_object* v_k_137_, lean_object* v_v_138_){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = lean_unsigned_to_nat(0u);
v___x_140_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5___redArg(v_n_136_, v___x_139_, v_k_137_, v_v_138_);
return v___x_140_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_141_; 
v___x_141_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(lean_object* v_x_142_, size_t v_x_143_, size_t v_x_144_, lean_object* v_x_145_, lean_object* v_x_146_){
_start:
{
if (lean_ptr_tag(v_x_142_) == 0)
{
lean_object* v_es_147_; size_t v___x_148_; size_t v___x_149_; lean_object* v_j_150_; lean_object* v___x_151_; uint8_t v___x_152_; 
v_es_147_ = lean_ctor_get(v_x_142_, 0);
v___x_148_ = ((size_t)31ULL);
v___x_149_ = lean_usize_land(v_x_143_, v___x_148_);
v_j_150_ = lean_usize_to_nat(v___x_149_);
v___x_151_ = lean_array_get_size(v_es_147_);
v___x_152_ = lean_nat_dec_lt(v_j_150_, v___x_151_);
if (v___x_152_ == 0)
{
lean_dec(v_j_150_);
lean_dec(v_x_146_);
lean_dec(v_x_145_);
return v_x_142_;
}
else
{
lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_192_; 
lean_inc_ref(v_es_147_);
v_isSharedCheck_192_ = !lean_is_exclusive(v_x_142_);
if (v_isSharedCheck_192_ == 0)
{
lean_object* v_unused_193_; 
v_unused_193_ = lean_ctor_get(v_x_142_, 0);
lean_dec(v_unused_193_);
v___x_154_ = v_x_142_;
v_isShared_155_ = v_isSharedCheck_192_;
goto v_resetjp_153_;
}
else
{
lean_dec(v_x_142_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_192_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
lean_object* v_xs_156_; lean_object* v_v_157_; lean_object* v___x_158_; lean_object* v_xs_x27_159_; lean_object* v___y_161_; 
v_xs_156_ = lean_ensure_exclusive_array(v_es_147_);
v_v_157_ = lean_array_fget_borrowed(v_xs_156_, v_j_150_);
v___x_158_ = lean_box(0);
v_xs_x27_159_ = lean_array_fset_exclusive_no_dec(v_xs_156_, v_j_150_, v___x_158_);
switch(lean_obj_tag(v_v_157_))
{
case 0:
{
lean_object* v_key_166_; lean_object* v_val_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_177_; 
v_key_166_ = lean_ctor_get(v_v_157_, 0);
v_val_167_ = lean_ctor_get(v_v_157_, 1);
v_isSharedCheck_177_ = !lean_is_exclusive(v_v_157_);
if (v_isSharedCheck_177_ == 0)
{
v___x_169_ = v_v_157_;
v_isShared_170_ = v_isSharedCheck_177_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_val_167_);
lean_inc(v_key_166_);
lean_dec(v_v_157_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_177_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
uint8_t v___x_171_; 
v___x_171_ = lean_name_eq(v_x_145_, v_key_166_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; 
lean_del_object(v___x_169_);
v___x_172_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_166_, v_val_167_, v_x_145_, v_x_146_);
v___x_173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
v___y_161_ = v___x_173_;
goto v___jp_160_;
}
else
{
lean_object* v___x_175_; 
lean_dec(v_val_167_);
lean_dec(v_key_166_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 1, v_x_146_);
lean_ctor_set(v___x_169_, 0, v_x_145_);
v___x_175_ = v___x_169_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_x_145_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v_x_146_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
v___y_161_ = v___x_175_;
goto v___jp_160_;
}
}
}
}
case 1:
{
lean_object* v_node_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_190_; 
v_node_178_ = lean_ctor_get(v_v_157_, 0);
v_isSharedCheck_190_ = !lean_is_exclusive(v_v_157_);
if (v_isSharedCheck_190_ == 0)
{
v___x_180_ = v_v_157_;
v_isShared_181_ = v_isSharedCheck_190_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_node_178_);
lean_dec(v_v_157_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_190_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
size_t v___x_182_; size_t v___x_183_; size_t v___x_184_; size_t v___x_185_; lean_object* v___x_186_; lean_object* v___x_188_; 
v___x_182_ = ((size_t)5ULL);
v___x_183_ = lean_usize_shift_right(v_x_143_, v___x_182_);
v___x_184_ = ((size_t)1ULL);
v___x_185_ = lean_usize_add(v_x_144_, v___x_184_);
v___x_186_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_node_178_, v___x_183_, v___x_185_, v_x_145_, v_x_146_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 0, v___x_186_);
v___x_188_ = v___x_180_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_186_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
v___y_161_ = v___x_188_;
goto v___jp_160_;
}
}
}
case 2:
{
lean_object* v___x_191_; 
v___x_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_191_, 0, v_x_145_);
lean_ctor_set(v___x_191_, 1, v_x_146_);
v___y_161_ = v___x_191_;
goto v___jp_160_;
}
default: LEAN_UNREACHABLE();
}
v___jp_160_:
{
lean_object* v___x_162_; lean_object* v___x_164_; 
v___x_162_ = lean_array_fset(v_xs_x27_159_, v_j_150_, v___y_161_);
lean_dec(v_j_150_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 0, v___x_162_);
v___x_164_ = v___x_154_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_162_);
v___x_164_ = v_reuseFailAlloc_165_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
return v___x_164_;
}
}
}
}
}
else
{
lean_object* v_ks_194_; lean_object* v_vs_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_213_; 
v_ks_194_ = lean_ctor_get(v_x_142_, 0);
v_vs_195_ = lean_ctor_get(v_x_142_, 1);
v_isSharedCheck_213_ = !lean_is_exclusive(v_x_142_);
if (v_isSharedCheck_213_ == 0)
{
v___x_197_ = v_x_142_;
v_isShared_198_ = v_isSharedCheck_213_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_vs_195_);
lean_inc(v_ks_194_);
lean_dec(v_x_142_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_213_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_200_; 
if (v_isShared_198_ == 0)
{
v___x_200_ = v___x_197_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_ks_194_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v_vs_195_);
v___x_200_ = v_reuseFailAlloc_212_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
lean_object* v_newNode_201_; size_t v___x_202_; uint8_t v___x_203_; 
v_newNode_201_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4___redArg(v___x_200_, v_x_145_, v_x_146_);
v___x_202_ = ((size_t)7ULL);
v___x_203_ = lean_usize_dec_le(v___x_202_, v_x_144_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_204_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_201_);
v___x_205_ = lean_unsigned_to_nat(4u);
v___x_206_ = lean_nat_dec_lt(v___x_204_, v___x_205_);
lean_dec(v___x_204_);
if (v___x_206_ == 0)
{
lean_object* v_ks_207_; lean_object* v_vs_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v_ks_207_ = lean_ctor_get(v_newNode_201_, 0);
lean_inc_ref(v_ks_207_);
v_vs_208_ = lean_ctor_get(v_newNode_201_, 1);
lean_inc_ref(v_vs_208_);
lean_dec_ref(v_newNode_201_);
v___x_209_ = lean_unsigned_to_nat(0u);
v___x_210_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___closed__0);
v___x_211_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(v_x_144_, v_ks_207_, v_vs_208_, v___x_209_, v___x_210_);
lean_dec_ref(v_vs_208_);
lean_dec_ref(v_ks_207_);
return v___x_211_;
}
else
{
return v_newNode_201_;
}
}
else
{
return v_newNode_201_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(size_t v_depth_214_, lean_object* v_keys_215_, lean_object* v_vals_216_, lean_object* v_i_217_, lean_object* v_entries_218_){
_start:
{
lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_219_ = lean_array_get_size(v_keys_215_);
v___x_220_ = lean_nat_dec_lt(v_i_217_, v___x_219_);
if (v___x_220_ == 0)
{
lean_dec(v_i_217_);
return v_entries_218_;
}
else
{
lean_object* v_k_221_; lean_object* v_v_222_; uint64_t v___y_224_; 
v_k_221_ = lean_array_fget_borrowed(v_keys_215_, v_i_217_);
v_v_222_ = lean_array_fget_borrowed(v_vals_216_, v_i_217_);
if (lean_obj_tag(v_k_221_) == 0)
{
uint64_t v___x_235_; 
v___x_235_ = 1723ULL;
v___y_224_ = v___x_235_;
goto v___jp_223_;
}
else
{
uint64_t v_hash_236_; 
v_hash_236_ = lean_ctor_get_uint64(v_k_221_, sizeof(void*)*2);
v___y_224_ = v_hash_236_;
goto v___jp_223_;
}
v___jp_223_:
{
size_t v_h_225_; size_t v___x_226_; lean_object* v___x_227_; size_t v___x_228_; size_t v___x_229_; size_t v___x_230_; size_t v_h_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v_h_225_ = lean_uint64_to_usize(v___y_224_);
v___x_226_ = ((size_t)5ULL);
v___x_227_ = lean_unsigned_to_nat(1u);
v___x_228_ = ((size_t)1ULL);
v___x_229_ = lean_usize_sub(v_depth_214_, v___x_228_);
v___x_230_ = lean_usize_mul(v___x_226_, v___x_229_);
v_h_231_ = lean_usize_shift_right(v_h_225_, v___x_230_);
v___x_232_ = lean_nat_add(v_i_217_, v___x_227_);
lean_dec(v_i_217_);
lean_inc(v_v_222_);
lean_inc(v_k_221_);
v___x_233_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_entries_218_, v_h_231_, v_depth_214_, v_k_221_, v_v_222_);
v_i_217_ = v___x_232_;
v_entries_218_ = v___x_233_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_237_, lean_object* v_keys_238_, lean_object* v_vals_239_, lean_object* v_i_240_, lean_object* v_entries_241_){
_start:
{
size_t v_depth_boxed_242_; lean_object* v_res_243_; 
v_depth_boxed_242_ = lean_unbox_usize(v_depth_237_);
lean_dec(v_depth_237_);
v_res_243_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(v_depth_boxed_242_, v_keys_238_, v_vals_239_, v_i_240_, v_entries_241_);
lean_dec_ref(v_vals_239_);
lean_dec_ref(v_keys_238_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg___boxed(lean_object* v_x_244_, lean_object* v_x_245_, lean_object* v_x_246_, lean_object* v_x_247_, lean_object* v_x_248_){
_start:
{
size_t v_x_510__boxed_249_; size_t v_x_511__boxed_250_; lean_object* v_res_251_; 
v_x_510__boxed_249_ = lean_unbox_usize(v_x_245_);
lean_dec(v_x_245_);
v_x_511__boxed_250_ = lean_unbox_usize(v_x_246_);
lean_dec(v_x_246_);
v_res_251_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_x_244_, v_x_510__boxed_249_, v_x_511__boxed_250_, v_x_247_, v_x_248_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(lean_object* v_x_252_, lean_object* v_x_253_, lean_object* v_x_254_){
_start:
{
uint64_t v___y_256_; 
if (lean_obj_tag(v_x_253_) == 0)
{
uint64_t v___x_260_; 
v___x_260_ = 1723ULL;
v___y_256_ = v___x_260_;
goto v___jp_255_;
}
else
{
uint64_t v_hash_261_; 
v_hash_261_ = lean_ctor_get_uint64(v_x_253_, sizeof(void*)*2);
v___y_256_ = v_hash_261_;
goto v___jp_255_;
}
v___jp_255_:
{
size_t v___x_257_; size_t v___x_258_; lean_object* v___x_259_; 
v___x_257_ = lean_uint64_to_usize(v___y_256_);
v___x_258_ = ((size_t)1ULL);
v___x_259_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_x_252_, v___x_257_, v___x_258_, v_x_253_, v_x_254_);
return v___x_259_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_262_, lean_object* v_k_263_, uint8_t v_miss_264_, size_t v_i_265_){
_start:
{
size_t v___x_266_; uint8_t v___x_267_; 
v___x_266_ = lean_array_size(v_keys_262_);
v___x_267_ = lean_usize_dec_lt(v_i_265_, v___x_266_);
if (v___x_267_ == 0)
{
return v_miss_264_;
}
else
{
lean_object* v_key_268_; uint8_t v___x_269_; 
v_key_268_ = lean_array_uget_borrowed(v_keys_262_, v_i_265_);
v___x_269_ = lean_name_eq(v_k_263_, v_key_268_);
if (v___x_269_ == 0)
{
size_t v___x_270_; size_t v___x_271_; 
v___x_270_ = ((size_t)1ULL);
v___x_271_ = lean_usize_add(v_i_265_, v___x_270_);
v_i_265_ = v___x_271_;
goto _start;
}
else
{
return v___x_269_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_273_, lean_object* v_k_274_, lean_object* v_miss_275_, lean_object* v_i_276_){
_start:
{
uint8_t v_miss_boxed_277_; size_t v_i_boxed_278_; uint8_t v_res_279_; lean_object* v_r_280_; 
v_miss_boxed_277_ = lean_unbox(v_miss_275_);
v_i_boxed_278_ = lean_unbox_usize(v_i_276_);
lean_dec(v_i_276_);
v_res_279_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(v_keys_273_, v_k_274_, v_miss_boxed_277_, v_i_boxed_278_);
lean_dec(v_k_274_);
lean_dec_ref(v_keys_273_);
v_r_280_ = lean_box(v_res_279_);
return v_r_280_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(lean_object* v_x_281_, size_t v_x_282_, lean_object* v_x_283_){
_start:
{
if (lean_ptr_tag(v_x_281_) == 0)
{
lean_object* v_es_284_; lean_object* v___x_285_; size_t v___x_286_; size_t v___x_287_; lean_object* v_j_288_; lean_object* v___x_289_; 
v_es_284_ = lean_ctor_get(v_x_281_, 0);
v___x_285_ = lean_box(2);
v___x_286_ = ((size_t)31ULL);
v___x_287_ = lean_usize_land(v_x_282_, v___x_286_);
v_j_288_ = lean_usize_to_nat(v___x_287_);
v___x_289_ = lean_array_get_borrowed(v___x_285_, v_es_284_, v_j_288_);
lean_dec(v_j_288_);
switch(lean_obj_tag(v___x_289_))
{
case 0:
{
lean_object* v_key_290_; uint8_t v___x_291_; 
v_key_290_ = lean_ctor_get(v___x_289_, 0);
v___x_291_ = lean_name_eq(v_x_283_, v_key_290_);
return v___x_291_;
}
case 1:
{
lean_object* v_node_292_; size_t v___x_293_; size_t v___x_294_; 
v_node_292_ = lean_ctor_get(v___x_289_, 0);
v___x_293_ = ((size_t)5ULL);
v___x_294_ = lean_usize_shift_right(v_x_282_, v___x_293_);
v_x_281_ = v_node_292_;
v_x_282_ = v___x_294_;
goto _start;
}
case 2:
{
uint8_t v___x_296_; 
v___x_296_ = 0;
return v___x_296_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_297_; uint8_t v___x_298_; size_t v_i_299_; uint8_t v___x_300_; 
v_ks_297_ = lean_ctor_get(v_x_281_, 0);
v___x_298_ = 0;
v_i_299_ = ((size_t)0ULL);
v___x_300_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(v_ks_297_, v_x_283_, v___x_298_, v_i_299_);
return v___x_300_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg___boxed(lean_object* v_x_301_, lean_object* v_x_302_, lean_object* v_x_303_){
_start:
{
size_t v_x_696__boxed_304_; uint8_t v_res_305_; lean_object* v_r_306_; 
v_x_696__boxed_304_ = lean_unbox_usize(v_x_302_);
lean_dec(v_x_302_);
v_res_305_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(v_x_301_, v_x_696__boxed_304_, v_x_303_);
lean_dec(v_x_303_);
lean_dec_ref(v_x_301_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(lean_object* v_x_307_, lean_object* v_x_308_){
_start:
{
uint64_t v___y_310_; 
if (lean_obj_tag(v_x_308_) == 0)
{
uint64_t v___x_313_; 
v___x_313_ = 1723ULL;
v___y_310_ = v___x_313_;
goto v___jp_309_;
}
else
{
uint64_t v_hash_314_; 
v_hash_314_ = lean_ctor_get_uint64(v_x_308_, sizeof(void*)*2);
v___y_310_ = v_hash_314_;
goto v___jp_309_;
}
v___jp_309_:
{
size_t v___x_311_; uint8_t v___x_312_; 
v___x_311_ = lean_uint64_to_usize(v___y_310_);
v___x_312_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(v_x_307_, v___x_311_, v_x_308_);
return v___x_312_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg___boxed(lean_object* v_x_315_, lean_object* v_x_316_){
_start:
{
uint8_t v_res_317_; lean_object* v_r_318_; 
v_res_317_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_x_315_, v_x_316_);
lean_dec(v_x_316_);
lean_dec_ref(v_x_315_);
v_r_318_ = lean_box(v_res_317_);
return v_r_318_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore(lean_object* v_categories_319_, lean_object* v_catName_320_, lean_object* v_initial_321_){
_start:
{
uint8_t v___x_322_; 
v___x_322_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_categories_319_, v_catName_320_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_319_, v_catName_320_, v_initial_321_);
v___x_324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
return v___x_324_;
}
else
{
lean_object* v___x_325_; 
lean_dec_ref(v_initial_321_);
lean_dec_ref(v_categories_319_);
v___x_325_ = l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(v_catName_320_);
return v___x_325_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0(lean_object* v_00_u03b2_326_, lean_object* v_x_327_, lean_object* v_x_328_){
_start:
{
uint8_t v___x_329_; 
v___x_329_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_x_327_, v_x_328_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___boxed(lean_object* v_00_u03b2_330_, lean_object* v_x_331_, lean_object* v_x_332_){
_start:
{
uint8_t v_res_333_; lean_object* v_r_334_; 
v_res_333_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0(v_00_u03b2_330_, v_x_331_, v_x_332_);
lean_dec(v_x_332_);
lean_dec_ref(v_x_331_);
v_r_334_ = lean_box(v_res_333_);
return v_r_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1(lean_object* v_00_u03b2_335_, lean_object* v_x_336_, lean_object* v_x_337_, lean_object* v_x_338_){
_start:
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_x_336_, v_x_337_, v_x_338_);
return v___x_339_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0(lean_object* v_00_u03b2_340_, lean_object* v_x_341_, size_t v_x_342_, lean_object* v_x_343_){
_start:
{
uint8_t v___x_344_; 
v___x_344_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___redArg(v_x_341_, v_x_342_, v_x_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0___boxed(lean_object* v_00_u03b2_345_, lean_object* v_x_346_, lean_object* v_x_347_, lean_object* v_x_348_){
_start:
{
size_t v_x_777__boxed_349_; uint8_t v_res_350_; lean_object* v_r_351_; 
v_x_777__boxed_349_ = lean_unbox_usize(v_x_347_);
lean_dec(v_x_347_);
v_res_350_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0(v_00_u03b2_345_, v_x_346_, v_x_777__boxed_349_, v_x_348_);
lean_dec(v_x_348_);
lean_dec_ref(v_x_346_);
v_r_351_ = lean_box(v_res_350_);
return v_r_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2(lean_object* v_00_u03b2_352_, lean_object* v_x_353_, size_t v_x_354_, size_t v_x_355_, lean_object* v_x_356_, lean_object* v_x_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___redArg(v_x_353_, v_x_354_, v_x_355_, v_x_356_, v_x_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2___boxed(lean_object* v_00_u03b2_359_, lean_object* v_x_360_, lean_object* v_x_361_, lean_object* v_x_362_, lean_object* v_x_363_, lean_object* v_x_364_){
_start:
{
size_t v_x_788__boxed_365_; size_t v_x_789__boxed_366_; lean_object* v_res_367_; 
v_x_788__boxed_365_ = lean_unbox_usize(v_x_361_);
lean_dec(v_x_361_);
v_x_789__boxed_366_ = lean_unbox_usize(v_x_362_);
lean_dec(v_x_362_);
v_res_367_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2(v_00_u03b2_359_, v_x_360_, v_x_788__boxed_365_, v_x_789__boxed_366_, v_x_363_, v_x_364_);
return v_res_367_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_368_, lean_object* v_keys_369_, lean_object* v_vals_370_, lean_object* v_heq_371_, lean_object* v_k_372_, uint8_t v_miss_373_, size_t v_i_374_){
_start:
{
uint8_t v___x_375_; 
v___x_375_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___redArg(v_keys_369_, v_k_372_, v_miss_373_, v_i_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_376_, lean_object* v_keys_377_, lean_object* v_vals_378_, lean_object* v_heq_379_, lean_object* v_k_380_, lean_object* v_miss_381_, lean_object* v_i_382_){
_start:
{
uint8_t v_miss_boxed_383_; size_t v_i_boxed_384_; uint8_t v_res_385_; lean_object* v_r_386_; 
v_miss_boxed_383_ = lean_unbox(v_miss_381_);
v_i_boxed_384_ = lean_unbox_usize(v_i_382_);
lean_dec(v_i_382_);
v_res_385_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0_spec__0_spec__1(v_00_u03b2_376_, v_keys_377_, v_vals_378_, v_heq_379_, v_k_380_, v_miss_boxed_383_, v_i_boxed_384_);
lean_dec(v_k_380_);
lean_dec_ref(v_vals_378_);
lean_dec_ref(v_keys_377_);
v_r_386_ = lean_box(v_res_385_);
return v_r_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_387_, lean_object* v_n_388_, lean_object* v_k_389_, lean_object* v_v_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4___redArg(v_n_388_, v_k_389_, v_v_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_392_, size_t v_depth_393_, lean_object* v_keys_394_, lean_object* v_vals_395_, lean_object* v_heq_396_, lean_object* v_i_397_, lean_object* v_entries_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___redArg(v_depth_393_, v_keys_394_, v_vals_395_, v_i_397_, v_entries_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_400_, lean_object* v_depth_401_, lean_object* v_keys_402_, lean_object* v_vals_403_, lean_object* v_heq_404_, lean_object* v_i_405_, lean_object* v_entries_406_){
_start:
{
size_t v_depth_boxed_407_; lean_object* v_res_408_; 
v_depth_boxed_407_ = lean_unbox_usize(v_depth_401_);
lean_dec(v_depth_401_);
v_res_408_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__5(v_00_u03b2_400_, v_depth_boxed_407_, v_keys_402_, v_vals_403_, v_heq_404_, v_i_405_, v_entries_406_);
lean_dec_ref(v_vals_403_);
lean_dec_ref(v_keys_402_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_409_, lean_object* v_x_410_, lean_object* v_x_411_, lean_object* v_x_412_, lean_object* v_x_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1_spec__2_spec__4_spec__5___redArg(v_x_410_, v_x_411_, v_x_412_, v_x_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(lean_object* v_e_415_){
_start:
{
if (lean_ptr_tag(v_e_415_) == 0)
{
lean_object* v_a_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_425_; 
v_a_417_ = lean_ctor_get(v_e_415_, 0);
v_isSharedCheck_425_ = !lean_is_exclusive(v_e_415_);
if (v_isSharedCheck_425_ == 0)
{
v___x_419_ = v_e_415_;
v_isShared_420_ = v_isSharedCheck_425_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_a_417_);
lean_dec(v_e_415_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_425_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v___x_421_; lean_object* v___x_423_; 
v___x_421_ = lean_mk_io_user_error(v_a_417_);
if (v_isShared_420_ == 0)
{
lean_ctor_set_tag(v___x_419_, 1);
lean_ctor_set(v___x_419_, 0, v___x_421_);
v___x_423_ = v___x_419_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_421_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
else
{
lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_433_; 
v_a_426_ = lean_ctor_get(v_e_415_, 0);
v_isSharedCheck_433_ = !lean_is_exclusive(v_e_415_);
if (v_isSharedCheck_433_ == 0)
{
v___x_428_ = v_e_415_;
v_isShared_429_ = v_isSharedCheck_433_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v_e_415_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_433_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_431_; 
if (v_isShared_429_ == 0)
{
lean_ctor_set_tag(v___x_428_, 0);
v___x_431_ = v___x_428_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_a_426_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg___boxed(lean_object* v_e_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v_e_434_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0(lean_object* v_00_u03b1_437_, lean_object* v_e_438_){
_start:
{
lean_object* v___x_440_; 
v___x_440_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v_e_438_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___boxed(lean_object* v_00_u03b1_441_, lean_object* v_e_442_, lean_object* v_a_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0(v_00_u03b1_441_, v_e_442_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory(lean_object* v_catName_448_, lean_object* v_declName_449_, uint8_t v_behavior_450_){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_452_ = l_Lean_Parser_builtinParserCategoriesRef;
v___x_453_ = lean_st_ref_get(v___x_452_);
v___x_454_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_455_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0));
v___x_456_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_456_, 0, v_declName_449_);
lean_ctor_set(v___x_456_, 1, v___x_454_);
lean_ctor_set(v___x_456_, 2, v___x_455_);
lean_ctor_set_uint8(v___x_456_, sizeof(void*)*3, v_behavior_450_);
v___x_457_ = l___private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore(v___x_453_, v_catName_448_, v___x_456_);
v___x_458_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_457_);
if (lean_ptr_tag(v___x_458_) == 0)
{
lean_object* v_a_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_468_; 
v_a_459_ = lean_ctor_get(v___x_458_, 0);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_468_ == 0)
{
v___x_461_ = v___x_458_;
v_isShared_462_ = v_isSharedCheck_468_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_a_459_);
lean_dec(v___x_458_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_468_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_466_; 
v___x_463_ = lean_box(0);
v___x_464_ = lean_st_ref_swap(v___x_452_, v_a_459_);
lean_dec(v___x_464_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 0, v___x_463_);
v___x_466_ = v___x_461_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v___x_463_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
}
}
}
else
{
lean_object* v_a_469_; lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_476_; 
v_a_469_ = lean_ctor_get(v___x_458_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_476_ == 0)
{
v___x_471_ = v___x_458_;
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
else
{
lean_inc(v_a_469_);
lean_dec(v___x_458_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_474_; 
if (v_isShared_472_ == 0)
{
v___x_474_ = v___x_471_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_a_469_);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___boxed(lean_object* v_catName_477_, lean_object* v_declName_478_, lean_object* v_behavior_479_, lean_object* v_a_480_){
_start:
{
uint8_t v_behavior_boxed_481_; lean_object* v_res_482_; 
v_behavior_boxed_481_ = lean_unbox(v_behavior_479_);
v_res_482_ = l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory(v_catName_477_, v_declName_478_, v_behavior_boxed_481_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___redArg(lean_object* v_x_483_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = lean_obj_tag_nat(v_x_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___redArg___boxed(lean_object* v_x_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_Lean_Parser_AliasValue_ctorIdx___impl___redArg(v_x_485_);
lean_dec_ref(v_x_485_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl(lean_object* v_00_u03b1_487_, lean_object* v_x_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = lean_obj_tag_nat(v_x_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorIdx___impl___boxed(lean_object* v_00_u03b1_490_, lean_object* v_x_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Lean_Parser_AliasValue_ctorIdx___impl(v_00_u03b1_490_, v_x_491_);
lean_dec_ref(v_x_491_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim___redArg(lean_object* v_t_493_, lean_object* v_k_494_){
_start:
{
lean_object* v_p_495_; lean_object* v___x_496_; 
v_p_495_ = lean_ctor_get(v_t_493_, 0);
lean_inc(v_p_495_);
lean_dec_ref(v_t_493_);
v___x_496_ = lean_apply_1(v_k_494_, v_p_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim(lean_object* v_00_u03b1_497_, lean_object* v_motive_498_, lean_object* v_ctorIdx_499_, lean_object* v_t_500_, lean_object* v_h_501_, lean_object* v_k_502_){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_500_, v_k_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_ctorElim___boxed(lean_object* v_00_u03b1_504_, lean_object* v_motive_505_, lean_object* v_ctorIdx_506_, lean_object* v_t_507_, lean_object* v_h_508_, lean_object* v_k_509_){
_start:
{
lean_object* v_res_510_; 
v_res_510_ = l_Lean_Parser_AliasValue_ctorElim(v_00_u03b1_504_, v_motive_505_, v_ctorIdx_506_, v_t_507_, v_h_508_, v_k_509_);
lean_dec(v_ctorIdx_506_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_const_elim___redArg(lean_object* v_t_511_, lean_object* v_const_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_511_, v_const_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_const_elim(lean_object* v_00_u03b1_514_, lean_object* v_motive_515_, lean_object* v_t_516_, lean_object* v_h_517_, lean_object* v_const_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_516_, v_const_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_unary_elim___redArg(lean_object* v_t_520_, lean_object* v_unary_521_){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_520_, v_unary_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_unary_elim(lean_object* v_00_u03b1_523_, lean_object* v_motive_524_, lean_object* v_t_525_, lean_object* v_h_526_, lean_object* v_unary_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_525_, v_unary_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_binary_elim___redArg(lean_object* v_t_529_, lean_object* v_binary_530_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_529_, v_binary_530_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasValue_binary_elim(lean_object* v_00_u03b1_532_, lean_object* v_motive_533_, lean_object* v_t_534_, lean_object* v_h_535_, lean_object* v_binary_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = l_Lean_Parser_AliasValue_ctorElim___redArg(v_t_534_, v_binary_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorIdx___impl(lean_object* v_x_538_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = lean_obj_tag_nat(v_x_538_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorIdx___impl___boxed(lean_object* v_x_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorIdx___impl(v_x_540_);
lean_dec_ref(v_x_540_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(lean_object* v_t_542_, lean_object* v_k_543_){
_start:
{
switch(lean_ptr_tag(v_t_542_))
{
case 0:
{
lean_object* v_val_544_; lean_object* v___x_545_; 
v_val_544_ = lean_ctor_get(v_t_542_, 0);
lean_inc_ref(v_val_544_);
lean_dec_ref_known(v_t_542_, 1);
v___x_545_ = lean_apply_1(v_k_543_, v_val_544_);
return v___x_545_;
}
case 1:
{
lean_object* v_val_546_; lean_object* v___x_547_; 
v_val_546_ = lean_ctor_get(v_t_542_, 0);
lean_inc(v_val_546_);
lean_dec_ref_known(v_t_542_, 1);
v___x_547_ = lean_apply_1(v_k_543_, v_val_546_);
return v___x_547_;
}
case 2:
{
lean_object* v_catName_548_; lean_object* v_declName_549_; uint8_t v_behavior_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
v_catName_548_ = lean_ctor_get(v_t_542_, 0);
lean_inc(v_catName_548_);
v_declName_549_ = lean_ctor_get(v_t_542_, 1);
lean_inc(v_declName_549_);
v_behavior_550_ = lean_ctor_get_uint8(v_t_542_, sizeof(void*)*2);
lean_dec_ref_known(v_t_542_, 2);
v___x_551_ = lean_box(v_behavior_550_);
v___x_552_ = lean_apply_3(v_k_543_, v_catName_548_, v_declName_549_, v___x_551_);
return v___x_552_;
}
case 3:
{
lean_object* v_catName_553_; lean_object* v_declName_554_; uint8_t v_leading_555_; lean_object* v_firstTokens_556_; lean_object* v_prio_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v_catName_553_ = lean_ctor_get(v_t_542_, 0);
lean_inc(v_catName_553_);
v_declName_554_ = lean_ctor_get(v_t_542_, 1);
lean_inc(v_declName_554_);
v_leading_555_ = lean_ctor_get_uint8(v_t_542_, sizeof(void*)*4);
v_firstTokens_556_ = lean_ctor_get(v_t_542_, 2);
lean_inc(v_firstTokens_556_);
v_prio_557_ = lean_ctor_get(v_t_542_, 3);
lean_inc(v_prio_557_);
lean_dec_ref_known(v_t_542_, 4);
v___x_558_ = lean_box(v_leading_555_);
v___x_559_ = lean_apply_5(v_k_543_, v_catName_553_, v_declName_554_, v___x_558_, v_firstTokens_556_, v_prio_557_);
return v___x_559_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim(lean_object* v_motive_560_, lean_object* v_ctorIdx_561_, lean_object* v_t_562_, lean_object* v_h_563_, lean_object* v_k_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_562_, v_k_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___boxed(lean_object* v_motive_566_, lean_object* v_ctorIdx_567_, lean_object* v_t_568_, lean_object* v_h_569_, lean_object* v_k_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim(v_motive_566_, v_ctorIdx_567_, v_t_568_, v_h_569_, v_k_570_);
lean_dec(v_ctorIdx_567_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_token_elim___redArg(lean_object* v_t_572_, lean_object* v_token_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_572_, v_token_573_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_token_elim(lean_object* v_motive_575_, lean_object* v_t_576_, lean_object* v_h_577_, lean_object* v_token_578_){
_start:
{
lean_object* v___x_579_; 
v___x_579_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_576_, v_token_578_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_kind_elim___redArg(lean_object* v_t_580_, lean_object* v_kind_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_580_, v_kind_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_kind_elim(lean_object* v_motive_583_, lean_object* v_t_584_, lean_object* v_h_585_, lean_object* v_kind_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_584_, v_kind_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_category_elim___redArg(lean_object* v_t_588_, lean_object* v_category_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_588_, v_category_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_category_elim(lean_object* v_motive_591_, lean_object* v_t_592_, lean_object* v_h_593_, lean_object* v_category_594_){
_start:
{
lean_object* v___x_595_; 
v___x_595_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_592_, v_category_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_parser_elim___redArg(lean_object* v_t_596_, lean_object* v_parser_597_){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_596_, v_parser_597_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_OLeanEntry_parser_elim(lean_object* v_motive_599_, lean_object* v_t_600_, lean_object* v_h_601_, lean_object* v_parser_602_){
_start:
{
lean_object* v___x_603_; 
v___x_603_ = l_Lean_Parser_ParserExtension_OLeanEntry_ctorElim___redArg(v_t_600_, v_parser_602_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorIdx___impl(lean_object* v_x_609_){
_start:
{
lean_object* v___x_610_; 
v___x_610_ = lean_obj_tag_nat(v_x_609_);
return v___x_610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorIdx___impl___boxed(lean_object* v_x_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_Lean_Parser_ParserExtension_Entry_ctorIdx___impl(v_x_611_);
lean_dec_ref(v_x_611_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(lean_object* v_t_613_, lean_object* v_k_614_){
_start:
{
switch(lean_ptr_tag(v_t_613_))
{
case 0:
{
lean_object* v_val_615_; lean_object* v___x_616_; 
v_val_615_ = lean_ctor_get(v_t_613_, 0);
lean_inc_ref(v_val_615_);
lean_dec_ref_known(v_t_613_, 1);
v___x_616_ = lean_apply_1(v_k_614_, v_val_615_);
return v___x_616_;
}
case 1:
{
lean_object* v_val_617_; lean_object* v___x_618_; 
v_val_617_ = lean_ctor_get(v_t_613_, 0);
lean_inc(v_val_617_);
lean_dec_ref_known(v_t_613_, 1);
v___x_618_ = lean_apply_1(v_k_614_, v_val_617_);
return v___x_618_;
}
case 2:
{
lean_object* v_catName_619_; lean_object* v_declName_620_; uint8_t v_behavior_621_; lean_object* v___x_622_; lean_object* v___x_623_; 
v_catName_619_ = lean_ctor_get(v_t_613_, 0);
lean_inc(v_catName_619_);
v_declName_620_ = lean_ctor_get(v_t_613_, 1);
lean_inc(v_declName_620_);
v_behavior_621_ = lean_ctor_get_uint8(v_t_613_, sizeof(void*)*2);
lean_dec_ref_known(v_t_613_, 2);
v___x_622_ = lean_box(v_behavior_621_);
v___x_623_ = lean_apply_3(v_k_614_, v_catName_619_, v_declName_620_, v___x_622_);
return v___x_623_;
}
case 3:
{
lean_object* v_catName_624_; lean_object* v_declName_625_; uint8_t v_leading_626_; lean_object* v_p_627_; lean_object* v_prio_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v_catName_624_ = lean_ctor_get(v_t_613_, 0);
lean_inc(v_catName_624_);
v_declName_625_ = lean_ctor_get(v_t_613_, 1);
lean_inc(v_declName_625_);
v_leading_626_ = lean_ctor_get_uint8(v_t_613_, sizeof(void*)*4);
v_p_627_ = lean_ctor_get(v_t_613_, 2);
lean_inc_ref(v_p_627_);
v_prio_628_ = lean_ctor_get(v_t_613_, 3);
lean_inc(v_prio_628_);
lean_dec_ref_known(v_t_613_, 4);
v___x_629_ = lean_box(v_leading_626_);
v___x_630_ = lean_apply_5(v_k_614_, v_catName_624_, v_declName_625_, v___x_629_, v_p_627_, v_prio_628_);
return v___x_630_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim(lean_object* v_motive_631_, lean_object* v_ctorIdx_632_, lean_object* v_t_633_, lean_object* v_h_634_, lean_object* v_k_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_633_, v_k_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_ctorElim___boxed(lean_object* v_motive_637_, lean_object* v_ctorIdx_638_, lean_object* v_t_639_, lean_object* v_h_640_, lean_object* v_k_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Lean_Parser_ParserExtension_Entry_ctorElim(v_motive_637_, v_ctorIdx_638_, v_t_639_, v_h_640_, v_k_641_);
lean_dec(v_ctorIdx_638_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_token_elim___redArg(lean_object* v_t_643_, lean_object* v_token_644_){
_start:
{
lean_object* v___x_645_; 
v___x_645_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_643_, v_token_644_);
return v___x_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_token_elim(lean_object* v_motive_646_, lean_object* v_t_647_, lean_object* v_h_648_, lean_object* v_token_649_){
_start:
{
lean_object* v___x_650_; 
v___x_650_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_647_, v_token_649_);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_kind_elim___redArg(lean_object* v_t_651_, lean_object* v_kind_652_){
_start:
{
lean_object* v___x_653_; 
v___x_653_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_651_, v_kind_652_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_kind_elim(lean_object* v_motive_654_, lean_object* v_t_655_, lean_object* v_h_656_, lean_object* v_kind_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_655_, v_kind_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_category_elim___redArg(lean_object* v_t_659_, lean_object* v_category_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_659_, v_category_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_category_elim(lean_object* v_motive_662_, lean_object* v_t_663_, lean_object* v_h_664_, lean_object* v_category_665_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_663_, v_category_665_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_parser_elim___redArg(lean_object* v_t_667_, lean_object* v_parser_668_){
_start:
{
lean_object* v___x_669_; 
v___x_669_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_667_, v_parser_668_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_parser_elim(lean_object* v_motive_670_, lean_object* v_t_671_, lean_object* v_h_672_, lean_object* v_parser_673_){
_start:
{
lean_object* v___x_674_; 
v___x_674_ = l_Lean_Parser_ParserExtension_Entry_ctorElim___redArg(v_t_671_, v_parser_673_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_Entry_toOLeanEntry(lean_object* v_x_679_){
_start:
{
switch(lean_ptr_tag(v_x_679_))
{
case 0:
{
lean_object* v_val_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_687_; 
v_val_680_ = lean_ctor_get(v_x_679_, 0);
v_isSharedCheck_687_ = !lean_is_exclusive(v_x_679_);
if (v_isSharedCheck_687_ == 0)
{
v___x_682_ = v_x_679_;
v_isShared_683_ = v_isSharedCheck_687_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_val_680_);
lean_dec(v_x_679_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_687_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_685_; 
if (v_isShared_683_ == 0)
{
v___x_685_ = v___x_682_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v_val_680_);
v___x_685_ = v_reuseFailAlloc_686_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
return v___x_685_;
}
}
}
case 1:
{
lean_object* v_val_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_695_; 
v_val_688_ = lean_ctor_get(v_x_679_, 0);
v_isSharedCheck_695_ = !lean_is_exclusive(v_x_679_);
if (v_isSharedCheck_695_ == 0)
{
v___x_690_ = v_x_679_;
v_isShared_691_ = v_isSharedCheck_695_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_val_688_);
lean_dec(v_x_679_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_695_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_693_; 
if (v_isShared_691_ == 0)
{
v___x_693_ = v___x_690_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_val_688_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
}
case 2:
{
lean_object* v_catName_696_; lean_object* v_declName_697_; uint8_t v_behavior_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_705_; 
v_catName_696_ = lean_ctor_get(v_x_679_, 0);
v_declName_697_ = lean_ctor_get(v_x_679_, 1);
v_behavior_698_ = lean_ctor_get_uint8(v_x_679_, sizeof(void*)*2);
v_isSharedCheck_705_ = !lean_is_exclusive(v_x_679_);
if (v_isSharedCheck_705_ == 0)
{
v___x_700_ = v_x_679_;
v_isShared_701_ = v_isSharedCheck_705_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_declName_697_);
lean_inc(v_catName_696_);
lean_dec(v_x_679_);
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
v_reuseFailAlloc_704_ = lean_alloc_ctor(2, 2, 1);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_catName_696_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_declName_697_);
lean_ctor_set_uint8(v_reuseFailAlloc_704_, sizeof(void*)*2, v_behavior_698_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
case 3:
{
lean_object* v_p_706_; lean_object* v_info_707_; lean_object* v_catName_708_; lean_object* v_declName_709_; uint8_t v_leading_710_; lean_object* v_prio_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_719_; 
v_p_706_ = lean_ctor_get(v_x_679_, 2);
v_info_707_ = lean_ctor_get(v_p_706_, 0);
lean_inc_ref(v_info_707_);
v_catName_708_ = lean_ctor_get(v_x_679_, 0);
v_declName_709_ = lean_ctor_get(v_x_679_, 1);
v_leading_710_ = lean_ctor_get_uint8(v_x_679_, sizeof(void*)*4);
v_prio_711_ = lean_ctor_get(v_x_679_, 3);
v_isSharedCheck_719_ = !lean_is_exclusive(v_x_679_);
if (v_isSharedCheck_719_ == 0)
{
lean_object* v_unused_720_; 
v_unused_720_ = lean_ctor_get(v_x_679_, 2);
lean_dec(v_unused_720_);
v___x_713_ = v_x_679_;
v_isShared_714_ = v_isSharedCheck_719_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_prio_711_);
lean_inc(v_declName_709_);
lean_inc(v_catName_708_);
lean_dec(v_x_679_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_719_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v_firstTokens_715_; lean_object* v___x_717_; 
v_firstTokens_715_ = lean_ctor_get(v_info_707_, 2);
lean_inc(v_firstTokens_715_);
lean_dec_ref(v_info_707_);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 2, v_firstTokens_715_);
v___x_717_ = v___x_713_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(3, 4, 1);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v_catName_708_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v_declName_709_);
lean_ctor_set(v_reuseFailAlloc_718_, 2, v_firstTokens_715_);
lean_ctor_set(v_reuseFailAlloc_718_, 3, v_prio_711_);
lean_ctor_set_uint8(v_reuseFailAlloc_718_, sizeof(void*)*4, v_leading_710_);
v___x_717_ = v_reuseFailAlloc_718_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
return v___x_717_;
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
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_721_ = lean_box(1);
v___x_722_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_723_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_);
v___x_724_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
lean_ctor_set(v___x_724_, 1, v___x_722_);
lean_ctor_set(v___x_724_, 2, v___x_722_);
lean_ctor_set(v___x_724_, 3, v___x_721_);
return v___x_724_;
}
}
static lean_object* _init_l_Lean_Parser_ParserExtension_instInhabitedState_default(void){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = lean_obj_once(&l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0, &l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0_once, _init_l_Lean_Parser_ParserExtension_instInhabitedState_default___closed__0);
return v___x_725_;
}
}
static lean_object* _init_l_Lean_Parser_ParserExtension_instInhabitedState(void){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(lean_object* v_tokens_730_, lean_object* v_tk_731_){
_start:
{
lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_732_ = ((lean_object*)(l_Lean_Parser_ParserExtension_instInhabitedOLeanEntry_default___closed__0));
v___x_733_ = lean_string_dec_eq(v_tk_731_, v___x_732_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; 
v___x_734_ = l_Lean_Data_Trie_find_x3f___redArg(v_tokens_730_, v_tk_731_);
if (!lean_is_scalar(v___x_734_))
{
lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_743_; 
lean_dec_ref(v_tk_731_);
v_isSharedCheck_743_ = !lean_is_exclusive(v___x_734_);
if (v_isSharedCheck_743_ == 0)
{
lean_object* v_unused_744_; 
v_unused_744_ = lean_ctor_get(v___x_734_, 0);
lean_dec(v_unused_744_);
v___x_738_ = v___x_734_;
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
else
{
lean_dec(v___x_734_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_741_; 
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 0, v_tokens_730_);
v___x_741_ = v___x_738_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_tokens_730_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
else
{
lean_object* v___x_735_; lean_object* v___x_736_; 
lean_inc_ref(v_tk_731_);
v___x_735_ = l_Lean_Data_Trie_insert___redArg(v_tokens_730_, v_tk_731_, v_tk_731_);
lean_dec_ref(v_tk_731_);
v___x_736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_736_, 0, v___x_735_);
return v___x_736_;
}
}
else
{
lean_object* v___x_745_; 
lean_dec_ref(v_tk_731_);
lean_dec_ref(v_tokens_730_);
v___x_745_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig___closed__1));
return v___x_745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_throwUnknownParserCategory___redArg(lean_object* v_catName_748_){
_start:
{
lean_object* v___x_749_; uint8_t v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_749_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__0));
v___x_750_ = 1;
v___x_751_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_catName_748_, v___x_750_);
v___x_752_ = lean_string_append(v___x_749_, v___x_751_);
lean_dec_ref(v___x_751_);
v___x_753_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1));
v___x_754_ = lean_string_append(v___x_752_, v___x_753_);
v___x_755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_755_, 0, v___x_754_);
return v___x_755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_throwUnknownParserCategory(lean_object* v_00_u03b1_756_, lean_object* v_catName_757_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_757_);
return v___x_758_;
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
LEAN_EXPORT lean_object* l_Lean_Parser_addLeadingParser(lean_object* v_categories_875_, lean_object* v_catName_876_, lean_object* v_declName_877_, lean_object* v_p_878_, lean_object* v_prio_879_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_875_, v_catName_876_);
if (!lean_is_scalar(v___x_880_))
{
lean_object* v_val_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_928_; 
v_val_882_ = lean_ctor_get(v___x_880_, 0);
v_isSharedCheck_928_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_928_ == 0)
{
v___x_884_ = v___x_880_;
v_isShared_885_ = v_isSharedCheck_928_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_val_882_);
lean_dec(v___x_880_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_928_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v_info_886_; lean_object* v_declName_887_; lean_object* v_kinds_888_; lean_object* v_tables_889_; uint8_t v_behavior_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_927_; 
v_info_886_ = lean_ctor_get(v_p_878_, 0);
v_declName_887_ = lean_ctor_get(v_val_882_, 0);
v_kinds_888_ = lean_ctor_get(v_val_882_, 1);
v_tables_889_ = lean_ctor_get(v_val_882_, 2);
v_behavior_890_ = lean_ctor_get_uint8(v_val_882_, sizeof(void*)*3);
v_isSharedCheck_927_ = !lean_is_exclusive(v_val_882_);
if (v_isSharedCheck_927_ == 0)
{
v___x_892_ = v_val_882_;
v_isShared_893_ = v_isSharedCheck_927_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_tables_889_);
lean_inc(v_kinds_888_);
lean_inc(v_declName_887_);
lean_dec(v_val_882_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_927_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v_firstTokens_894_; lean_object* v_kinds_895_; lean_object* v_tks_897_; 
v_firstTokens_894_ = lean_ctor_get(v_info_886_, 2);
v_kinds_895_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v_kinds_888_, v_declName_877_);
switch(lean_obj_tag(v_firstTokens_894_))
{
case 2:
{
lean_object* v_a_909_; 
v_a_909_ = lean_ctor_get(v_firstTokens_894_, 0);
lean_inc(v_a_909_);
v_tks_897_ = v_a_909_;
goto v___jp_896_;
}
case 3:
{
lean_object* v_a_910_; 
v_a_910_ = lean_ctor_get(v_firstTokens_894_, 0);
lean_inc(v_a_910_);
v_tks_897_ = v_a_910_;
goto v___jp_896_;
}
default: 
{
lean_object* v_leadingTable_911_; lean_object* v_leadingParsers_912_; lean_object* v_trailingTable_913_; lean_object* v_trailingParsers_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_926_; 
lean_del_object(v___x_892_);
lean_del_object(v___x_884_);
v_leadingTable_911_ = lean_ctor_get(v_tables_889_, 0);
v_leadingParsers_912_ = lean_ctor_get(v_tables_889_, 1);
v_trailingTable_913_ = lean_ctor_get(v_tables_889_, 2);
v_trailingParsers_914_ = lean_ctor_get(v_tables_889_, 3);
v_isSharedCheck_926_ = !lean_is_exclusive(v_tables_889_);
if (v_isSharedCheck_926_ == 0)
{
v___x_916_ = v_tables_889_;
v_isShared_917_ = v_isSharedCheck_926_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_trailingParsers_914_);
lean_inc(v_trailingTable_913_);
lean_inc(v_leadingParsers_912_);
lean_inc(v_leadingTable_911_);
lean_dec(v_tables_889_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_926_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v_tables_921_; 
v___x_918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_918_, 0, v_p_878_);
lean_ctor_set(v___x_918_, 1, v_prio_879_);
v___x_919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
lean_ctor_set(v___x_919_, 1, v_leadingParsers_912_);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 1, v___x_919_);
v_tables_921_ = v___x_916_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_leadingTable_911_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v___x_919_);
lean_ctor_set(v_reuseFailAlloc_925_, 2, v_trailingTable_913_);
lean_ctor_set(v_reuseFailAlloc_925_, 3, v_trailingParsers_914_);
v_tables_921_ = v_reuseFailAlloc_925_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_922_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_922_, 0, v_declName_887_);
lean_ctor_set(v___x_922_, 1, v_kinds_895_);
lean_ctor_set(v___x_922_, 2, v_tables_921_);
lean_ctor_set_uint8(v___x_922_, sizeof(void*)*3, v_behavior_890_);
v___x_923_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_875_, v_catName_876_, v___x_922_);
v___x_924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_924_, 0, v___x_923_);
return v___x_924_;
}
}
}
}
v___jp_896_:
{
lean_object* v___x_898_; lean_object* v_tks_899_; lean_object* v___x_900_; lean_object* v_tables_901_; lean_object* v___x_903_; 
v___x_898_ = lean_box(0);
v_tks_899_ = l_List_mapTR_loop___at___00Lean_Parser_addLeadingParser_spec__1(v_tks_897_, v___x_898_);
v___x_900_ = l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2(v_tks_899_);
v_tables_901_ = l_List_foldl___at___00Lean_Parser_addLeadingParser_spec__3(v_p_878_, v_prio_879_, v_tables_889_, v___x_900_);
if (v_isShared_893_ == 0)
{
lean_ctor_set(v___x_892_, 2, v_tables_901_);
lean_ctor_set(v___x_892_, 1, v_kinds_895_);
v___x_903_ = v___x_892_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_declName_887_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_kinds_895_);
lean_ctor_set(v_reuseFailAlloc_908_, 2, v_tables_901_);
lean_ctor_set_uint8(v_reuseFailAlloc_908_, sizeof(void*)*3, v_behavior_890_);
v___x_903_ = v_reuseFailAlloc_908_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
lean_object* v___x_904_; lean_object* v___x_906_; 
v___x_904_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_875_, v_catName_876_, v___x_903_);
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 0, v___x_904_);
v___x_906_ = v___x_884_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v___x_904_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
}
}
}
else
{
lean_object* v___x_881_; 
lean_dec(v_prio_879_);
lean_dec_ref(v_p_878_);
lean_dec(v_declName_877_);
lean_dec_ref(v_categories_875_);
v___x_881_ = l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_876_);
return v___x_881_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0(lean_object* v_00_u03b2_929_, lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
lean_object* v___x_932_; 
v___x_932_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_x_930_, v_x_931_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___boxed(lean_object* v_00_u03b2_933_, lean_object* v_x_934_, lean_object* v_x_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0(v_00_u03b2_933_, v_x_934_, v_x_935_);
lean_dec(v_x_935_);
lean_dec_ref(v_x_934_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0(lean_object* v_00_u03b2_937_, lean_object* v_x_938_, size_t v_x_939_, lean_object* v_x_940_){
_start:
{
lean_object* v___x_941_; 
v___x_941_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___redArg(v_x_938_, v_x_939_, v_x_940_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0___boxed(lean_object* v_00_u03b2_942_, lean_object* v_x_943_, lean_object* v_x_944_, lean_object* v_x_945_){
_start:
{
size_t v_x_590__boxed_946_; lean_object* v_res_947_; 
v_x_590__boxed_946_ = lean_unbox_usize(v_x_944_);
lean_dec(v_x_944_);
v_res_947_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0(v_00_u03b2_942_, v_x_943_, v_x_590__boxed_946_, v_x_945_);
lean_dec(v_x_945_);
lean_dec_ref(v_x_943_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_948_, lean_object* v_keys_949_, lean_object* v_vals_950_, lean_object* v_heq_951_, lean_object* v_k_952_, lean_object* v_miss_953_, size_t v_i_954_){
_start:
{
lean_object* v___x_955_; 
v___x_955_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___redArg(v_keys_949_, v_vals_950_, v_k_952_, v_miss_953_, v_i_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_956_, lean_object* v_keys_957_, lean_object* v_vals_958_, lean_object* v_heq_959_, lean_object* v_k_960_, lean_object* v_miss_961_, lean_object* v_i_962_){
_start:
{
size_t v_i_boxed_963_; lean_object* v_res_964_; 
v_i_boxed_963_ = lean_unbox_usize(v_i_962_);
lean_dec(v_i_962_);
v_res_964_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0_spec__0_spec__2(v_00_u03b2_956_, v_keys_957_, v_vals_958_, v_heq_959_, v_k_960_, v_miss_961_, v_i_boxed_963_);
lean_dec(v_miss_961_);
lean_dec(v_k_960_);
lean_dec_ref(v_vals_958_);
lean_dec_ref(v_keys_957_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux_spec__0(lean_object* v_p_965_, lean_object* v_prio_966_, lean_object* v_x_967_, lean_object* v_x_968_){
_start:
{
if (!lean_is_scalar(v_x_968_))
{
lean_object* v_head_969_; lean_object* v_tail_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_990_; 
v_head_969_ = lean_ctor_get(v_x_968_, 0);
v_tail_970_ = lean_ctor_get(v_x_968_, 1);
v_isSharedCheck_990_ = !lean_is_exclusive(v_x_968_);
if (v_isSharedCheck_990_ == 0)
{
v___x_972_ = v_x_968_;
v_isShared_973_ = v_isSharedCheck_990_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_tail_970_);
lean_inc(v_head_969_);
lean_dec(v_x_968_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_990_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v_leadingTable_974_; lean_object* v_leadingParsers_975_; lean_object* v_trailingTable_976_; lean_object* v_trailingParsers_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_989_; 
v_leadingTable_974_ = lean_ctor_get(v_x_967_, 0);
v_leadingParsers_975_ = lean_ctor_get(v_x_967_, 1);
v_trailingTable_976_ = lean_ctor_get(v_x_967_, 2);
v_trailingParsers_977_ = lean_ctor_get(v_x_967_, 3);
v_isSharedCheck_989_ = !lean_is_exclusive(v_x_967_);
if (v_isSharedCheck_989_ == 0)
{
v___x_979_ = v_x_967_;
v_isShared_980_ = v_isSharedCheck_989_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_trailingParsers_977_);
lean_inc(v_trailingTable_976_);
lean_inc(v_leadingParsers_975_);
lean_inc(v_leadingTable_974_);
lean_dec(v_x_967_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_989_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_982_; 
lean_inc(v_prio_966_);
lean_inc_ref(v_p_965_);
if (v_isShared_973_ == 0)
{
lean_ctor_set_tag(v___x_972_, 0);
lean_ctor_set(v___x_972_, 1, v_prio_966_);
lean_ctor_set(v___x_972_, 0, v_p_965_);
v___x_982_ = v___x_972_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_p_965_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v_prio_966_);
v___x_982_ = v_reuseFailAlloc_988_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_983_ = l_Lean_Parser_TokenMap_insert___redArg(v_trailingTable_976_, v_head_969_, v___x_982_);
if (v_isShared_980_ == 0)
{
lean_ctor_set(v___x_979_, 2, v___x_983_);
v___x_985_ = v___x_979_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_leadingTable_974_);
lean_ctor_set(v_reuseFailAlloc_987_, 1, v_leadingParsers_975_);
lean_ctor_set(v_reuseFailAlloc_987_, 2, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_987_, 3, v_trailingParsers_977_);
v___x_985_ = v_reuseFailAlloc_987_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
v_x_967_ = v___x_985_;
v_x_968_ = v_tail_970_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_prio_966_);
lean_dec_ref(v_p_965_);
return v_x_967_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux(lean_object* v_tables_991_, lean_object* v_p_992_, lean_object* v_prio_993_){
_start:
{
lean_object* v_tks_995_; lean_object* v_info_1000_; lean_object* v_firstTokens_1001_; 
v_info_1000_ = lean_ctor_get(v_p_992_, 0);
v_firstTokens_1001_ = lean_ctor_get(v_info_1000_, 2);
switch(lean_obj_tag(v_firstTokens_1001_))
{
case 2:
{
lean_object* v_a_1002_; 
v_a_1002_ = lean_ctor_get(v_firstTokens_1001_, 0);
lean_inc(v_a_1002_);
v_tks_995_ = v_a_1002_;
goto v___jp_994_;
}
case 3:
{
lean_object* v_a_1003_; 
v_a_1003_ = lean_ctor_get(v_firstTokens_1001_, 0);
lean_inc(v_a_1003_);
v_tks_995_ = v_a_1003_;
goto v___jp_994_;
}
default: 
{
lean_object* v_leadingTable_1004_; lean_object* v_leadingParsers_1005_; lean_object* v_trailingTable_1006_; lean_object* v_trailingParsers_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1016_; 
v_leadingTable_1004_ = lean_ctor_get(v_tables_991_, 0);
v_leadingParsers_1005_ = lean_ctor_get(v_tables_991_, 1);
v_trailingTable_1006_ = lean_ctor_get(v_tables_991_, 2);
v_trailingParsers_1007_ = lean_ctor_get(v_tables_991_, 3);
v_isSharedCheck_1016_ = !lean_is_exclusive(v_tables_991_);
if (v_isSharedCheck_1016_ == 0)
{
v___x_1009_ = v_tables_991_;
v_isShared_1010_ = v_isSharedCheck_1016_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_trailingParsers_1007_);
lean_inc(v_trailingTable_1006_);
lean_inc(v_leadingParsers_1005_);
lean_inc(v_leadingTable_1004_);
lean_dec(v_tables_991_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1016_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1014_; 
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v_p_992_);
lean_ctor_set(v___x_1011_, 1, v_prio_993_);
v___x_1012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1011_);
lean_ctor_set(v___x_1012_, 1, v_trailingParsers_1007_);
if (v_isShared_1010_ == 0)
{
lean_ctor_set(v___x_1009_, 3, v___x_1012_);
v___x_1014_ = v___x_1009_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_leadingTable_1004_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v_leadingParsers_1005_);
lean_ctor_set(v_reuseFailAlloc_1015_, 2, v_trailingTable_1006_);
lean_ctor_set(v_reuseFailAlloc_1015_, 3, v___x_1012_);
v___x_1014_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
return v___x_1014_;
}
}
}
}
v___jp_994_:
{
lean_object* v___x_996_; lean_object* v_tks_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_996_ = lean_box(0);
v_tks_997_ = l_List_mapTR_loop___at___00Lean_Parser_addLeadingParser_spec__1(v_tks_995_, v___x_996_);
v___x_998_ = l_List_eraseDups___at___00Lean_Parser_addLeadingParser_spec__2(v_tks_997_);
v___x_999_ = l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux_spec__0(v_p_992_, v_prio_993_, v_tables_991_, v___x_998_);
return v___x_999_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addTrailingParser(lean_object* v_categories_1017_, lean_object* v_catName_1018_, lean_object* v_declName_1019_, lean_object* v_p_1020_, lean_object* v_prio_1021_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_1017_, v_catName_1018_);
if (!lean_is_scalar(v___x_1022_))
{
lean_object* v_val_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1045_; 
v_val_1024_ = lean_ctor_get(v___x_1022_, 0);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1026_ = v___x_1022_;
v_isShared_1027_ = v_isSharedCheck_1045_;
goto v_resetjp_1025_;
}
else
{
lean_inc(v_val_1024_);
lean_dec(v___x_1022_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1045_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v_declName_1028_; lean_object* v_kinds_1029_; lean_object* v_tables_1030_; uint8_t v_behavior_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1044_; 
v_declName_1028_ = lean_ctor_get(v_val_1024_, 0);
v_kinds_1029_ = lean_ctor_get(v_val_1024_, 1);
v_tables_1030_ = lean_ctor_get(v_val_1024_, 2);
v_behavior_1031_ = lean_ctor_get_uint8(v_val_1024_, sizeof(void*)*3);
v_isSharedCheck_1044_ = !lean_is_exclusive(v_val_1024_);
if (v_isSharedCheck_1044_ == 0)
{
v___x_1033_ = v_val_1024_;
v_isShared_1034_ = v_isSharedCheck_1044_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_tables_1030_);
lean_inc(v_kinds_1029_);
lean_inc(v_declName_1028_);
lean_dec(v_val_1024_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1044_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v_kinds_1035_; lean_object* v_tables_1036_; lean_object* v___x_1038_; 
v_kinds_1035_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v_kinds_1029_, v_declName_1019_);
v_tables_1036_ = l___private_Lean_Parser_Extension_0__Lean_Parser_addTrailingParserAux(v_tables_1030_, v_p_1020_, v_prio_1021_);
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 2, v_tables_1036_);
lean_ctor_set(v___x_1033_, 1, v_kinds_1035_);
v___x_1038_ = v___x_1033_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v_declName_1028_);
lean_ctor_set(v_reuseFailAlloc_1043_, 1, v_kinds_1035_);
lean_ctor_set(v_reuseFailAlloc_1043_, 2, v_tables_1036_);
lean_ctor_set_uint8(v_reuseFailAlloc_1043_, sizeof(void*)*3, v_behavior_1031_);
v___x_1038_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
lean_object* v___x_1039_; lean_object* v___x_1041_; 
v___x_1039_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_1017_, v_catName_1018_, v___x_1038_);
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 0, v___x_1039_);
v___x_1041_ = v___x_1026_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v___x_1039_);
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
}
else
{
lean_object* v___x_1023_; 
lean_dec(v_prio_1021_);
lean_dec_ref(v_p_1020_);
lean_dec(v_declName_1019_);
lean_dec_ref(v_categories_1017_);
v___x_1023_ = l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_1018_);
return v___x_1023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addParser(lean_object* v_categories_1046_, lean_object* v_catName_1047_, lean_object* v_declName_1048_, uint8_t v_leading_1049_, lean_object* v_p_1050_, lean_object* v_prio_1051_){
_start:
{
if (v_leading_1049_ == 0)
{
lean_object* v___x_1052_; 
v___x_1052_ = l_Lean_Parser_addTrailingParser(v_categories_1046_, v_catName_1047_, v_declName_1048_, v_p_1050_, v_prio_1051_);
return v___x_1052_;
}
else
{
lean_object* v___x_1053_; 
v___x_1053_ = l_Lean_Parser_addLeadingParser(v_categories_1046_, v_catName_1047_, v_declName_1048_, v_p_1050_, v_prio_1051_);
return v___x_1053_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addParser___boxed(lean_object* v_categories_1054_, lean_object* v_catName_1055_, lean_object* v_declName_1056_, lean_object* v_leading_1057_, lean_object* v_p_1058_, lean_object* v_prio_1059_){
_start:
{
uint8_t v_leading_boxed_1060_; lean_object* v_res_1061_; 
v_leading_boxed_1060_ = lean_unbox(v_leading_1057_);
v_res_1061_ = l_Lean_Parser_addParser(v_categories_1054_, v_catName_1055_, v_declName_1056_, v_leading_boxed_1060_, v_p_1058_, v_prio_1059_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0(lean_object* v_x_1062_, lean_object* v_x_1063_){
_start:
{
if (!lean_is_scalar(v_x_1063_))
{
lean_object* v_head_1065_; lean_object* v_tail_1066_; lean_object* v___x_1067_; 
v_head_1065_ = lean_ctor_get(v_x_1063_, 0);
lean_inc(v_head_1065_);
v_tail_1066_ = lean_ctor_get(v_x_1063_, 1);
lean_inc(v_tail_1066_);
lean_dec_ref_known(v_x_1063_, 2);
v___x_1067_ = l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(v_x_1062_, v_head_1065_);
if (lean_ptr_tag(v___x_1067_) == 0)
{
lean_dec(v_tail_1066_);
return v___x_1067_;
}
else
{
lean_object* v_a_1068_; 
v_a_1068_ = lean_ctor_get(v___x_1067_, 0);
lean_inc(v_a_1068_);
lean_dec_ref_known(v___x_1067_, 1);
v_x_1062_ = v_a_1068_;
v_x_1063_ = v_tail_1066_;
goto _start;
}
}
else
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1064_, 0, v_x_1062_);
return v___x_1064_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addParserTokens(lean_object* v_tokenTable_1070_, lean_object* v_info_1071_){
_start:
{
lean_object* v_collectTokens_1072_; lean_object* v___x_1073_; lean_object* v_newTokens_1074_; lean_object* v___x_1075_; 
v_collectTokens_1072_ = lean_ctor_get(v_info_1071_, 0);
lean_inc_ref(v_collectTokens_1072_);
lean_dec_ref(v_info_1071_);
v___x_1073_ = lean_box(0);
v_newTokens_1074_ = lean_apply_1(v_collectTokens_1072_, v___x_1073_);
v___x_1075_ = l_List_foldlM___at___00Lean_Parser_addParserTokens_spec__0(v_tokenTable_1070_, v_newTokens_1074_);
return v___x_1075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens(lean_object* v_info_1078_, lean_object* v_declName_1079_){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1081_ = l_Lean_Parser_builtinTokenTable;
v___x_1082_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_);
v___x_1083_ = lean_st_ref_swap(v___x_1081_, v___x_1082_);
v___x_1084_ = l_Lean_Parser_addParserTokens(v___x_1083_, v_info_1078_);
if (lean_ptr_tag(v___x_1084_) == 0)
{
lean_object* v_a_1085_; lean_object* v___x_1087_; uint8_t v_isShared_1088_; uint8_t v_isSharedCheck_1101_; 
v_a_1085_ = lean_ctor_get(v___x_1084_, 0);
v_isSharedCheck_1101_ = !lean_is_exclusive(v___x_1084_);
if (v_isSharedCheck_1101_ == 0)
{
v___x_1087_ = v___x_1084_;
v_isShared_1088_ = v_isSharedCheck_1101_;
goto v_resetjp_1086_;
}
else
{
lean_inc(v_a_1085_);
lean_dec(v___x_1084_);
v___x_1087_ = lean_box(0);
v_isShared_1088_ = v_isSharedCheck_1101_;
goto v_resetjp_1086_;
}
v_resetjp_1086_:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; uint8_t v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1099_; 
v___x_1089_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__0));
v___x_1090_ = l_Lean_privateToUserName(v_declName_1079_);
v___x_1091_ = 1;
v___x_1092_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1090_, v___x_1091_);
v___x_1093_ = lean_string_append(v___x_1089_, v___x_1092_);
lean_dec_ref(v___x_1092_);
v___x_1094_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1));
v___x_1095_ = lean_string_append(v___x_1093_, v___x_1094_);
v___x_1096_ = lean_string_append(v___x_1095_, v_a_1085_);
lean_dec(v_a_1085_);
v___x_1097_ = lean_mk_io_user_error(v___x_1096_);
if (v_isShared_1088_ == 0)
{
lean_ctor_set_tag(v___x_1087_, 1);
lean_ctor_set(v___x_1087_, 0, v___x_1097_);
v___x_1099_ = v___x_1087_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v___x_1097_);
v___x_1099_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
return v___x_1099_;
}
}
}
else
{
lean_object* v_a_1102_; lean_object* v___x_1104_; uint8_t v_isShared_1105_; uint8_t v_isSharedCheck_1111_; 
lean_dec(v_declName_1079_);
v_a_1102_ = lean_ctor_get(v___x_1084_, 0);
v_isSharedCheck_1111_ = !lean_is_exclusive(v___x_1084_);
if (v_isSharedCheck_1111_ == 0)
{
v___x_1104_ = v___x_1084_;
v_isShared_1105_ = v_isSharedCheck_1111_;
goto v_resetjp_1103_;
}
else
{
lean_inc(v_a_1102_);
lean_dec(v___x_1084_);
v___x_1104_ = lean_box(0);
v_isShared_1105_ = v_isSharedCheck_1111_;
goto v_resetjp_1103_;
}
v_resetjp_1103_:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1109_; 
v___x_1106_ = lean_box(0);
v___x_1107_ = lean_st_ref_swap(v___x_1081_, v_a_1102_);
lean_dec(v___x_1107_);
if (v_isShared_1105_ == 0)
{
lean_ctor_set_tag(v___x_1104_, 0);
lean_ctor_set(v___x_1104_, 0, v___x_1106_);
v___x_1109_ = v___x_1104_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v___x_1106_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___boxed(lean_object* v_info_1112_, lean_object* v_declName_1113_, lean_object* v_a_1114_){
_start:
{
lean_object* v_res_1115_; 
v_res_1115_ = l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens(v_info_1112_, v_declName_1113_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_ParserExtension_addEntryImpl_spec__0(lean_object* v_msg_1116_){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_1118_ = lean_panic_fn_borrowed(v___x_1117_, v_msg_1116_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserExtension_addEntryImpl(lean_object* v_s_1122_, lean_object* v_e_1123_){
_start:
{
switch(lean_ptr_tag(v_e_1123_))
{
case 0:
{
lean_object* v_val_1124_; lean_object* v_tokens_1125_; lean_object* v_kinds_1126_; lean_object* v_categories_1127_; lean_object* v_aliases_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1146_; 
v_val_1124_ = lean_ctor_get(v_e_1123_, 0);
lean_inc_ref(v_val_1124_);
lean_dec_ref_known(v_e_1123_, 1);
v_tokens_1125_ = lean_ctor_get(v_s_1122_, 0);
v_kinds_1126_ = lean_ctor_get(v_s_1122_, 1);
v_categories_1127_ = lean_ctor_get(v_s_1122_, 2);
v_aliases_1128_ = lean_ctor_get(v_s_1122_, 3);
v_isSharedCheck_1146_ = !lean_is_exclusive(v_s_1122_);
if (v_isSharedCheck_1146_ == 0)
{
v___x_1130_ = v_s_1122_;
v_isShared_1131_ = v_isSharedCheck_1146_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_aliases_1128_);
lean_inc(v_categories_1127_);
lean_inc(v_kinds_1126_);
lean_inc(v_tokens_1125_);
lean_dec(v_s_1122_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1146_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v___x_1132_; 
v___x_1132_ = l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(v_tokens_1125_, v_val_1124_);
if (lean_ptr_tag(v___x_1132_) == 0)
{
lean_object* v_a_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
lean_del_object(v___x_1130_);
lean_dec(v_aliases_1128_);
lean_dec_ref(v_categories_1127_);
lean_dec_ref(v_kinds_1126_);
v_a_1133_ = lean_ctor_get(v___x_1132_, 0);
lean_inc(v_a_1133_);
lean_dec_ref_known(v___x_1132_, 1);
v___x_1134_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__0));
v___x_1135_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__1));
v___x_1136_ = lean_unsigned_to_nat(176u);
v___x_1137_ = lean_unsigned_to_nat(26u);
v___x_1138_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__2));
v___x_1139_ = lean_string_append(v___x_1138_, v_a_1133_);
lean_dec(v_a_1133_);
v___x_1140_ = l_mkPanicMessageWithDecl(v___x_1134_, v___x_1135_, v___x_1136_, v___x_1137_, v___x_1139_);
lean_dec_ref(v___x_1139_);
v___x_1141_ = l_panic___at___00Lean_Parser_ParserExtension_addEntryImpl_spec__0(v___x_1140_);
return v___x_1141_;
}
else
{
lean_object* v_a_1142_; lean_object* v___x_1144_; 
v_a_1142_ = lean_ctor_get(v___x_1132_, 0);
lean_inc(v_a_1142_);
lean_dec_ref_known(v___x_1132_, 1);
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 0, v_a_1142_);
v___x_1144_ = v___x_1130_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v_a_1142_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_kinds_1126_);
lean_ctor_set(v_reuseFailAlloc_1145_, 2, v_categories_1127_);
lean_ctor_set(v_reuseFailAlloc_1145_, 3, v_aliases_1128_);
v___x_1144_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
return v___x_1144_;
}
}
}
}
case 1:
{
lean_object* v_val_1147_; lean_object* v_tokens_1148_; lean_object* v_kinds_1149_; lean_object* v_categories_1150_; lean_object* v_aliases_1151_; lean_object* v___x_1153_; uint8_t v_isShared_1154_; uint8_t v_isSharedCheck_1159_; 
v_val_1147_ = lean_ctor_get(v_e_1123_, 0);
lean_inc(v_val_1147_);
lean_dec_ref_known(v_e_1123_, 1);
v_tokens_1148_ = lean_ctor_get(v_s_1122_, 0);
v_kinds_1149_ = lean_ctor_get(v_s_1122_, 1);
v_categories_1150_ = lean_ctor_get(v_s_1122_, 2);
v_aliases_1151_ = lean_ctor_get(v_s_1122_, 3);
v_isSharedCheck_1159_ = !lean_is_exclusive(v_s_1122_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1153_ = v_s_1122_;
v_isShared_1154_ = v_isSharedCheck_1159_;
goto v_resetjp_1152_;
}
else
{
lean_inc(v_aliases_1151_);
lean_inc(v_categories_1150_);
lean_inc(v_kinds_1149_);
lean_inc(v_tokens_1148_);
lean_dec(v_s_1122_);
v___x_1153_ = lean_box(0);
v_isShared_1154_ = v_isSharedCheck_1159_;
goto v_resetjp_1152_;
}
v_resetjp_1152_:
{
lean_object* v___x_1155_; lean_object* v___x_1157_; 
v___x_1155_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v_kinds_1149_, v_val_1147_);
if (v_isShared_1154_ == 0)
{
lean_ctor_set(v___x_1153_, 1, v___x_1155_);
v___x_1157_ = v___x_1153_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_tokens_1148_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v___x_1155_);
lean_ctor_set(v_reuseFailAlloc_1158_, 2, v_categories_1150_);
lean_ctor_set(v_reuseFailAlloc_1158_, 3, v_aliases_1151_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
return v___x_1157_;
}
}
}
case 2:
{
lean_object* v_catName_1160_; lean_object* v_declName_1161_; uint8_t v_behavior_1162_; lean_object* v_tokens_1163_; lean_object* v_kinds_1164_; lean_object* v_categories_1165_; lean_object* v_aliases_1166_; uint8_t v___x_1167_; 
v_catName_1160_ = lean_ctor_get(v_e_1123_, 0);
lean_inc(v_catName_1160_);
v_declName_1161_ = lean_ctor_get(v_e_1123_, 1);
lean_inc(v_declName_1161_);
v_behavior_1162_ = lean_ctor_get_uint8(v_e_1123_, sizeof(void*)*2);
lean_dec_ref_known(v_e_1123_, 2);
v_tokens_1163_ = lean_ctor_get(v_s_1122_, 0);
v_kinds_1164_ = lean_ctor_get(v_s_1122_, 1);
v_categories_1165_ = lean_ctor_get(v_s_1122_, 2);
v_aliases_1166_ = lean_ctor_get(v_s_1122_, 3);
v___x_1167_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_categories_1165_, v_catName_1160_);
if (v___x_1167_ == 0)
{
lean_object* v___x_1169_; uint8_t v_isShared_1170_; uint8_t v_isSharedCheck_1178_; 
lean_inc(v_aliases_1166_);
lean_inc_ref(v_categories_1165_);
lean_inc_ref(v_kinds_1164_);
lean_inc_ref(v_tokens_1163_);
v_isSharedCheck_1178_ = !lean_is_exclusive(v_s_1122_);
if (v_isSharedCheck_1178_ == 0)
{
lean_object* v_unused_1179_; lean_object* v_unused_1180_; lean_object* v_unused_1181_; lean_object* v_unused_1182_; 
v_unused_1179_ = lean_ctor_get(v_s_1122_, 3);
lean_dec(v_unused_1179_);
v_unused_1180_ = lean_ctor_get(v_s_1122_, 2);
lean_dec(v_unused_1180_);
v_unused_1181_ = lean_ctor_get(v_s_1122_, 1);
lean_dec(v_unused_1181_);
v_unused_1182_ = lean_ctor_get(v_s_1122_, 0);
lean_dec(v_unused_1182_);
v___x_1169_ = v_s_1122_;
v_isShared_1170_ = v_isSharedCheck_1178_;
goto v_resetjp_1168_;
}
else
{
lean_dec(v_s_1122_);
v___x_1169_ = lean_box(0);
v_isShared_1170_ = v_isSharedCheck_1178_;
goto v_resetjp_1168_;
}
v_resetjp_1168_:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1176_; 
v___x_1171_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_1172_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory___closed__0));
v___x_1173_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1173_, 0, v_declName_1161_);
lean_ctor_set(v___x_1173_, 1, v___x_1171_);
lean_ctor_set(v___x_1173_, 2, v___x_1172_);
lean_ctor_set_uint8(v___x_1173_, sizeof(void*)*3, v_behavior_1162_);
v___x_1174_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__1___redArg(v_categories_1165_, v_catName_1160_, v___x_1173_);
if (v_isShared_1170_ == 0)
{
lean_ctor_set(v___x_1169_, 2, v___x_1174_);
v___x_1176_ = v___x_1169_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v_tokens_1163_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_kinds_1164_);
lean_ctor_set(v_reuseFailAlloc_1177_, 2, v___x_1174_);
lean_ctor_set(v_reuseFailAlloc_1177_, 3, v_aliases_1166_);
v___x_1176_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
return v___x_1176_;
}
}
}
else
{
lean_dec(v_declName_1161_);
lean_dec(v_catName_1160_);
return v_s_1122_;
}
}
case 3:
{
lean_object* v_catName_1183_; lean_object* v_declName_1184_; uint8_t v_leading_1185_; lean_object* v_p_1186_; lean_object* v_prio_1187_; lean_object* v_tokens_1188_; lean_object* v_kinds_1189_; lean_object* v_categories_1190_; lean_object* v_aliases_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1209_; 
v_catName_1183_ = lean_ctor_get(v_e_1123_, 0);
lean_inc(v_catName_1183_);
v_declName_1184_ = lean_ctor_get(v_e_1123_, 1);
lean_inc(v_declName_1184_);
v_leading_1185_ = lean_ctor_get_uint8(v_e_1123_, sizeof(void*)*4);
v_p_1186_ = lean_ctor_get(v_e_1123_, 2);
lean_inc_ref(v_p_1186_);
v_prio_1187_ = lean_ctor_get(v_e_1123_, 3);
lean_inc(v_prio_1187_);
lean_dec_ref_known(v_e_1123_, 4);
v_tokens_1188_ = lean_ctor_get(v_s_1122_, 0);
v_kinds_1189_ = lean_ctor_get(v_s_1122_, 1);
v_categories_1190_ = lean_ctor_get(v_s_1122_, 2);
v_aliases_1191_ = lean_ctor_get(v_s_1122_, 3);
v_isSharedCheck_1209_ = !lean_is_exclusive(v_s_1122_);
if (v_isSharedCheck_1209_ == 0)
{
v___x_1193_ = v_s_1122_;
v_isShared_1194_ = v_isSharedCheck_1209_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_aliases_1191_);
lean_inc(v_categories_1190_);
lean_inc(v_kinds_1189_);
lean_inc(v_tokens_1188_);
lean_dec(v_s_1122_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1209_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v___x_1195_; 
v___x_1195_ = l_Lean_Parser_addParser(v_categories_1190_, v_catName_1183_, v_declName_1184_, v_leading_1185_, v_p_1186_, v_prio_1187_);
if (lean_ptr_tag(v___x_1195_) == 0)
{
lean_object* v_a_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
lean_del_object(v___x_1193_);
lean_dec(v_aliases_1191_);
lean_dec_ref(v_kinds_1189_);
lean_dec_ref(v_tokens_1188_);
v_a_1196_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_a_1196_);
lean_dec_ref_known(v___x_1195_, 1);
v___x_1197_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__0));
v___x_1198_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__1));
v___x_1199_ = lean_unsigned_to_nat(186u);
v___x_1200_ = lean_unsigned_to_nat(30u);
v___x_1201_ = ((lean_object*)(l_Lean_Parser_ParserExtension_addEntryImpl___closed__2));
v___x_1202_ = lean_string_append(v___x_1201_, v_a_1196_);
lean_dec(v_a_1196_);
v___x_1203_ = l_mkPanicMessageWithDecl(v___x_1197_, v___x_1198_, v___x_1199_, v___x_1200_, v___x_1202_);
lean_dec_ref(v___x_1202_);
v___x_1204_ = l_panic___at___00Lean_Parser_ParserExtension_addEntryImpl_spec__0(v___x_1203_);
return v___x_1204_;
}
else
{
lean_object* v_a_1205_; lean_object* v___x_1207_; 
v_a_1205_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_a_1205_);
lean_dec_ref_known(v___x_1195_, 1);
if (v_isShared_1194_ == 0)
{
lean_ctor_set(v___x_1193_, 2, v_a_1205_);
v___x_1207_ = v___x_1193_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v_tokens_1188_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v_kinds_1189_);
lean_ctor_set(v_reuseFailAlloc_1208_, 2, v_a_1205_);
lean_ctor_set(v_reuseFailAlloc_1208_, 3, v_aliases_1191_);
v___x_1207_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
return v___x_1207_;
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
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = ((lean_object*)(l_Lean_Parser_registerAliasCore___redArg___closed__0));
v___x_1212_ = lean_mk_io_user_error(v___x_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___redArg(lean_object* v_mapRef_1215_, lean_object* v_aliasName_1216_, lean_object* v_value_1217_){
_start:
{
uint8_t v___x_1219_; 
v___x_1219_ = l_Lean_initializing();
if (v___x_1219_ == 0)
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
lean_dec_ref(v_value_1217_);
lean_dec(v_aliasName_1216_);
v___x_1220_ = lean_obj_once(&l_Lean_Parser_registerAliasCore___redArg___closed__1, &l_Lean_Parser_registerAliasCore___redArg___closed__1_once, _init_l_Lean_Parser_registerAliasCore___redArg___closed__1);
v___x_1221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1221_, 0, v___x_1220_);
return v___x_1221_;
}
else
{
lean_object* v___x_1222_; uint8_t v___x_1223_; 
v___x_1222_ = lean_st_ref_get(v_mapRef_1215_);
v___x_1223_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_aliasName_1216_, v___x_1222_);
lean_dec(v___x_1222_);
if (v___x_1223_ == 0)
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1224_ = lean_st_ref_take(v_mapRef_1215_);
v___x_1225_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_aliasName_1216_, v_value_1217_, v___x_1224_);
v___x_1226_ = lean_st_ref_put(v_mapRef_1215_, v___x_1225_);
v___x_1227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1226_);
return v___x_1227_;
}
else
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
lean_dec_ref(v_value_1217_);
v___x_1228_ = ((lean_object*)(l_Lean_Parser_registerAliasCore___redArg___closed__2));
v___x_1229_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1216_, v___x_1223_);
v___x_1230_ = lean_string_append(v___x_1228_, v___x_1229_);
lean_dec_ref(v___x_1229_);
v___x_1231_ = ((lean_object*)(l_Lean_Parser_registerAliasCore___redArg___closed__3));
v___x_1232_ = lean_string_append(v___x_1230_, v___x_1231_);
v___x_1233_ = lean_mk_io_user_error(v___x_1232_);
v___x_1234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
return v___x_1234_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___redArg___boxed(lean_object* v_mapRef_1235_, lean_object* v_aliasName_1236_, lean_object* v_value_1237_, lean_object* v_a_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_Lean_Parser_registerAliasCore___redArg(v_mapRef_1235_, v_aliasName_1236_, v_value_1237_);
lean_dec(v_mapRef_1235_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore(lean_object* v_00_u03b1_1240_, lean_object* v_mapRef_1241_, lean_object* v_aliasName_1242_, lean_object* v_value_1243_){
_start:
{
lean_object* v___x_1245_; 
v___x_1245_ = l_Lean_Parser_registerAliasCore___redArg(v_mapRef_1241_, v_aliasName_1242_, v_value_1243_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAliasCore___boxed(lean_object* v_00_u03b1_1246_, lean_object* v_mapRef_1247_, lean_object* v_aliasName_1248_, lean_object* v_value_1249_, lean_object* v_a_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_Lean_Parser_registerAliasCore(v_00_u03b1_1246_, v_mapRef_1247_, v_aliasName_1248_, v_value_1249_);
lean_dec(v_mapRef_1247_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___redArg(lean_object* v_mapRef_1252_, lean_object* v_aliasName_1253_){
_start:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; 
v___x_1255_ = lean_st_ref_get(v_mapRef_1252_);
v___x_1256_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1255_, v_aliasName_1253_);
lean_dec(v___x_1255_);
v___x_1257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1256_);
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___redArg___boxed(lean_object* v_mapRef_1258_, lean_object* v_aliasName_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l_Lean_Parser_getAlias___redArg(v_mapRef_1258_, v_aliasName_1259_);
lean_dec(v_aliasName_1259_);
lean_dec(v_mapRef_1258_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias(lean_object* v_00_u03b1_1262_, lean_object* v_mapRef_1263_, lean_object* v_aliasName_1264_){
_start:
{
lean_object* v___x_1266_; 
v___x_1266_ = l_Lean_Parser_getAlias___redArg(v_mapRef_1263_, v_aliasName_1264_);
return v___x_1266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getAlias___boxed(lean_object* v_00_u03b1_1267_, lean_object* v_mapRef_1268_, lean_object* v_aliasName_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_Lean_Parser_getAlias(v_00_u03b1_1267_, v_mapRef_1268_, v_aliasName_1269_);
lean_dec(v_aliasName_1269_);
lean_dec(v_mapRef_1268_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___redArg(lean_object* v_aliases_1276_, lean_object* v_aliasName_1277_){
_start:
{
lean_object* v___x_1278_; 
v___x_1278_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_aliases_1276_, v_aliasName_1277_);
if (!lean_is_scalar(v___x_1278_))
{
lean_object* v_val_1286_; 
v_val_1286_ = lean_ctor_get(v___x_1278_, 0);
lean_inc(v_val_1286_);
lean_dec_ref_known(v___x_1278_, 1);
switch(lean_obj_tag(v_val_1286_))
{
case 0:
{
lean_object* v_p_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1294_; 
lean_dec(v_aliasName_1277_);
v_p_1287_ = lean_ctor_get(v_val_1286_, 0);
v_isSharedCheck_1294_ = !lean_is_exclusive(v_val_1286_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1289_ = v_val_1286_;
v_isShared_1290_ = v_isSharedCheck_1294_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_p_1287_);
lean_dec(v_val_1286_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1294_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1292_; 
if (v_isShared_1290_ == 0)
{
lean_ctor_set_tag(v___x_1289_, 1);
v___x_1292_ = v___x_1289_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v_p_1287_);
v___x_1292_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
return v___x_1292_;
}
}
}
case 1:
{
lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1307_; 
v_isSharedCheck_1307_ = !lean_is_exclusive(v_val_1286_);
if (v_isSharedCheck_1307_ == 0)
{
lean_object* v_unused_1308_; 
v_unused_1308_ = lean_ctor_get(v_val_1286_, 0);
lean_dec(v_unused_1308_);
v___x_1296_ = v_val_1286_;
v_isShared_1297_ = v_isSharedCheck_1307_;
goto v_resetjp_1295_;
}
else
{
lean_dec(v_val_1286_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1307_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v___x_1298_; uint8_t v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1305_; 
v___x_1298_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1299_ = 1;
v___x_1300_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1277_, v___x_1299_);
v___x_1301_ = lean_string_append(v___x_1298_, v___x_1300_);
lean_dec_ref(v___x_1300_);
v___x_1302_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__2));
v___x_1303_ = lean_string_append(v___x_1301_, v___x_1302_);
if (v_isShared_1297_ == 0)
{
lean_ctor_set_tag(v___x_1296_, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1303_);
v___x_1305_ = v___x_1296_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1303_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
case 2:
{
lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1321_; 
v_isSharedCheck_1321_ = !lean_is_exclusive(v_val_1286_);
if (v_isSharedCheck_1321_ == 0)
{
lean_object* v_unused_1322_; 
v_unused_1322_ = lean_ctor_get(v_val_1286_, 0);
lean_dec(v_unused_1322_);
v___x_1310_ = v_val_1286_;
v_isShared_1311_ = v_isSharedCheck_1321_;
goto v_resetjp_1309_;
}
else
{
lean_dec(v_val_1286_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1321_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1312_; uint8_t v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1319_; 
v___x_1312_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1313_ = 1;
v___x_1314_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1277_, v___x_1313_);
v___x_1315_ = lean_string_append(v___x_1312_, v___x_1314_);
lean_dec_ref(v___x_1314_);
v___x_1316_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__3));
v___x_1317_ = lean_string_append(v___x_1315_, v___x_1316_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set_tag(v___x_1310_, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1317_);
v___x_1319_ = v___x_1310_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v___x_1317_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1279_; uint8_t v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; 
v___x_1279_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1280_ = 1;
v___x_1281_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1277_, v___x_1280_);
v___x_1282_ = lean_string_append(v___x_1279_, v___x_1281_);
lean_dec_ref(v___x_1281_);
v___x_1283_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__1));
v___x_1284_ = lean_string_append(v___x_1282_, v___x_1283_);
v___x_1285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
return v___x_1285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___redArg___boxed(lean_object* v_aliases_1323_, lean_object* v_aliasName_1324_){
_start:
{
lean_object* v_res_1325_; 
v_res_1325_ = l_Lean_Parser_AliasTable_getConst___redArg(v_aliases_1323_, v_aliasName_1324_);
lean_dec(v_aliases_1323_);
return v_res_1325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst(lean_object* v_00_u03b1_1326_, lean_object* v_aliases_1327_, lean_object* v_aliasName_1328_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l_Lean_Parser_AliasTable_getConst___redArg(v_aliases_1327_, v_aliasName_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getConst___boxed(lean_object* v_00_u03b1_1330_, lean_object* v_aliases_1331_, lean_object* v_aliasName_1332_){
_start:
{
lean_object* v_res_1333_; 
v_res_1333_ = l_Lean_Parser_AliasTable_getConst(v_00_u03b1_1330_, v_aliases_1331_, v_aliasName_1332_);
lean_dec(v_aliases_1331_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___redArg(lean_object* v_aliases_1335_, lean_object* v_aliasName_1336_){
_start:
{
lean_object* v___x_1337_; 
v___x_1337_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_aliases_1335_, v_aliasName_1336_);
if (!lean_is_scalar(v___x_1337_))
{
lean_object* v_val_1345_; lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1366_; 
v_val_1345_ = lean_ctor_get(v___x_1337_, 0);
v_isSharedCheck_1366_ = !lean_is_exclusive(v___x_1337_);
if (v_isSharedCheck_1366_ == 0)
{
v___x_1347_ = v___x_1337_;
v_isShared_1348_ = v_isSharedCheck_1366_;
goto v_resetjp_1346_;
}
else
{
lean_inc(v_val_1345_);
lean_dec(v___x_1337_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1366_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
if (lean_obj_tag(v_val_1345_) == 1)
{
lean_object* v_p_1349_; lean_object* v___x_1351_; uint8_t v_isShared_1352_; uint8_t v_isSharedCheck_1356_; 
lean_del_object(v___x_1347_);
lean_dec(v_aliasName_1336_);
v_p_1349_ = lean_ctor_get(v_val_1345_, 0);
v_isSharedCheck_1356_ = !lean_is_exclusive(v_val_1345_);
if (v_isSharedCheck_1356_ == 0)
{
v___x_1351_ = v_val_1345_;
v_isShared_1352_ = v_isSharedCheck_1356_;
goto v_resetjp_1350_;
}
else
{
lean_inc(v_p_1349_);
lean_dec(v_val_1345_);
v___x_1351_ = lean_box(0);
v_isShared_1352_ = v_isSharedCheck_1356_;
goto v_resetjp_1350_;
}
v_resetjp_1350_:
{
lean_object* v___x_1354_; 
if (v_isShared_1352_ == 0)
{
v___x_1354_ = v___x_1351_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_p_1349_);
v___x_1354_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
return v___x_1354_;
}
}
}
else
{
lean_object* v___x_1357_; uint8_t v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1364_; 
lean_dec(v_val_1345_);
v___x_1357_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1358_ = 1;
v___x_1359_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1336_, v___x_1358_);
v___x_1360_ = lean_string_append(v___x_1357_, v___x_1359_);
lean_dec_ref(v___x_1359_);
v___x_1361_ = ((lean_object*)(l_Lean_Parser_AliasTable_getUnary___redArg___closed__0));
v___x_1362_ = lean_string_append(v___x_1360_, v___x_1361_);
if (v_isShared_1348_ == 0)
{
lean_ctor_set_tag(v___x_1347_, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1362_);
v___x_1364_ = v___x_1347_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v___x_1362_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
return v___x_1364_;
}
}
}
}
else
{
lean_object* v___x_1338_; uint8_t v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1338_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1339_ = 1;
v___x_1340_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1336_, v___x_1339_);
v___x_1341_ = lean_string_append(v___x_1338_, v___x_1340_);
lean_dec_ref(v___x_1340_);
v___x_1342_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__1));
v___x_1343_ = lean_string_append(v___x_1341_, v___x_1342_);
v___x_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
return v___x_1344_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___redArg___boxed(lean_object* v_aliases_1367_, lean_object* v_aliasName_1368_){
_start:
{
lean_object* v_res_1369_; 
v_res_1369_ = l_Lean_Parser_AliasTable_getUnary___redArg(v_aliases_1367_, v_aliasName_1368_);
lean_dec(v_aliases_1367_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary(lean_object* v_00_u03b1_1370_, lean_object* v_aliases_1371_, lean_object* v_aliasName_1372_){
_start:
{
lean_object* v___x_1373_; 
v___x_1373_ = l_Lean_Parser_AliasTable_getUnary___redArg(v_aliases_1371_, v_aliasName_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getUnary___boxed(lean_object* v_00_u03b1_1374_, lean_object* v_aliases_1375_, lean_object* v_aliasName_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_Parser_AliasTable_getUnary(v_00_u03b1_1374_, v_aliases_1375_, v_aliasName_1376_);
lean_dec(v_aliases_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___redArg(lean_object* v_aliases_1379_, lean_object* v_aliasName_1380_){
_start:
{
lean_object* v___x_1381_; 
v___x_1381_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_aliases_1379_, v_aliasName_1380_);
if (!lean_is_scalar(v___x_1381_))
{
lean_object* v_val_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1410_; 
v_val_1389_ = lean_ctor_get(v___x_1381_, 0);
v_isSharedCheck_1410_ = !lean_is_exclusive(v___x_1381_);
if (v_isSharedCheck_1410_ == 0)
{
v___x_1391_ = v___x_1381_;
v_isShared_1392_ = v_isSharedCheck_1410_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_val_1389_);
lean_dec(v___x_1381_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1410_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
if (lean_obj_tag(v_val_1389_) == 2)
{
lean_object* v_p_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1400_; 
lean_del_object(v___x_1391_);
lean_dec(v_aliasName_1380_);
v_p_1393_ = lean_ctor_get(v_val_1389_, 0);
v_isSharedCheck_1400_ = !lean_is_exclusive(v_val_1389_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1395_ = v_val_1389_;
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_p_1393_);
lean_dec(v_val_1389_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1398_; 
if (v_isShared_1396_ == 0)
{
lean_ctor_set_tag(v___x_1395_, 1);
v___x_1398_ = v___x_1395_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v_p_1393_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
return v___x_1398_;
}
}
}
else
{
lean_object* v___x_1401_; uint8_t v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1408_; 
lean_dec(v_val_1389_);
v___x_1401_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1402_ = 1;
v___x_1403_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1380_, v___x_1402_);
v___x_1404_ = lean_string_append(v___x_1401_, v___x_1403_);
lean_dec_ref(v___x_1403_);
v___x_1405_ = ((lean_object*)(l_Lean_Parser_AliasTable_getBinary___redArg___closed__0));
v___x_1406_ = lean_string_append(v___x_1404_, v___x_1405_);
if (v_isShared_1392_ == 0)
{
lean_ctor_set_tag(v___x_1391_, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1406_);
v___x_1408_ = v___x_1391_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v___x_1406_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
}
else
{
lean_object* v___x_1382_; uint8_t v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1382_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__0));
v___x_1383_ = 1;
v___x_1384_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_aliasName_1380_, v___x_1383_);
v___x_1385_ = lean_string_append(v___x_1382_, v___x_1384_);
lean_dec_ref(v___x_1384_);
v___x_1386_ = ((lean_object*)(l_Lean_Parser_AliasTable_getConst___redArg___closed__1));
v___x_1387_ = lean_string_append(v___x_1385_, v___x_1386_);
v___x_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
return v___x_1388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___redArg___boxed(lean_object* v_aliases_1411_, lean_object* v_aliasName_1412_){
_start:
{
lean_object* v_res_1413_; 
v_res_1413_ = l_Lean_Parser_AliasTable_getBinary___redArg(v_aliases_1411_, v_aliasName_1412_);
lean_dec(v_aliases_1411_);
return v_res_1413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary(lean_object* v_00_u03b1_1414_, lean_object* v_aliases_1415_, lean_object* v_aliasName_1416_){
_start:
{
lean_object* v___x_1417_; 
v___x_1417_ = l_Lean_Parser_AliasTable_getBinary___redArg(v_aliases_1415_, v_aliasName_1416_);
return v___x_1417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_AliasTable_getBinary___boxed(lean_object* v_00_u03b1_1418_, lean_object* v_aliases_1419_, lean_object* v_aliasName_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l_Lean_Parser_AliasTable_getBinary(v_00_u03b1_1418_, v_aliases_1419_, v_aliasName_1420_);
lean_dec(v_aliases_1419_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___redArg(lean_object* v_mapRef_1422_, lean_object* v_aliasName_1423_){
_start:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1425_ = lean_st_ref_get(v_mapRef_1422_);
v___x_1426_ = l_Lean_Parser_AliasTable_getConst___redArg(v___x_1425_, v_aliasName_1423_);
lean_dec(v___x_1425_);
v___x_1427_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_1426_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___redArg___boxed(lean_object* v_mapRef_1428_, lean_object* v_aliasName_1429_, lean_object* v_a_1430_){
_start:
{
lean_object* v_res_1431_; 
v_res_1431_ = l_Lean_Parser_getConstAlias___redArg(v_mapRef_1428_, v_aliasName_1429_);
lean_dec(v_mapRef_1428_);
return v_res_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias(lean_object* v_00_u03b1_1432_, lean_object* v_mapRef_1433_, lean_object* v_aliasName_1434_){
_start:
{
lean_object* v___x_1436_; 
v___x_1436_ = l_Lean_Parser_getConstAlias___redArg(v_mapRef_1433_, v_aliasName_1434_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getConstAlias___boxed(lean_object* v_00_u03b1_1437_, lean_object* v_mapRef_1438_, lean_object* v_aliasName_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v_res_1441_; 
v_res_1441_ = l_Lean_Parser_getConstAlias(v_00_u03b1_1437_, v_mapRef_1438_, v_aliasName_1439_);
lean_dec(v_mapRef_1438_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___redArg(lean_object* v_mapRef_1442_, lean_object* v_aliasName_1443_){
_start:
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1445_ = lean_st_ref_get(v_mapRef_1442_);
v___x_1446_ = l_Lean_Parser_AliasTable_getUnary___redArg(v___x_1445_, v_aliasName_1443_);
lean_dec(v___x_1445_);
v___x_1447_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_1446_);
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___redArg___boxed(lean_object* v_mapRef_1448_, lean_object* v_aliasName_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l_Lean_Parser_getUnaryAlias___redArg(v_mapRef_1448_, v_aliasName_1449_);
lean_dec(v_mapRef_1448_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias(lean_object* v_00_u03b1_1452_, lean_object* v_mapRef_1453_, lean_object* v_aliasName_1454_){
_start:
{
lean_object* v___x_1456_; 
v___x_1456_ = l_Lean_Parser_getUnaryAlias___redArg(v_mapRef_1453_, v_aliasName_1454_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getUnaryAlias___boxed(lean_object* v_00_u03b1_1457_, lean_object* v_mapRef_1458_, lean_object* v_aliasName_1459_, lean_object* v_a_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_Lean_Parser_getUnaryAlias(v_00_u03b1_1457_, v_mapRef_1458_, v_aliasName_1459_);
lean_dec(v_mapRef_1458_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___redArg(lean_object* v_mapRef_1462_, lean_object* v_aliasName_1463_){
_start:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1465_ = lean_st_ref_get(v_mapRef_1462_);
v___x_1466_ = l_Lean_Parser_AliasTable_getBinary___redArg(v___x_1465_, v_aliasName_1463_);
lean_dec(v___x_1465_);
v___x_1467_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___redArg___boxed(lean_object* v_mapRef_1468_, lean_object* v_aliasName_1469_, lean_object* v_a_1470_){
_start:
{
lean_object* v_res_1471_; 
v_res_1471_ = l_Lean_Parser_getBinaryAlias___redArg(v_mapRef_1468_, v_aliasName_1469_);
lean_dec(v_mapRef_1468_);
return v_res_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias(lean_object* v_00_u03b1_1472_, lean_object* v_mapRef_1473_, lean_object* v_aliasName_1474_){
_start:
{
lean_object* v___x_1476_; 
v___x_1476_ = l_Lean_Parser_getBinaryAlias___redArg(v_mapRef_1473_, v_aliasName_1474_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getBinaryAlias___boxed(lean_object* v_00_u03b1_1477_, lean_object* v_mapRef_1478_, lean_object* v_aliasName_1479_, lean_object* v_a_1480_){
_start:
{
lean_object* v_res_1481_; 
v_res_1481_ = l_Lean_Parser_getBinaryAlias(v_00_u03b1_1477_, v_mapRef_1478_, v_aliasName_1479_);
lean_dec(v_mapRef_1478_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; 
v___x_1483_ = lean_box(1);
v___x_1484_ = lean_st_mk_ref(v___x_1483_);
v___x_1485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1484_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2____boxed(lean_object* v_a_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2_();
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1489_ = lean_box(1);
v___x_1490_ = lean_st_mk_ref(v___x_1489_);
v___x_1491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1490_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2____boxed(lean_object* v_a_1492_){
_start:
{
lean_object* v_res_1493_; 
v_res_1493_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2_();
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1495_ = lean_box(1);
v___x_1496_ = lean_st_mk_ref(v___x_1495_);
v___x_1497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1497_, 0, v___x_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2____boxed(lean_object* v_a_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2_();
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(lean_object* v_t_1500_, lean_object* v_k_1501_, lean_object* v_fallback_1502_){
_start:
{
if (!lean_is_scalar(v_t_1500_))
{
lean_object* v_k_1503_; lean_object* v_v_1504_; lean_object* v_l_1505_; lean_object* v_r_1506_; uint8_t v___x_1507_; 
v_k_1503_ = lean_ctor_get(v_t_1500_, 1);
v_v_1504_ = lean_ctor_get(v_t_1500_, 2);
v_l_1505_ = lean_ctor_get(v_t_1500_, 3);
v_r_1506_ = lean_ctor_get(v_t_1500_, 4);
v___x_1507_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1501_, v_k_1503_);
switch(v___x_1507_)
{
case 0:
{
v_t_1500_ = v_l_1505_;
goto _start;
}
case 1:
{
lean_inc(v_v_1504_);
return v_v_1504_;
}
case 2:
{
v_t_1500_ = v_r_1506_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_1502_);
return v_fallback_1502_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg___boxed(lean_object* v_t_1510_, lean_object* v_k_1511_, lean_object* v_fallback_1512_){
_start:
{
lean_object* v_res_1513_; 
v_res_1513_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(v_t_1510_, v_k_1511_, v_fallback_1512_);
lean_dec(v_fallback_1512_);
lean_dec(v_k_1511_);
lean_dec(v_t_1510_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserAliasInfo(lean_object* v_aliasName_1520_){
_start:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1522_ = l_Lean_Parser_parserAliases2infoRef;
v___x_1523_ = lean_st_ref_get(v___x_1522_);
v___x_1524_ = ((lean_object*)(l_Lean_Parser_getParserAliasInfo___closed__1));
v___x_1525_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(v___x_1523_, v_aliasName_1520_, v___x_1524_);
lean_dec(v___x_1523_);
v___x_1526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1525_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserAliasInfo___boxed(lean_object* v_aliasName_1527_, lean_object* v_a_1528_){
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l_Lean_Parser_getParserAliasInfo(v_aliasName_1527_);
lean_dec(v_aliasName_1527_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0(lean_object* v_00_u03b4_1530_, lean_object* v_t_1531_, lean_object* v_k_1532_, lean_object* v_fallback_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___redArg(v_t_1531_, v_k_1532_, v_fallback_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0___boxed(lean_object* v_00_u03b4_1535_, lean_object* v_t_1536_, lean_object* v_k_1537_, lean_object* v_fallback_1538_){
_start:
{
lean_object* v_res_1539_; 
v_res_1539_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Parser_getParserAliasInfo_spec__0(v_00_u03b4_1535_, v_t_1536_, v_k_1537_, v_fallback_1538_);
lean_dec(v_fallback_1538_);
lean_dec(v_k_1537_);
lean_dec(v_t_1536_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAlias(lean_object* v_aliasName_1540_, lean_object* v_declName_1541_, lean_object* v_p_1542_, lean_object* v_kind_x3f_1543_, lean_object* v_info_1544_){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1562_ = l_Lean_Parser_parserAliasesRef;
lean_inc(v_aliasName_1540_);
v___x_1563_ = l_Lean_Parser_registerAliasCore___redArg(v___x_1562_, v_aliasName_1540_, v_p_1542_);
if (lean_ptr_tag(v___x_1563_) == 0)
{
lean_dec_ref_known(v___x_1563_, 1);
if (lean_obj_tag(v_kind_x3f_1543_) == 1)
{
lean_object* v_val_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v_val_1564_ = lean_ctor_get(v_kind_x3f_1543_, 0);
lean_inc(v_val_1564_);
lean_dec_ref_known(v_kind_x3f_1543_, 1);
v___x_1565_ = l_Lean_Parser_parserAlias2kindRef;
v___x_1566_ = lean_st_ref_take(v___x_1565_);
lean_inc(v_aliasName_1540_);
v___x_1567_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_aliasName_1540_, v_val_1564_, v___x_1566_);
v___x_1568_ = lean_st_ref_put(v___x_1565_, v___x_1567_);
goto v___jp_1546_;
}
else
{
lean_dec(v_kind_x3f_1543_);
goto v___jp_1546_;
}
}
else
{
lean_dec_ref(v_info_1544_);
lean_dec(v_kind_x3f_1543_);
lean_dec(v_declName_1541_);
lean_dec(v_aliasName_1540_);
return v___x_1563_;
}
v___jp_1546_:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v_stackSz_x3f_1549_; uint8_t v_autoGroupArgs_1550_; lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1560_; 
v___x_1547_ = l_Lean_Parser_parserAliases2infoRef;
v___x_1548_ = lean_st_ref_take(v___x_1547_);
v_stackSz_x3f_1549_ = lean_ctor_get(v_info_1544_, 1);
v_autoGroupArgs_1550_ = lean_ctor_get_uint8(v_info_1544_, sizeof(void*)*2);
v_isSharedCheck_1560_ = !lean_is_exclusive(v_info_1544_);
if (v_isSharedCheck_1560_ == 0)
{
lean_object* v_unused_1561_; 
v_unused_1561_ = lean_ctor_get(v_info_1544_, 0);
lean_dec(v_unused_1561_);
v___x_1552_ = v_info_1544_;
v_isShared_1553_ = v_isSharedCheck_1560_;
goto v_resetjp_1551_;
}
else
{
lean_inc(v_stackSz_x3f_1549_);
lean_dec(v_info_1544_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1560_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v___x_1555_; 
if (v_isShared_1553_ == 0)
{
lean_ctor_set(v___x_1552_, 0, v_declName_1541_);
v___x_1555_ = v___x_1552_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v_declName_1541_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v_stackSz_x3f_1549_);
lean_ctor_set_uint8(v_reuseFailAlloc_1559_, sizeof(void*)*2, v_autoGroupArgs_1550_);
v___x_1555_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1556_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_aliasName_1540_, v___x_1555_, v___x_1548_);
v___x_1557_ = lean_st_ref_put(v___x_1547_, v___x_1556_);
v___x_1558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1557_);
return v___x_1558_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerAlias___boxed(lean_object* v_aliasName_1569_, lean_object* v_declName_1570_, lean_object* v_p_1571_, lean_object* v_kind_x3f_1572_, lean_object* v_info_1573_, lean_object* v_a_1574_){
_start:
{
lean_object* v_res_1575_; 
v_res_1575_ = l_Lean_Parser_registerAlias(v_aliasName_1569_, v_declName_1570_, v_p_1571_, v_kind_x3f_1572_, v_info_1573_);
return v_res_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeParserParserAliasValue___lam__0(lean_object* v_p_1576_){
_start:
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1577_, 0, v_p_1576_);
return v___x_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeForallParserParserAliasValue___lam__0(lean_object* v_p_1580_){
_start:
{
lean_object* v___x_1581_; 
v___x_1581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1581_, 0, v_p_1580_);
return v___x_1581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeForallParserForallParserAliasValue___lam__0(lean_object* v_p_1584_){
_start:
{
lean_object* v___x_1585_; 
v___x_1585_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1585_, 0, v_p_1584_);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isParserAlias(lean_object* v_aliasName_1588_){
_start:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v_a_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1606_; 
v___x_1590_ = l_Lean_Parser_parserAliasesRef;
v___x_1591_ = l_Lean_Parser_getAlias___redArg(v___x_1590_, v_aliasName_1588_);
v_a_1592_ = lean_ctor_get(v___x_1591_, 0);
v_isSharedCheck_1606_ = !lean_is_exclusive(v___x_1591_);
if (v_isSharedCheck_1606_ == 0)
{
v___x_1594_ = v___x_1591_;
v_isShared_1595_ = v_isSharedCheck_1606_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_a_1592_);
lean_dec(v___x_1591_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1606_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
if (lean_obj_tag(v_a_1592_) == 1)
{
uint8_t v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1599_; 
lean_dec_ref_known(v_a_1592_, 1);
v___x_1596_ = 1;
v___x_1597_ = lean_box(v___x_1596_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 0, v___x_1597_);
v___x_1599_ = v___x_1594_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v___x_1597_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
return v___x_1599_;
}
}
else
{
uint8_t v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1604_; 
lean_dec(v_a_1592_);
v___x_1601_ = 0;
v___x_1602_ = lean_box(v___x_1601_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 0, v___x_1602_);
v___x_1604_ = v___x_1594_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
return v___x_1604_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isParserAlias___boxed(lean_object* v_aliasName_1607_, lean_object* v_a_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l_Lean_Parser_isParserAlias(v_aliasName_1607_);
lean_dec(v_aliasName_1607_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxKindOfParserAlias_x3f(lean_object* v_aliasName_1610_){
_start:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1612_ = l_Lean_Parser_parserAlias2kindRef;
v___x_1613_ = lean_st_ref_get(v___x_1612_);
v___x_1614_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1613_, v_aliasName_1610_);
lean_dec(v___x_1613_);
v___x_1615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1615_, 0, v___x_1614_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxKindOfParserAlias_x3f___boxed(lean_object* v_aliasName_1616_, lean_object* v_a_1617_){
_start:
{
lean_object* v_res_1618_; 
v_res_1618_ = l_Lean_Parser_getSyntaxKindOfParserAlias_x3f(v_aliasName_1616_);
lean_dec(v_aliasName_1616_);
return v_res_1618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureUnaryParserAlias(lean_object* v_aliasName_1619_){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1621_ = l_Lean_Parser_parserAliasesRef;
v___x_1622_ = lean_box(0);
v___x_1623_ = l_Lean_Parser_getUnaryAlias___redArg(v___x_1621_, v_aliasName_1619_);
if (lean_ptr_tag(v___x_1623_) == 0)
{
lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1630_; 
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1623_);
if (v_isSharedCheck_1630_ == 0)
{
lean_object* v_unused_1631_; 
v_unused_1631_ = lean_ctor_get(v___x_1623_, 0);
lean_dec(v_unused_1631_);
v___x_1625_ = v___x_1623_;
v_isShared_1626_ = v_isSharedCheck_1630_;
goto v_resetjp_1624_;
}
else
{
lean_dec(v___x_1623_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1630_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v___x_1628_; 
if (v_isShared_1626_ == 0)
{
lean_ctor_set(v___x_1625_, 0, v___x_1622_);
v___x_1628_ = v___x_1625_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1622_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
return v___x_1628_;
}
}
}
else
{
lean_object* v_a_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1639_; 
v_a_1632_ = lean_ctor_get(v___x_1623_, 0);
v_isSharedCheck_1639_ = !lean_is_exclusive(v___x_1623_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1634_ = v___x_1623_;
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_a_1632_);
lean_dec(v___x_1623_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_a_1632_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
return v___x_1637_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureUnaryParserAlias___boxed(lean_object* v_aliasName_1640_, lean_object* v_a_1641_){
_start:
{
lean_object* v_res_1642_; 
v_res_1642_ = l_Lean_Parser_ensureUnaryParserAlias(v_aliasName_1640_);
return v_res_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureBinaryParserAlias(lean_object* v_aliasName_1643_){
_start:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1645_ = l_Lean_Parser_parserAliasesRef;
v___x_1646_ = lean_box(0);
v___x_1647_ = l_Lean_Parser_getBinaryAlias___redArg(v___x_1645_, v_aliasName_1643_);
if (lean_ptr_tag(v___x_1647_) == 0)
{
lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1654_; 
v_isSharedCheck_1654_ = !lean_is_exclusive(v___x_1647_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v___x_1647_, 0);
lean_dec(v_unused_1655_);
v___x_1649_ = v___x_1647_;
v_isShared_1650_ = v_isSharedCheck_1654_;
goto v_resetjp_1648_;
}
else
{
lean_dec(v___x_1647_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1654_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1652_; 
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 0, v___x_1646_);
v___x_1652_ = v___x_1649_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1646_);
v___x_1652_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
return v___x_1652_;
}
}
}
else
{
lean_object* v_a_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1663_; 
v_a_1656_ = lean_ctor_get(v___x_1647_, 0);
v_isSharedCheck_1663_ = !lean_is_exclusive(v___x_1647_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1658_ = v___x_1647_;
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_a_1656_);
lean_dec(v___x_1647_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1661_; 
if (v_isShared_1659_ == 0)
{
v___x_1661_ = v___x_1658_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_a_1656_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureBinaryParserAlias___boxed(lean_object* v_aliasName_1664_, lean_object* v_a_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l_Lean_Parser_ensureBinaryParserAlias(v_aliasName_1664_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureConstantParserAlias(lean_object* v_aliasName_1667_){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1669_ = l_Lean_Parser_parserAliasesRef;
v___x_1670_ = lean_box(0);
v___x_1671_ = l_Lean_Parser_getConstAlias___redArg(v___x_1669_, v_aliasName_1667_);
if (lean_ptr_tag(v___x_1671_) == 0)
{
lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1678_; 
v_isSharedCheck_1678_ = !lean_is_exclusive(v___x_1671_);
if (v_isSharedCheck_1678_ == 0)
{
lean_object* v_unused_1679_; 
v_unused_1679_ = lean_ctor_get(v___x_1671_, 0);
lean_dec(v_unused_1679_);
v___x_1673_ = v___x_1671_;
v_isShared_1674_ = v_isSharedCheck_1678_;
goto v_resetjp_1672_;
}
else
{
lean_dec(v___x_1671_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1678_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1676_; 
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 0, v___x_1670_);
v___x_1676_ = v___x_1673_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v___x_1670_);
v___x_1676_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
return v___x_1676_;
}
}
}
else
{
lean_object* v_a_1680_; lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1687_; 
v_a_1680_ = lean_ctor_get(v___x_1671_, 0);
v_isSharedCheck_1687_ = !lean_is_exclusive(v___x_1671_);
if (v_isSharedCheck_1687_ == 0)
{
v___x_1682_ = v___x_1671_;
v_isShared_1683_ = v_isSharedCheck_1687_;
goto v_resetjp_1681_;
}
else
{
lean_inc(v_a_1680_);
lean_dec(v___x_1671_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1687_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v___x_1685_; 
if (v_isShared_1683_ == 0)
{
v___x_1685_ = v___x_1682_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v_a_1680_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
return v___x_1685_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ensureConstantParserAlias___boxed(lean_object* v_aliasName_1688_, lean_object* v_a_1689_){
_start:
{
lean_object* v_res_1690_; 
v_res_1690_ = l_Lean_Parser_ensureConstantParserAlias(v_aliasName_1688_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantUnsafe(lean_object* v_env_1699_, lean_object* v_opts_1700_, lean_object* v_constName_1701_, lean_object* v_compileParserDescr_1702_){
_start:
{
uint8_t v___x_1711_; lean_object* v___x_1712_; 
v___x_1711_ = 0;
v___x_1712_ = l_Lean_Environment_find_x3f(v_env_1699_, v_constName_1701_, v___x_1711_);
if (!lean_is_scalar(v___x_1712_))
{
lean_object* v_val_1720_; lean_object* v___x_1721_; 
v_val_1720_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_val_1720_);
lean_dec_ref_known(v___x_1712_, 1);
v___x_1721_ = l_Lean_ConstantInfo_type(v_val_1720_);
lean_dec(v_val_1720_);
if (lean_ptr_tag(v___x_1721_) == 4)
{
lean_object* v_declName_1722_; 
v_declName_1722_ = lean_ctor_get(v___x_1721_, 0);
lean_inc(v_declName_1722_);
lean_dec_ref_known(v___x_1721_, 2);
if (lean_obj_tag(v_declName_1722_) == 1)
{
lean_object* v_pre_1723_; 
v_pre_1723_ = lean_ctor_get(v_declName_1722_, 0);
lean_inc(v_pre_1723_);
if (lean_obj_tag(v_pre_1723_) == 1)
{
lean_object* v_pre_1724_; 
v_pre_1724_ = lean_ctor_get(v_pre_1723_, 0);
switch(lean_obj_tag(v_pre_1724_))
{
case 1:
{
lean_object* v_pre_1725_; 
lean_inc_ref(v_pre_1724_);
lean_dec_ref(v_compileParserDescr_1702_);
v_pre_1725_ = lean_ctor_get(v_pre_1724_, 0);
if (lean_obj_tag(v_pre_1725_) == 0)
{
lean_object* v_str_1726_; lean_object* v_str_1727_; lean_object* v_str_1728_; lean_object* v___x_1729_; uint8_t v___x_1730_; 
v_str_1726_ = lean_ctor_get(v_declName_1722_, 1);
lean_inc_ref(v_str_1726_);
lean_dec_ref_known(v_declName_1722_, 2);
v_str_1727_ = lean_ctor_get(v_pre_1723_, 1);
lean_inc_ref(v_str_1727_);
lean_dec_ref_known(v_pre_1723_, 2);
v_str_1728_ = lean_ctor_get(v_pre_1724_, 1);
lean_inc_ref(v_str_1728_);
lean_dec_ref_known(v_pre_1724_, 2);
v___x_1729_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_1730_ = lean_string_dec_eq(v_str_1728_, v___x_1729_);
lean_dec_ref(v_str_1728_);
if (v___x_1730_ == 0)
{
lean_dec_ref(v_str_1727_);
lean_dec_ref(v_str_1726_);
goto v___jp_1703_;
}
else
{
lean_object* v___x_1731_; uint8_t v___x_1732_; 
v___x_1731_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__4));
v___x_1732_ = lean_string_dec_eq(v_str_1727_, v___x_1731_);
lean_dec_ref(v_str_1727_);
if (v___x_1732_ == 0)
{
lean_dec_ref(v_str_1726_);
goto v___jp_1703_;
}
else
{
lean_object* v___x_1733_; uint8_t v___x_1734_; 
v___x_1733_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__5));
v___x_1734_ = lean_string_dec_eq(v_str_1726_, v___x_1733_);
if (v___x_1734_ == 0)
{
uint8_t v___x_1735_; 
v___x_1735_ = lean_string_dec_eq(v_str_1726_, v___x_1731_);
lean_dec_ref(v_str_1726_);
if (v___x_1735_ == 0)
{
goto v___jp_1703_;
}
else
{
lean_object* v___x_1736_; 
v___x_1736_ = l_Lean_Environment_evalConst___redArg(v_env_1699_, v_opts_1700_, v_constName_1701_, v___x_1735_);
lean_dec(v_constName_1701_);
if (lean_ptr_tag(v___x_1736_) == 0)
{
lean_object* v_a_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1744_; 
v_a_1737_ = lean_ctor_get(v___x_1736_, 0);
v_isSharedCheck_1744_ = !lean_is_exclusive(v___x_1736_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1739_ = v___x_1736_;
v_isShared_1740_ = v_isSharedCheck_1744_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_a_1737_);
lean_dec(v___x_1736_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1744_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v___x_1742_; 
if (v_isShared_1740_ == 0)
{
v___x_1742_ = v___x_1739_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v_a_1737_);
v___x_1742_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
return v___x_1742_;
}
}
}
else
{
lean_object* v_a_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1754_; 
v_a_1745_ = lean_ctor_get(v___x_1736_, 0);
v_isSharedCheck_1754_ = !lean_is_exclusive(v___x_1736_);
if (v_isSharedCheck_1754_ == 0)
{
v___x_1747_ = v___x_1736_;
v_isShared_1748_ = v_isSharedCheck_1754_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_a_1745_);
lean_dec(v___x_1736_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1754_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1752_; 
v___x_1749_ = lean_box(v___x_1735_);
v___x_1750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1750_, 0, v___x_1749_);
lean_ctor_set(v___x_1750_, 1, v_a_1745_);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1750_);
v___x_1752_ = v___x_1747_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v___x_1750_);
v___x_1752_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
return v___x_1752_;
}
}
}
}
}
else
{
lean_object* v___x_1755_; 
lean_dec_ref(v_str_1726_);
v___x_1755_ = l_Lean_Environment_evalConst___redArg(v_env_1699_, v_opts_1700_, v_constName_1701_, v___x_1734_);
lean_dec(v_constName_1701_);
if (lean_ptr_tag(v___x_1755_) == 0)
{
lean_object* v_a_1756_; lean_object* v___x_1758_; uint8_t v_isShared_1759_; uint8_t v_isSharedCheck_1763_; 
v_a_1756_ = lean_ctor_get(v___x_1755_, 0);
v_isSharedCheck_1763_ = !lean_is_exclusive(v___x_1755_);
if (v_isSharedCheck_1763_ == 0)
{
v___x_1758_ = v___x_1755_;
v_isShared_1759_ = v_isSharedCheck_1763_;
goto v_resetjp_1757_;
}
else
{
lean_inc(v_a_1756_);
lean_dec(v___x_1755_);
v___x_1758_ = lean_box(0);
v_isShared_1759_ = v_isSharedCheck_1763_;
goto v_resetjp_1757_;
}
v_resetjp_1757_:
{
lean_object* v___x_1761_; 
if (v_isShared_1759_ == 0)
{
v___x_1761_ = v___x_1758_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v_a_1756_);
v___x_1761_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
return v___x_1761_;
}
}
}
else
{
lean_object* v_a_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1773_; 
v_a_1764_ = lean_ctor_get(v___x_1755_, 0);
v_isSharedCheck_1773_ = !lean_is_exclusive(v___x_1755_);
if (v_isSharedCheck_1773_ == 0)
{
v___x_1766_ = v___x_1755_;
v_isShared_1767_ = v_isSharedCheck_1773_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_a_1764_);
lean_dec(v___x_1755_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1773_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1771_; 
v___x_1768_ = lean_box(v___x_1711_);
v___x_1769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1768_);
lean_ctor_set(v___x_1769_, 1, v_a_1764_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 0, v___x_1769_);
v___x_1771_ = v___x_1766_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v___x_1769_);
v___x_1771_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
return v___x_1771_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1724_, 2);
lean_dec_ref_known(v_pre_1723_, 2);
lean_dec_ref_known(v_declName_1722_, 2);
goto v___jp_1703_;
}
}
case 0:
{
lean_object* v_str_1774_; lean_object* v_str_1775_; lean_object* v___x_1776_; uint8_t v___x_1777_; 
v_str_1774_ = lean_ctor_get(v_declName_1722_, 1);
lean_inc_ref(v_str_1774_);
lean_dec_ref_known(v_declName_1722_, 2);
v_str_1775_ = lean_ctor_get(v_pre_1723_, 1);
lean_inc_ref(v_str_1775_);
lean_dec_ref_known(v_pre_1723_, 2);
v___x_1776_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_1777_ = lean_string_dec_eq(v_str_1775_, v___x_1776_);
lean_dec_ref(v_str_1775_);
if (v___x_1777_ == 0)
{
lean_dec_ref(v_str_1774_);
lean_dec_ref(v_compileParserDescr_1702_);
goto v___jp_1703_;
}
else
{
lean_object* v___x_1778_; uint8_t v___x_1779_; 
v___x_1778_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__6));
v___x_1779_ = lean_string_dec_eq(v_str_1774_, v___x_1778_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__7));
v___x_1781_ = lean_string_dec_eq(v_str_1774_, v___x_1780_);
lean_dec_ref(v_str_1774_);
if (v___x_1781_ == 0)
{
lean_dec_ref(v_compileParserDescr_1702_);
goto v___jp_1703_;
}
else
{
lean_object* v___x_1782_; 
v___x_1782_ = l_Lean_Environment_evalConst___redArg(v_env_1699_, v_opts_1700_, v_constName_1701_, v___x_1781_);
lean_dec(v_constName_1701_);
if (lean_ptr_tag(v___x_1782_) == 0)
{
lean_object* v_a_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1790_; 
lean_dec_ref(v_compileParserDescr_1702_);
v_a_1783_ = lean_ctor_get(v___x_1782_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1785_ = v___x_1782_;
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_a_1783_);
lean_dec(v___x_1782_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v___x_1788_; 
if (v_isShared_1786_ == 0)
{
v___x_1788_ = v___x_1785_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_a_1783_);
v___x_1788_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
return v___x_1788_;
}
}
}
else
{
lean_object* v_a_1791_; lean_object* v___x_1792_; 
v_a_1791_ = lean_ctor_get(v___x_1782_, 0);
lean_inc(v_a_1791_);
lean_dec_ref_known(v___x_1782_, 1);
v___x_1792_ = lean_apply_1(v_compileParserDescr_1702_, v_a_1791_);
if (lean_ptr_tag(v___x_1792_) == 0)
{
lean_object* v_a_1793_; lean_object* v___x_1795_; uint8_t v_isShared_1796_; uint8_t v_isSharedCheck_1800_; 
v_a_1793_ = lean_ctor_get(v___x_1792_, 0);
v_isSharedCheck_1800_ = !lean_is_exclusive(v___x_1792_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1795_ = v___x_1792_;
v_isShared_1796_ = v_isSharedCheck_1800_;
goto v_resetjp_1794_;
}
else
{
lean_inc(v_a_1793_);
lean_dec(v___x_1792_);
v___x_1795_ = lean_box(0);
v_isShared_1796_ = v_isSharedCheck_1800_;
goto v_resetjp_1794_;
}
v_resetjp_1794_:
{
lean_object* v___x_1798_; 
if (v_isShared_1796_ == 0)
{
v___x_1798_ = v___x_1795_;
goto v_reusejp_1797_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v_a_1793_);
v___x_1798_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1797_;
}
v_reusejp_1797_:
{
return v___x_1798_;
}
}
}
else
{
lean_object* v_a_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1810_; 
v_a_1801_ = lean_ctor_get(v___x_1792_, 0);
v_isSharedCheck_1810_ = !lean_is_exclusive(v___x_1792_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1803_ = v___x_1792_;
v_isShared_1804_ = v_isSharedCheck_1810_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_a_1801_);
lean_dec(v___x_1792_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1810_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1808_; 
v___x_1805_ = lean_box(v___x_1779_);
v___x_1806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1806_, 0, v___x_1805_);
lean_ctor_set(v___x_1806_, 1, v_a_1801_);
if (v_isShared_1804_ == 0)
{
lean_ctor_set(v___x_1803_, 0, v___x_1806_);
v___x_1808_ = v___x_1803_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v___x_1806_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
return v___x_1808_;
}
}
}
}
}
}
else
{
lean_object* v___x_1811_; 
lean_dec_ref(v_str_1774_);
v___x_1811_ = l_Lean_Environment_evalConst___redArg(v_env_1699_, v_opts_1700_, v_constName_1701_, v___x_1779_);
lean_dec(v_constName_1701_);
if (lean_ptr_tag(v___x_1811_) == 0)
{
lean_object* v_a_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1819_; 
lean_dec_ref(v_compileParserDescr_1702_);
v_a_1812_ = lean_ctor_get(v___x_1811_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1811_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1814_ = v___x_1811_;
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_a_1812_);
lean_dec(v___x_1811_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1817_; 
if (v_isShared_1815_ == 0)
{
v___x_1817_ = v___x_1814_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_a_1812_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
else
{
lean_object* v_a_1820_; lean_object* v___x_1821_; 
v_a_1820_ = lean_ctor_get(v___x_1811_, 0);
lean_inc(v_a_1820_);
lean_dec_ref_known(v___x_1811_, 1);
v___x_1821_ = lean_apply_1(v_compileParserDescr_1702_, v_a_1820_);
if (lean_ptr_tag(v___x_1821_) == 0)
{
lean_object* v_a_1822_; lean_object* v___x_1824_; uint8_t v_isShared_1825_; uint8_t v_isSharedCheck_1829_; 
v_a_1822_ = lean_ctor_get(v___x_1821_, 0);
v_isSharedCheck_1829_ = !lean_is_exclusive(v___x_1821_);
if (v_isSharedCheck_1829_ == 0)
{
v___x_1824_ = v___x_1821_;
v_isShared_1825_ = v_isSharedCheck_1829_;
goto v_resetjp_1823_;
}
else
{
lean_inc(v_a_1822_);
lean_dec(v___x_1821_);
v___x_1824_ = lean_box(0);
v_isShared_1825_ = v_isSharedCheck_1829_;
goto v_resetjp_1823_;
}
v_resetjp_1823_:
{
lean_object* v___x_1827_; 
if (v_isShared_1825_ == 0)
{
v___x_1827_ = v___x_1824_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v_a_1822_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
return v___x_1827_;
}
}
}
else
{
lean_object* v_a_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1839_; 
v_a_1830_ = lean_ctor_get(v___x_1821_, 0);
v_isSharedCheck_1839_ = !lean_is_exclusive(v___x_1821_);
if (v_isSharedCheck_1839_ == 0)
{
v___x_1832_ = v___x_1821_;
v_isShared_1833_ = v_isSharedCheck_1839_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_a_1830_);
lean_dec(v___x_1821_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1839_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1837_; 
v___x_1834_ = lean_box(v___x_1779_);
v___x_1835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1835_, 0, v___x_1834_);
lean_ctor_set(v___x_1835_, 1, v_a_1830_);
if (v_isShared_1833_ == 0)
{
lean_ctor_set(v___x_1832_, 0, v___x_1835_);
v___x_1837_ = v___x_1832_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1838_; 
v_reuseFailAlloc_1838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1838_, 0, v___x_1835_);
v___x_1837_ = v_reuseFailAlloc_1838_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
return v___x_1837_;
}
}
}
}
}
}
}
default: 
{
lean_dec_ref_known(v_pre_1723_, 2);
lean_dec_ref_known(v_declName_1722_, 2);
lean_dec_ref(v_compileParserDescr_1702_);
goto v___jp_1703_;
}
}
}
else
{
lean_dec(v_pre_1723_);
lean_dec_ref_known(v_declName_1722_, 2);
lean_dec_ref(v_compileParserDescr_1702_);
goto v___jp_1703_;
}
}
else
{
lean_dec(v_declName_1722_);
lean_dec_ref(v_compileParserDescr_1702_);
goto v___jp_1703_;
}
}
else
{
lean_dec_ref(v___x_1721_);
lean_dec_ref(v_compileParserDescr_1702_);
goto v___jp_1703_;
}
}
else
{
lean_object* v___x_1713_; uint8_t v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; 
lean_dec_ref(v_compileParserDescr_1702_);
v___x_1713_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__2));
v___x_1714_ = 1;
v___x_1715_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_constName_1701_, v___x_1714_);
v___x_1716_ = lean_string_append(v___x_1713_, v___x_1715_);
lean_dec_ref(v___x_1715_);
v___x_1717_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1));
v___x_1718_ = lean_string_append(v___x_1716_, v___x_1717_);
v___x_1719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1718_);
return v___x_1719_;
}
v___jp_1703_:
{
lean_object* v___x_1704_; uint8_t v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1704_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__0));
v___x_1705_ = 1;
v___x_1706_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_constName_1701_, v___x_1705_);
v___x_1707_ = lean_string_append(v___x_1704_, v___x_1706_);
lean_dec_ref(v___x_1706_);
v___x_1708_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__1));
v___x_1709_ = lean_string_append(v___x_1707_, v___x_1708_);
v___x_1710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
return v___x_1710_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantUnsafe___boxed(lean_object* v_env_1840_, lean_object* v_opts_1841_, lean_object* v_constName_1842_, lean_object* v_compileParserDescr_1843_){
_start:
{
lean_object* v_res_1844_; 
v_res_1844_ = l_Lean_Parser_mkParserOfConstantUnsafe(v_env_1840_, v_opts_1841_, v_constName_1842_, v_compileParserDescr_1843_);
lean_dec_ref(v_opts_1841_);
lean_dec_ref(v_env_1840_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(lean_object* v_env_1845_, lean_object* v_opts_1846_, lean_object* v_aliases_1847_, lean_object* v_categories_1848_, lean_object* v_a_1849_){
_start:
{
switch(lean_ptr_tag(v_a_1849_))
{
case 0:
{
lean_object* v_name_1850_; lean_object* v___x_1851_; 
lean_dec_ref(v_categories_1848_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
v_name_1850_ = lean_ctor_get(v_a_1849_, 0);
lean_inc(v_name_1850_);
lean_dec_ref_known(v_a_1849_, 1);
v___x_1851_ = l_Lean_Parser_AliasTable_getConst___redArg(v_aliases_1847_, v_name_1850_);
lean_dec(v_aliases_1847_);
return v___x_1851_;
}
case 1:
{
lean_object* v_name_1852_; lean_object* v_p_1853_; lean_object* v___x_1854_; 
v_name_1852_ = lean_ctor_get(v_a_1849_, 0);
lean_inc(v_name_1852_);
v_p_1853_ = lean_ctor_get(v_a_1849_, 1);
lean_inc_ref(v_p_1853_);
lean_dec_ref_known(v_a_1849_, 2);
v___x_1854_ = l_Lean_Parser_AliasTable_getUnary___redArg(v_aliases_1847_, v_name_1852_);
if (lean_ptr_tag(v___x_1854_) == 0)
{
lean_object* v_a_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1862_; 
lean_dec_ref(v_p_1853_);
lean_dec_ref(v_categories_1848_);
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
v_a_1855_ = lean_ctor_get(v___x_1854_, 0);
v_isSharedCheck_1862_ = !lean_is_exclusive(v___x_1854_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1857_ = v___x_1854_;
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_a_1855_);
lean_dec(v___x_1854_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
lean_object* v___x_1860_; 
if (v_isShared_1858_ == 0)
{
v___x_1860_ = v___x_1857_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v_a_1855_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
return v___x_1860_;
}
}
}
else
{
lean_object* v_a_1863_; lean_object* v___x_1864_; 
v_a_1863_ = lean_ctor_get(v___x_1854_, 0);
lean_inc(v_a_1863_);
lean_dec_ref_known(v___x_1854_, 1);
v___x_1864_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_p_1853_);
if (lean_ptr_tag(v___x_1864_) == 0)
{
lean_dec(v_a_1863_);
return v___x_1864_;
}
else
{
lean_object* v_a_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1873_; 
v_a_1865_ = lean_ctor_get(v___x_1864_, 0);
v_isSharedCheck_1873_ = !lean_is_exclusive(v___x_1864_);
if (v_isSharedCheck_1873_ == 0)
{
v___x_1867_ = v___x_1864_;
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_a_1865_);
lean_dec(v___x_1864_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1869_; lean_object* v___x_1871_; 
v___x_1869_ = lean_apply_1(v_a_1863_, v_a_1865_);
if (v_isShared_1868_ == 0)
{
lean_ctor_set(v___x_1867_, 0, v___x_1869_);
v___x_1871_ = v___x_1867_;
goto v_reusejp_1870_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v___x_1869_);
v___x_1871_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1870_;
}
v_reusejp_1870_:
{
return v___x_1871_;
}
}
}
}
}
case 2:
{
lean_object* v_name_1874_; lean_object* v_p_u2081_1875_; lean_object* v_p_u2082_1876_; lean_object* v___x_1877_; 
v_name_1874_ = lean_ctor_get(v_a_1849_, 0);
lean_inc(v_name_1874_);
v_p_u2081_1875_ = lean_ctor_get(v_a_1849_, 1);
lean_inc_ref(v_p_u2081_1875_);
v_p_u2082_1876_ = lean_ctor_get(v_a_1849_, 2);
lean_inc_ref(v_p_u2082_1876_);
lean_dec_ref_known(v_a_1849_, 3);
v___x_1877_ = l_Lean_Parser_AliasTable_getBinary___redArg(v_aliases_1847_, v_name_1874_);
if (lean_ptr_tag(v___x_1877_) == 0)
{
lean_object* v_a_1878_; lean_object* v___x_1880_; uint8_t v_isShared_1881_; uint8_t v_isSharedCheck_1885_; 
lean_dec_ref(v_p_u2082_1876_);
lean_dec_ref(v_p_u2081_1875_);
lean_dec_ref(v_categories_1848_);
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
v_a_1878_ = lean_ctor_get(v___x_1877_, 0);
v_isSharedCheck_1885_ = !lean_is_exclusive(v___x_1877_);
if (v_isSharedCheck_1885_ == 0)
{
v___x_1880_ = v___x_1877_;
v_isShared_1881_ = v_isSharedCheck_1885_;
goto v_resetjp_1879_;
}
else
{
lean_inc(v_a_1878_);
lean_dec(v___x_1877_);
v___x_1880_ = lean_box(0);
v_isShared_1881_ = v_isSharedCheck_1885_;
goto v_resetjp_1879_;
}
v_resetjp_1879_:
{
lean_object* v___x_1883_; 
if (v_isShared_1881_ == 0)
{
v___x_1883_ = v___x_1880_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v_a_1878_);
v___x_1883_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
return v___x_1883_;
}
}
}
else
{
lean_object* v_a_1886_; lean_object* v___x_1887_; 
v_a_1886_ = lean_ctor_get(v___x_1877_, 0);
lean_inc(v_a_1886_);
lean_dec_ref_known(v___x_1877_, 1);
lean_inc_ref(v_categories_1848_);
lean_inc(v_aliases_1847_);
lean_inc_ref(v_opts_1846_);
lean_inc_ref(v_env_1845_);
v___x_1887_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_p_u2081_1875_);
if (lean_ptr_tag(v___x_1887_) == 0)
{
lean_dec(v_a_1886_);
lean_dec_ref(v_p_u2082_1876_);
lean_dec_ref(v_categories_1848_);
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
return v___x_1887_;
}
else
{
lean_object* v_a_1888_; lean_object* v___x_1889_; 
v_a_1888_ = lean_ctor_get(v___x_1887_, 0);
lean_inc(v_a_1888_);
lean_dec_ref_known(v___x_1887_, 1);
v___x_1889_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_p_u2082_1876_);
if (lean_ptr_tag(v___x_1889_) == 0)
{
lean_dec(v_a_1888_);
lean_dec(v_a_1886_);
return v___x_1889_;
}
else
{
lean_object* v_a_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1898_; 
v_a_1890_ = lean_ctor_get(v___x_1889_, 0);
v_isSharedCheck_1898_ = !lean_is_exclusive(v___x_1889_);
if (v_isSharedCheck_1898_ == 0)
{
v___x_1892_ = v___x_1889_;
v_isShared_1893_ = v_isSharedCheck_1898_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_a_1890_);
lean_dec(v___x_1889_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1898_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1894_; lean_object* v___x_1896_; 
v___x_1894_ = lean_apply_2(v_a_1886_, v_a_1888_, v_a_1890_);
if (v_isShared_1893_ == 0)
{
lean_ctor_set(v___x_1892_, 0, v___x_1894_);
v___x_1896_ = v___x_1892_;
goto v_reusejp_1895_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v___x_1894_);
v___x_1896_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1895_;
}
v_reusejp_1895_:
{
return v___x_1896_;
}
}
}
}
}
}
case 3:
{
lean_object* v_kind_1899_; lean_object* v_prec_1900_; lean_object* v_p_1901_; lean_object* v___x_1902_; 
v_kind_1899_ = lean_ctor_get(v_a_1849_, 0);
lean_inc(v_kind_1899_);
v_prec_1900_ = lean_ctor_get(v_a_1849_, 1);
lean_inc(v_prec_1900_);
v_p_1901_ = lean_ctor_get(v_a_1849_, 2);
lean_inc_ref(v_p_1901_);
lean_dec_ref_known(v_a_1849_, 3);
v___x_1902_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_p_1901_);
if (lean_ptr_tag(v___x_1902_) == 0)
{
lean_dec(v_prec_1900_);
lean_dec(v_kind_1899_);
return v___x_1902_;
}
else
{
lean_object* v_a_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1911_; 
v_a_1903_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_1911_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1911_ == 0)
{
v___x_1905_ = v___x_1902_;
v_isShared_1906_ = v_isSharedCheck_1911_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_a_1903_);
lean_dec(v___x_1902_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_1911_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___x_1907_; lean_object* v___x_1909_; 
v___x_1907_ = l_Lean_Parser_leadingNode(v_kind_1899_, v_prec_1900_, v_a_1903_);
if (v_isShared_1906_ == 0)
{
lean_ctor_set(v___x_1905_, 0, v___x_1907_);
v___x_1909_ = v___x_1905_;
goto v_reusejp_1908_;
}
else
{
lean_object* v_reuseFailAlloc_1910_; 
v_reuseFailAlloc_1910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1910_, 0, v___x_1907_);
v___x_1909_ = v_reuseFailAlloc_1910_;
goto v_reusejp_1908_;
}
v_reusejp_1908_:
{
return v___x_1909_;
}
}
}
}
case 4:
{
lean_object* v_kind_1912_; lean_object* v_prec_1913_; lean_object* v_lhsPrec_1914_; lean_object* v_p_1915_; lean_object* v___x_1916_; 
v_kind_1912_ = lean_ctor_get(v_a_1849_, 0);
lean_inc(v_kind_1912_);
v_prec_1913_ = lean_ctor_get(v_a_1849_, 1);
lean_inc(v_prec_1913_);
v_lhsPrec_1914_ = lean_ctor_get(v_a_1849_, 2);
lean_inc(v_lhsPrec_1914_);
v_p_1915_ = lean_ctor_get(v_a_1849_, 3);
lean_inc_ref(v_p_1915_);
lean_dec_ref_known(v_a_1849_, 4);
v___x_1916_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_p_1915_);
if (lean_ptr_tag(v___x_1916_) == 0)
{
lean_dec(v_lhsPrec_1914_);
lean_dec(v_prec_1913_);
lean_dec(v_kind_1912_);
return v___x_1916_;
}
else
{
lean_object* v_a_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1925_; 
v_a_1917_ = lean_ctor_get(v___x_1916_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1916_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1919_ = v___x_1916_;
v_isShared_1920_ = v_isSharedCheck_1925_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_a_1917_);
lean_dec(v___x_1916_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1925_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1921_ = l_Lean_Parser_trailingNode(v_kind_1912_, v_prec_1913_, v_lhsPrec_1914_, v_a_1917_);
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 0, v___x_1921_);
v___x_1923_ = v___x_1919_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
}
case 5:
{
lean_object* v_val_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1934_; 
lean_dec_ref(v_categories_1848_);
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
v_val_1926_ = lean_ctor_get(v_a_1849_, 0);
v_isSharedCheck_1934_ = !lean_is_exclusive(v_a_1849_);
if (v_isSharedCheck_1934_ == 0)
{
v___x_1928_ = v_a_1849_;
v_isShared_1929_ = v_isSharedCheck_1934_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_val_1926_);
lean_dec(v_a_1849_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1934_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v___x_1930_; lean_object* v___x_1932_; 
v___x_1930_ = l_Lean_Parser_symbol(v_val_1926_);
if (v_isShared_1929_ == 0)
{
lean_ctor_set_tag(v___x_1928_, 1);
lean_ctor_set(v___x_1928_, 0, v___x_1930_);
v___x_1932_ = v___x_1928_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v___x_1930_);
v___x_1932_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
return v___x_1932_;
}
}
}
case 6:
{
lean_object* v_val_1935_; uint8_t v_includeIdent_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
lean_dec_ref(v_categories_1848_);
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
v_val_1935_ = lean_ctor_get(v_a_1849_, 0);
lean_inc_ref(v_val_1935_);
v_includeIdent_1936_ = lean_ctor_get_uint8(v_a_1849_, sizeof(void*)*1);
lean_dec_ref_known(v_a_1849_, 1);
v___x_1937_ = l_Lean_Parser_nonReservedSymbol(v_val_1935_, v_includeIdent_1936_);
v___x_1938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1937_);
return v___x_1938_;
}
case 7:
{
lean_object* v_catName_1939_; lean_object* v_rbp_1940_; lean_object* v___x_1941_; 
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
v_catName_1939_ = lean_ctor_get(v_a_1849_, 0);
lean_inc(v_catName_1939_);
v_rbp_1940_ = lean_ctor_get(v_a_1849_, 1);
lean_inc(v_rbp_1940_);
lean_dec_ref_known(v_a_1849_, 2);
v___x_1941_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_1848_, v_catName_1939_);
lean_dec_ref(v_categories_1848_);
if (!lean_is_scalar(v___x_1941_))
{
lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1950_; 
v_isSharedCheck_1950_ = !lean_is_exclusive(v___x_1941_);
if (v_isSharedCheck_1950_ == 0)
{
lean_object* v_unused_1951_; 
v_unused_1951_ = lean_ctor_get(v___x_1941_, 0);
lean_dec(v_unused_1951_);
v___x_1944_ = v___x_1941_;
v_isShared_1945_ = v_isSharedCheck_1950_;
goto v_resetjp_1943_;
}
else
{
lean_dec(v___x_1941_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1950_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
lean_object* v___x_1946_; lean_object* v___x_1948_; 
v___x_1946_ = l_Lean_Parser_categoryParser(v_catName_1939_, v_rbp_1940_);
if (v_isShared_1945_ == 0)
{
lean_ctor_set(v___x_1944_, 0, v___x_1946_);
v___x_1948_ = v___x_1944_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v___x_1946_);
v___x_1948_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
return v___x_1948_;
}
}
}
else
{
lean_object* v___x_1942_; 
lean_dec(v_rbp_1940_);
v___x_1942_ = l_Lean_Parser_throwUnknownParserCategory___redArg(v_catName_1939_);
return v___x_1942_;
}
}
case 8:
{
lean_object* v_declName_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; 
v_declName_1952_ = lean_ctor_get(v_a_1849_, 0);
lean_inc(v_declName_1952_);
lean_dec_ref_known(v_a_1849_, 1);
lean_inc_ref(v_opts_1846_);
lean_inc_ref(v_env_1845_);
v___x_1953_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit), 5, 4);
lean_closure_set(v___x_1953_, 0, v_env_1845_);
lean_closure_set(v___x_1953_, 1, v_opts_1846_);
lean_closure_set(v___x_1953_, 2, v_aliases_1847_);
lean_closure_set(v___x_1953_, 3, v_categories_1848_);
v___x_1954_ = l_Lean_Parser_mkParserOfConstantUnsafe(v_env_1845_, v_opts_1846_, v_declName_1952_, v___x_1953_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
if (lean_ptr_tag(v___x_1954_) == 0)
{
lean_object* v_a_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1962_; 
v_a_1955_ = lean_ctor_get(v___x_1954_, 0);
v_isSharedCheck_1962_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_1962_ == 0)
{
v___x_1957_ = v___x_1954_;
v_isShared_1958_ = v_isSharedCheck_1962_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_a_1955_);
lean_dec(v___x_1954_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1962_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___x_1960_; 
if (v_isShared_1958_ == 0)
{
v___x_1960_ = v___x_1957_;
goto v_reusejp_1959_;
}
else
{
lean_object* v_reuseFailAlloc_1961_; 
v_reuseFailAlloc_1961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1961_, 0, v_a_1955_);
v___x_1960_ = v_reuseFailAlloc_1961_;
goto v_reusejp_1959_;
}
v_reusejp_1959_:
{
return v___x_1960_;
}
}
}
else
{
lean_object* v_a_1963_; lean_object* v___x_1965_; uint8_t v_isShared_1966_; uint8_t v_isSharedCheck_1971_; 
v_a_1963_ = lean_ctor_get(v___x_1954_, 0);
v_isSharedCheck_1971_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1965_ = v___x_1954_;
v_isShared_1966_ = v_isSharedCheck_1971_;
goto v_resetjp_1964_;
}
else
{
lean_inc(v_a_1963_);
lean_dec(v___x_1954_);
v___x_1965_ = lean_box(0);
v_isShared_1966_ = v_isSharedCheck_1971_;
goto v_resetjp_1964_;
}
v_resetjp_1964_:
{
lean_object* v_snd_1967_; lean_object* v___x_1969_; 
v_snd_1967_ = lean_ctor_get(v_a_1963_, 1);
lean_inc(v_snd_1967_);
lean_dec(v_a_1963_);
if (v_isShared_1966_ == 0)
{
lean_ctor_set(v___x_1965_, 0, v_snd_1967_);
v___x_1969_ = v___x_1965_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v_snd_1967_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
}
case 9:
{
lean_object* v_name_1972_; lean_object* v_kind_1973_; lean_object* v_p_1974_; lean_object* v___x_1975_; 
v_name_1972_ = lean_ctor_get(v_a_1849_, 0);
lean_inc_ref(v_name_1972_);
v_kind_1973_ = lean_ctor_get(v_a_1849_, 1);
lean_inc(v_kind_1973_);
v_p_1974_ = lean_ctor_get(v_a_1849_, 2);
lean_inc_ref(v_p_1974_);
lean_dec_ref_known(v_a_1849_, 3);
v___x_1975_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_p_1974_);
if (lean_ptr_tag(v___x_1975_) == 0)
{
lean_dec(v_kind_1973_);
lean_dec_ref(v_name_1972_);
return v___x_1975_;
}
else
{
lean_object* v_a_1976_; lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_1986_; 
v_a_1976_ = lean_ctor_get(v___x_1975_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1975_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1978_ = v___x_1975_;
v_isShared_1979_ = v_isSharedCheck_1986_;
goto v_resetjp_1977_;
}
else
{
lean_inc(v_a_1976_);
lean_dec(v___x_1975_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_1986_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
uint8_t v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1984_; 
v___x_1980_ = 1;
lean_inc(v_kind_1973_);
v___x_1981_ = l_Lean_Parser_nodeWithAntiquot(v_name_1972_, v_kind_1973_, v_a_1976_, v___x_1980_);
v___x_1982_ = l_Lean_Parser_withCache(v_kind_1973_, v___x_1981_);
if (v_isShared_1979_ == 0)
{
lean_ctor_set(v___x_1978_, 0, v___x_1982_);
v___x_1984_ = v___x_1978_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v___x_1982_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
return v___x_1984_;
}
}
}
}
case 10:
{
lean_object* v_p_1987_; lean_object* v_sep_1988_; lean_object* v_psep_1989_; uint8_t v_allowTrailingSep_1990_; lean_object* v___x_1991_; 
v_p_1987_ = lean_ctor_get(v_a_1849_, 0);
lean_inc_ref(v_p_1987_);
v_sep_1988_ = lean_ctor_get(v_a_1849_, 1);
lean_inc_ref(v_sep_1988_);
v_psep_1989_ = lean_ctor_get(v_a_1849_, 2);
lean_inc_ref(v_psep_1989_);
v_allowTrailingSep_1990_ = lean_ctor_get_uint8(v_a_1849_, sizeof(void*)*3);
lean_dec_ref_known(v_a_1849_, 3);
lean_inc_ref(v_categories_1848_);
lean_inc(v_aliases_1847_);
lean_inc_ref(v_opts_1846_);
lean_inc_ref(v_env_1845_);
v___x_1991_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_p_1987_);
if (lean_ptr_tag(v___x_1991_) == 0)
{
lean_dec_ref(v_psep_1989_);
lean_dec_ref(v_sep_1988_);
lean_dec_ref(v_categories_1848_);
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
return v___x_1991_;
}
else
{
lean_object* v_a_1992_; lean_object* v___x_1993_; 
v_a_1992_ = lean_ctor_get(v___x_1991_, 0);
lean_inc(v_a_1992_);
lean_dec_ref_known(v___x_1991_, 1);
v___x_1993_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_psep_1989_);
if (lean_ptr_tag(v___x_1993_) == 0)
{
lean_dec(v_a_1992_);
lean_dec_ref(v_sep_1988_);
return v___x_1993_;
}
else
{
lean_object* v_a_1994_; lean_object* v___x_1996_; uint8_t v_isShared_1997_; uint8_t v_isSharedCheck_2002_; 
v_a_1994_ = lean_ctor_get(v___x_1993_, 0);
v_isSharedCheck_2002_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2002_ == 0)
{
v___x_1996_ = v___x_1993_;
v_isShared_1997_ = v_isSharedCheck_2002_;
goto v_resetjp_1995_;
}
else
{
lean_inc(v_a_1994_);
lean_dec(v___x_1993_);
v___x_1996_ = lean_box(0);
v_isShared_1997_ = v_isSharedCheck_2002_;
goto v_resetjp_1995_;
}
v_resetjp_1995_:
{
lean_object* v___x_1998_; lean_object* v___x_2000_; 
v___x_1998_ = l_Lean_Parser_sepBy(v_a_1992_, v_sep_1988_, v_a_1994_, v_allowTrailingSep_1990_);
if (v_isShared_1997_ == 0)
{
lean_ctor_set(v___x_1996_, 0, v___x_1998_);
v___x_2000_ = v___x_1996_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v___x_1998_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
}
}
}
case 11:
{
lean_object* v_p_2003_; lean_object* v_sep_2004_; lean_object* v_psep_2005_; uint8_t v_allowTrailingSep_2006_; lean_object* v___x_2007_; 
v_p_2003_ = lean_ctor_get(v_a_1849_, 0);
lean_inc_ref(v_p_2003_);
v_sep_2004_ = lean_ctor_get(v_a_1849_, 1);
lean_inc_ref(v_sep_2004_);
v_psep_2005_ = lean_ctor_get(v_a_1849_, 2);
lean_inc_ref(v_psep_2005_);
v_allowTrailingSep_2006_ = lean_ctor_get_uint8(v_a_1849_, sizeof(void*)*3);
lean_dec_ref_known(v_a_1849_, 3);
lean_inc_ref(v_categories_1848_);
lean_inc(v_aliases_1847_);
lean_inc_ref(v_opts_1846_);
lean_inc_ref(v_env_1845_);
v___x_2007_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_p_2003_);
if (lean_ptr_tag(v___x_2007_) == 0)
{
lean_dec_ref(v_psep_2005_);
lean_dec_ref(v_sep_2004_);
lean_dec_ref(v_categories_1848_);
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
return v___x_2007_;
}
else
{
lean_object* v_a_2008_; lean_object* v___x_2009_; 
v_a_2008_ = lean_ctor_get(v___x_2007_, 0);
lean_inc(v_a_2008_);
lean_dec_ref_known(v___x_2007_, 1);
v___x_2009_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_1845_, v_opts_1846_, v_aliases_1847_, v_categories_1848_, v_psep_2005_);
if (lean_ptr_tag(v___x_2009_) == 0)
{
lean_dec(v_a_2008_);
lean_dec_ref(v_sep_2004_);
return v___x_2009_;
}
else
{
lean_object* v_a_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2018_; 
v_a_2010_ = lean_ctor_get(v___x_2009_, 0);
v_isSharedCheck_2018_ = !lean_is_exclusive(v___x_2009_);
if (v_isSharedCheck_2018_ == 0)
{
v___x_2012_ = v___x_2009_;
v_isShared_2013_ = v_isSharedCheck_2018_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_a_2010_);
lean_dec(v___x_2009_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2018_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v___x_2014_; lean_object* v___x_2016_; 
v___x_2014_ = l_Lean_Parser_sepBy1(v_a_2008_, v_sep_2004_, v_a_2010_, v_allowTrailingSep_2006_);
if (v_isShared_2013_ == 0)
{
lean_ctor_set(v___x_2012_, 0, v___x_2014_);
v___x_2016_ = v___x_2012_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v___x_2014_);
v___x_2016_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
return v___x_2016_;
}
}
}
}
}
case 12:
{
lean_object* v_val_2019_; lean_object* v_asciiVal_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
lean_dec_ref(v_categories_1848_);
lean_dec(v_aliases_1847_);
lean_dec_ref(v_opts_1846_);
lean_dec_ref(v_env_1845_);
v_val_2019_ = lean_ctor_get(v_a_1849_, 0);
lean_inc_ref(v_val_2019_);
v_asciiVal_2020_ = lean_ctor_get(v_a_1849_, 1);
lean_inc_ref(v_asciiVal_2020_);
lean_dec_ref_known(v_a_1849_, 2);
v___x_2021_ = l_Lean_Parser_unicodeSymbol___redArg(v_val_2019_, v_asciiVal_2020_);
v___x_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2022_, 0, v___x_2021_);
return v___x_2022_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescrCore(lean_object* v_env_2023_, lean_object* v_opts_2024_, lean_object* v_aliases_2025_, lean_object* v_categories_2026_, lean_object* v_d_2027_){
_start:
{
lean_object* v___x_2028_; 
v___x_2028_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_2023_, v_opts_2024_, v_aliases_2025_, v_categories_2026_, v_d_2027_);
return v___x_2028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescr(lean_object* v_categories_2029_, lean_object* v_d_2030_, lean_object* v_a_2031_){
_start:
{
lean_object* v_env_2033_; lean_object* v_opts_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
v_env_2033_ = lean_ctor_get(v_a_2031_, 0);
v_opts_2034_ = lean_ctor_get(v_a_2031_, 1);
v___x_2035_ = l_Lean_Parser_parserAliasesRef;
v___x_2036_ = lean_st_ref_get(v___x_2035_);
lean_inc_ref(v_opts_2034_);
lean_inc_ref(v_env_2033_);
v___x_2037_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_2033_, v_opts_2034_, v___x_2036_, v_categories_2029_, v_d_2030_);
v___x_2038_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_2037_);
return v___x_2038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_compileParserDescr___boxed(lean_object* v_categories_2039_, lean_object* v_d_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_){
_start:
{
lean_object* v_res_2043_; 
v_res_2043_ = l_Lean_Parser_compileParserDescr(v_categories_2039_, v_d_2040_, v_a_2041_);
lean_dec_ref(v_a_2041_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantCore___lam__0(lean_object* v_env_2044_, lean_object* v_opts_2045_, lean_object* v_aliases_2046_, lean_object* v_categories_2047_, lean_object* v___y_2048_){
_start:
{
lean_object* v___x_2049_; 
v___x_2049_ = l___private_Lean_Parser_Extension_0__Lean_Parser_compileParserDescrCore_visit(v_env_2044_, v_opts_2045_, v_aliases_2046_, v_categories_2047_, v___y_2048_);
return v___x_2049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstantCore(lean_object* v_env_2050_, lean_object* v_opts_2051_, lean_object* v_aliases_2052_, lean_object* v_categories_2053_, lean_object* v_constName_2054_){
_start:
{
lean_object* v___f_2055_; lean_object* v___x_2056_; 
lean_inc_ref(v_opts_2051_);
lean_inc_ref(v_env_2050_);
v___f_2055_ = lean_alloc_closure((void*)(l_Lean_Parser_mkParserOfConstantCore___lam__0), 5, 4);
lean_closure_set(v___f_2055_, 0, v_env_2050_);
lean_closure_set(v___f_2055_, 1, v_opts_2051_);
lean_closure_set(v___f_2055_, 2, v_aliases_2052_);
lean_closure_set(v___f_2055_, 3, v_categories_2053_);
v___x_2056_ = l_Lean_Parser_mkParserOfConstantUnsafe(v_env_2050_, v_opts_2051_, v_constName_2054_, v___f_2055_);
lean_dec_ref(v_opts_2051_);
lean_dec_ref(v_env_2050_);
return v___x_2056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstant(lean_object* v_categories_2057_, lean_object* v_constName_2058_, lean_object* v_a_2059_){
_start:
{
lean_object* v_env_2061_; lean_object* v_opts_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; 
v_env_2061_ = lean_ctor_get(v_a_2059_, 0);
v_opts_2062_ = lean_ctor_get(v_a_2059_, 1);
v___x_2063_ = l_Lean_Parser_parserAliasesRef;
v___x_2064_ = lean_st_ref_get(v___x_2063_);
lean_inc_ref(v_opts_2062_);
lean_inc_ref(v_env_2061_);
v___x_2065_ = l_Lean_Parser_mkParserOfConstantCore(v_env_2061_, v_opts_2062_, v___x_2064_, v_categories_2057_, v_constName_2058_);
v___x_2066_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_2065_);
return v___x_2066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserOfConstant___boxed(lean_object* v_categories_2067_, lean_object* v_constName_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_){
_start:
{
lean_object* v_res_2071_; 
v_res_2071_ = l_Lean_Parser_mkParserOfConstant(v_categories_2067_, v_constName_2068_, v_a_2069_);
lean_dec_ref(v_a_2069_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2073_ = lean_box(0);
v___x_2074_ = lean_st_mk_ref(v___x_2073_);
v___x_2075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
return v___x_2075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2____boxed(lean_object* v_a_2076_){
_start:
{
lean_object* v_res_2077_; 
v_res_2077_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2_();
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserAttributeHook(lean_object* v_hook_2078_){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; 
v___x_2080_ = l_Lean_Parser_parserAttributeHooks;
v___x_2081_ = lean_st_ref_take(v___x_2080_);
v___x_2082_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2082_, 0, v_hook_2078_);
lean_ctor_set(v___x_2082_, 1, v___x_2081_);
v___x_2083_ = lean_st_ref_put(v___x_2080_, v___x_2082_);
v___x_2084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2083_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserAttributeHook___boxed(lean_object* v_hook_2085_, lean_object* v_a_2086_){
_start:
{
lean_object* v_res_2087_; 
v_res_2087_ = l_Lean_Parser_registerParserAttributeHook(v_hook_2085_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0(lean_object* v_catName_2088_, lean_object* v_declName_2089_, uint8_t v_builtin_2090_, lean_object* v_as_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_){
_start:
{
if (!lean_is_scalar(v_as_2091_))
{
lean_object* v_head_2097_; lean_object* v_tail_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
v_head_2097_ = lean_ctor_get(v_as_2091_, 0);
lean_inc(v_head_2097_);
v_tail_2098_ = lean_ctor_get(v_as_2091_, 1);
lean_inc(v_tail_2098_);
lean_dec_ref_known(v_as_2091_, 2);
v___x_2099_ = lean_box(v_builtin_2090_);
lean_inc(v___y_2093_);
lean_inc_ref(v___y_2092_);
lean_inc(v_declName_2089_);
lean_inc(v_catName_2088_);
v___x_2100_ = lean_apply_6(v_head_2097_, v_catName_2088_, v_declName_2089_, v___x_2099_, v___y_2092_, v___y_2093_, lean_box(0));
if (lean_ptr_tag(v___x_2100_) == 0)
{
lean_dec_ref_known(v___x_2100_, 1);
v_as_2091_ = v_tail_2098_;
goto _start;
}
else
{
lean_dec(v_tail_2098_);
lean_dec(v_declName_2089_);
lean_dec(v_catName_2088_);
return v___x_2100_;
}
}
else
{
lean_object* v___x_2095_; lean_object* v___x_2096_; 
lean_dec(v_declName_2089_);
lean_dec(v_catName_2088_);
v___x_2095_ = lean_box(0);
v___x_2096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2096_, 0, v___x_2095_);
return v___x_2096_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0___boxed(lean_object* v_catName_2102_, lean_object* v_declName_2103_, lean_object* v_builtin_2104_, lean_object* v_as_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_){
_start:
{
uint8_t v_builtin_boxed_2109_; lean_object* v_res_2110_; 
v_builtin_boxed_2109_ = lean_unbox(v_builtin_2104_);
v_res_2110_ = l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0(v_catName_2102_, v_declName_2103_, v_builtin_boxed_2109_, v_as_2105_, v___y_2106_, v___y_2107_);
lean_dec(v___y_2107_);
lean_dec_ref(v___y_2106_);
return v_res_2110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_runParserAttributeHooks(lean_object* v_catName_2111_, lean_object* v_declName_2112_, uint8_t v_builtin_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_){
_start:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; 
v___x_2117_ = l_Lean_Parser_parserAttributeHooks;
v___x_2118_ = lean_st_ref_get(v___x_2117_);
v___x_2119_ = l_List_forM___at___00Lean_Parser_runParserAttributeHooks_spec__0(v_catName_2111_, v_declName_2112_, v_builtin_2113_, v___x_2118_, v_a_2114_, v_a_2115_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_runParserAttributeHooks___boxed(lean_object* v_catName_2120_, lean_object* v_declName_2121_, lean_object* v_builtin_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_){
_start:
{
uint8_t v_builtin_boxed_2126_; lean_object* v_res_2127_; 
v_builtin_boxed_2126_ = lean_unbox(v_builtin_2122_);
v_res_2127_ = l_Lean_Parser_runParserAttributeHooks(v_catName_2120_, v_declName_2121_, v_builtin_boxed_2126_, v_a_2123_, v_a_2124_);
lean_dec(v_a_2124_);
lean_dec_ref(v_a_2123_);
return v_res_2127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object* v_stx_2130_){
_start:
{
lean_object* v___x_2131_; 
v___x_2131_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
return v___x_2131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object* v_stx_2132_){
_start:
{
lean_object* v_res_2133_; 
v_res_2133_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(v_stx_2132_);
lean_dec(v_stx_2132_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object* v___x_2134_, lean_object* v_decl_2135_, lean_object* v_stx_2136_, uint8_t v_x_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_){
_start:
{
lean_object* v___x_2141_; 
v___x_2141_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_2136_, v___y_2138_, v___y_2139_);
if (lean_ptr_tag(v___x_2141_) == 0)
{
uint8_t v___x_2142_; lean_object* v___x_2143_; 
lean_dec_ref_known(v___x_2141_, 1);
v___x_2142_ = 1;
v___x_2143_ = l_Lean_Parser_runParserAttributeHooks(v___x_2134_, v_decl_2135_, v___x_2142_, v___y_2138_, v___y_2139_);
return v___x_2143_;
}
else
{
lean_dec(v_decl_2135_);
lean_dec(v___x_2134_);
return v___x_2141_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object* v___x_2144_, lean_object* v_decl_2145_, lean_object* v_stx_2146_, lean_object* v_x_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_){
_start:
{
uint8_t v_x_955__boxed_2151_; lean_object* v_res_2152_; 
v_x_955__boxed_2151_ = lean_unbox(v_x_2147_);
v_res_2152_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(v___x_2144_, v_decl_2145_, v_stx_2146_, v_x_955__boxed_2151_, v___y_2148_, v___y_2149_);
lean_dec(v___y_2149_);
lean_dec_ref(v___y_2148_);
return v_res_2152_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; 
v___x_2153_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_2154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2153_);
return v___x_2154_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2155_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_2156_ = lean_unsigned_to_nat(0u);
v___x_2157_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
lean_ctor_set(v___x_2157_, 1, v___x_2156_);
lean_ctor_set(v___x_2157_, 2, v___x_2156_);
lean_ctor_set(v___x_2157_, 3, v___x_2156_);
lean_ctor_set(v___x_2157_, 4, v___x_2155_);
lean_ctor_set(v___x_2157_, 5, v___x_2155_);
lean_ctor_set(v___x_2157_, 6, v___x_2155_);
lean_ctor_set(v___x_2157_, 7, v___x_2155_);
lean_ctor_set(v___x_2157_, 8, v___x_2155_);
lean_ctor_set(v___x_2157_, 9, v___x_2155_);
lean_ctor_set(v___x_2157_, 10, v___x_2155_);
return v___x_2157_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2158_ = lean_unsigned_to_nat(32u);
v___x_2159_ = lean_mk_empty_array_with_capacity(v___x_2158_);
v___x_2160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2159_);
return v___x_2160_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3(void){
_start:
{
size_t v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; 
v___x_2161_ = ((size_t)5ULL);
v___x_2162_ = lean_unsigned_to_nat(0u);
v___x_2163_ = lean_unsigned_to_nat(32u);
v___x_2164_ = lean_mk_empty_array_with_capacity(v___x_2163_);
v___x_2165_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__2);
v___x_2166_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2166_, 0, v___x_2165_);
lean_ctor_set(v___x_2166_, 1, v___x_2164_);
lean_ctor_set(v___x_2166_, 2, v___x_2162_);
lean_ctor_set(v___x_2166_, 3, v___x_2162_);
lean_ctor_set_usize(v___x_2166_, 4, v___x_2161_);
return v___x_2166_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2167_ = lean_box(1);
v___x_2168_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2169_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_2170_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2170_, 0, v___x_2169_);
lean_ctor_set(v___x_2170_, 1, v___x_2168_);
lean_ctor_set(v___x_2170_, 2, v___x_2167_);
return v___x_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
lean_object* v___x_2175_; lean_object* v_toCold_2176_; lean_object* v_env_2177_; lean_object* v_options_2178_; uint8_t v___x_2179_; lean_object* v_env_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2175_ = lean_st_ref_get(v___y_2173_);
v_toCold_2176_ = lean_ctor_get(v___y_2172_, 0);
v_env_2177_ = lean_ctor_get(v___x_2175_, 0);
lean_inc_ref(v_env_2177_);
lean_dec(v___x_2175_);
v_options_2178_ = lean_ctor_get(v_toCold_2176_, 2);
v___x_2179_ = 0;
v_env_2180_ = l_Lean_Environment_setRecordingDeps(v_env_2177_, v___x_2179_);
v___x_2181_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_2182_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4);
lean_inc_ref(v_options_2178_);
v___x_2183_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2183_, 0, v_env_2180_);
lean_ctor_set(v___x_2183_, 1, v___x_2181_);
lean_ctor_set(v___x_2183_, 2, v___x_2182_);
lean_ctor_set(v___x_2183_, 3, v_options_2178_);
v___x_2184_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2184_, 0, v___x_2183_);
lean_ctor_set(v___x_2184_, 1, v_msgData_2171_);
v___x_2185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2184_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_){
_start:
{
lean_object* v_res_2190_; 
v_res_2190_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0(v_msgData_2186_, v___y_2187_, v___y_2188_);
lean_dec(v___y_2188_);
lean_dec_ref(v___y_2187_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_){
_start:
{
lean_object* v_ref_2195_; lean_object* v___x_2196_; lean_object* v_a_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2205_; 
v_ref_2195_ = lean_ctor_get(v___y_2192_, 2);
v___x_2196_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0(v_msg_2191_, v___y_2192_, v___y_2193_);
v_a_2197_ = lean_ctor_get(v___x_2196_, 0);
v_isSharedCheck_2205_ = !lean_is_exclusive(v___x_2196_);
if (v_isSharedCheck_2205_ == 0)
{
v___x_2199_ = v___x_2196_;
v_isShared_2200_ = v_isSharedCheck_2205_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_a_2197_);
lean_dec(v___x_2196_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2205_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v___x_2201_; lean_object* v___x_2203_; 
lean_inc(v_ref_2195_);
v___x_2201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2201_, 0, v_ref_2195_);
lean_ctor_set(v___x_2201_, 1, v_a_2197_);
if (v_isShared_2200_ == 0)
{
lean_ctor_set_tag(v___x_2199_, 1);
lean_ctor_set(v___x_2199_, 0, v___x_2201_);
v___x_2203_ = v___x_2199_;
goto v_reusejp_2202_;
}
else
{
lean_object* v_reuseFailAlloc_2204_; 
v_reuseFailAlloc_2204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2204_, 0, v___x_2201_);
v___x_2203_ = v_reuseFailAlloc_2204_;
goto v_reusejp_2202_;
}
v_reusejp_2202_:
{
return v___x_2203_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_){
_start:
{
lean_object* v_res_2210_; 
v_res_2210_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v_msg_2206_, v___y_2207_, v___y_2208_);
lean_dec(v___y_2208_);
lean_dec_ref(v___y_2207_);
return v_res_2210_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2212_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2213_ = l_Lean_stringToMessageData(v___x_2212_);
return v___x_2213_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2216_ = l_Lean_stringToMessageData(v___x_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(lean_object* v___x_2217_, lean_object* v_decl_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; 
v___x_2222_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2223_ = l_Lean_MessageData_ofName(v___x_2217_);
v___x_2224_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2224_, 0, v___x_2222_);
lean_ctor_set(v___x_2224_, 1, v___x_2223_);
v___x_2225_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2226_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2226_, 0, v___x_2224_);
lean_ctor_set(v___x_2226_, 1, v___x_2225_);
v___x_2227_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_2226_, v___y_2219_, v___y_2220_);
return v___x_2227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object* v___x_2228_, lean_object* v_decl_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_){
_start:
{
lean_object* v_res_2233_; 
v_res_2233_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(v___x_2228_, v_decl_2229_, v___y_2230_, v___y_2231_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v_decl_2229_);
return v_res_2233_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; 
v___x_2277_ = lean_unsigned_to_nat(3646333153u);
v___x_2278_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2279_ = l_Lean_Name_num___override(v___x_2278_, v___x_2277_);
return v___x_2279_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; 
v___x_2281_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2282_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__18_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2283_ = l_Lean_Name_str___override(v___x_2282_, v___x_2281_);
return v___x_2283_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2285_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2286_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__20_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2287_ = l_Lean_Name_str___override(v___x_2286_, v___x_2285_);
return v___x_2287_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; 
v___x_2288_ = lean_unsigned_to_nat(2u);
v___x_2289_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__22_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2290_ = l_Lean_Name_num___override(v___x_2289_, v___x_2288_);
return v___x_2290_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2297_ = 0;
v___x_2298_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__27_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2299_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__25_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2300_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__23_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2301_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2301_, 0, v___x_2300_);
lean_ctor_set(v___x_2301_, 1, v___x_2299_);
lean_ctor_set(v___x_2301_, 2, v___x_2298_);
lean_ctor_set_uint8(v___x_2301_, sizeof(void*)*3, v___x_2297_);
return v___x_2301_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_2302_; lean_object* v___f_2303_; lean_object* v___f_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; 
v___f_2302_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___f_2303_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__26_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___f_2304_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2305_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__28_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2306_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2305_);
lean_ctor_set(v___x_2306_, 1, v___f_2304_);
lean_ctor_set(v___x_2306_, 2, v___f_2303_);
lean_ctor_set(v___x_2306_, 3, v___f_2302_);
return v___x_2306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2308_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__29_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_2309_ = l_Lean_registerBuiltinAttribute(v___x_2308_);
return v___x_2309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed(lean_object* v_a_2310_){
_start:
{
lean_object* v_res_2311_; 
v_res_2311_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_();
return v_res_2311_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_2312_, lean_object* v_msg_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_){
_start:
{
lean_object* v___x_2317_; 
v___x_2317_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v_msg_2313_, v___y_2314_, v___y_2315_);
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_2318_, lean_object* v_msg_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_){
_start:
{
lean_object* v_res_2323_; 
v_res_2323_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0(v_00_u03b1_2318_, v_msg_2319_, v___y_2320_, v___y_2321_);
lean_dec(v___y_2321_);
lean_dec_ref(v___y_2320_);
return v_res_2323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(lean_object* v___x_2324_, lean_object* v_decl_2325_, lean_object* v_stx_2326_, uint8_t v_x_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_){
_start:
{
lean_object* v___x_2331_; 
v___x_2331_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_2326_, v___y_2328_, v___y_2329_);
if (lean_ptr_tag(v___x_2331_) == 0)
{
uint8_t v___x_2332_; lean_object* v___x_2333_; 
lean_dec_ref_known(v___x_2331_, 1);
v___x_2332_ = 0;
v___x_2333_ = l_Lean_Parser_runParserAttributeHooks(v___x_2324_, v_decl_2325_, v___x_2332_, v___y_2328_, v___y_2329_);
return v___x_2333_;
}
else
{
lean_dec(v_decl_2325_);
lean_dec(v___x_2324_);
return v___x_2331_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed(lean_object* v___x_2334_, lean_object* v_decl_2335_, lean_object* v_stx_2336_, lean_object* v_x_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_){
_start:
{
uint8_t v_x_203__boxed_2341_; lean_object* v_res_2342_; 
v_x_203__boxed_2341_ = lean_unbox(v_x_2337_);
v_res_2342_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(v___x_2334_, v_decl_2335_, v_stx_2336_, v_x_203__boxed_2341_, v___y_2338_, v___y_2339_);
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
return v_res_2342_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2345_ = lean_unsigned_to_nat(3789407938u);
v___x_2346_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2347_ = l_Lean_Name_num___override(v___x_2346_, v___x_2345_);
return v___x_2347_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2348_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2349_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2350_ = l_Lean_Name_str___override(v___x_2349_, v___x_2348_);
return v___x_2350_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2351_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_2352_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2353_ = l_Lean_Name_str___override(v___x_2352_, v___x_2351_);
return v___x_2353_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; 
v___x_2354_ = lean_unsigned_to_nat(2u);
v___x_2355_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2356_ = l_Lean_Name_num___override(v___x_2355_, v___x_2354_);
return v___x_2356_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; 
v___x_2363_ = 0;
v___x_2364_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_));
v___x_2365_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_));
v___x_2366_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2367_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2367_, 0, v___x_2366_);
lean_ctor_set(v___x_2367_, 1, v___x_2365_);
lean_ctor_set(v___x_2367_, 2, v___x_2364_);
lean_ctor_set_uint8(v___x_2367_, sizeof(void*)*3, v___x_2363_);
return v___x_2367_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_2368_; lean_object* v___f_2369_; lean_object* v___f_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; 
v___f_2368_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___f_2369_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_));
v___f_2370_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_));
v___x_2371_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__9_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2372_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2372_, 0, v___x_2371_);
lean_ctor_set(v___x_2372_, 1, v___f_2370_);
lean_ctor_set(v___x_2372_, 2, v___f_2369_);
lean_ctor_set(v___x_2372_, 3, v___f_2368_);
return v___x_2372_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2374_; lean_object* v___x_2375_; 
v___x_2374_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__10_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_);
v___x_2375_ = l_Lean_registerBuiltinAttribute(v___x_2374_);
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed(lean_object* v_a_2376_){
_start:
{
lean_object* v_res_2377_; 
v_res_2377_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_();
return v_res_2377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0(lean_object* v_env_2380_, lean_object* v_opts_2381_, lean_object* v_aliases_2382_, lean_object* v_categories_2383_, lean_object* v_declName_2384_, lean_object* v_x_2385_){
_start:
{
lean_object* v___x_2386_; 
lean_inc(v_declName_2384_);
v___x_2386_ = l_Lean_Parser_mkParserOfConstantCore(v_env_2380_, v_opts_2381_, v_aliases_2382_, v_categories_2383_, v_declName_2384_);
if (lean_ptr_tag(v___x_2386_) == 0)
{
lean_object* v_a_2387_; lean_object* v___x_2389_; uint8_t v_isShared_2390_; uint8_t v_isSharedCheck_2401_; 
v_a_2387_ = lean_ctor_get(v___x_2386_, 0);
v_isSharedCheck_2401_ = !lean_is_exclusive(v___x_2386_);
if (v_isSharedCheck_2401_ == 0)
{
v___x_2389_ = v___x_2386_;
v_isShared_2390_ = v_isSharedCheck_2401_;
goto v_resetjp_2388_;
}
else
{
lean_inc(v_a_2387_);
lean_dec(v___x_2386_);
v___x_2389_ = lean_box(0);
v_isShared_2390_ = v_isSharedCheck_2401_;
goto v_resetjp_2388_;
}
v_resetjp_2388_:
{
lean_object* v___x_2391_; uint8_t v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2399_; 
v___x_2391_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__0));
v___x_2392_ = 1;
v___x_2393_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_2384_, v___x_2392_);
v___x_2394_ = lean_string_append(v___x_2391_, v___x_2393_);
lean_dec_ref(v___x_2393_);
v___x_2395_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0___closed__1));
v___x_2396_ = lean_string_append(v___x_2394_, v___x_2395_);
v___x_2397_ = lean_string_append(v___x_2396_, v_a_2387_);
lean_dec(v_a_2387_);
if (v_isShared_2390_ == 0)
{
lean_ctor_set(v___x_2389_, 0, v___x_2397_);
v___x_2399_ = v___x_2389_;
goto v_reusejp_2398_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v___x_2397_);
v___x_2399_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2398_;
}
v_reusejp_2398_:
{
return v___x_2399_;
}
}
}
else
{
lean_object* v_a_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2410_; 
lean_dec(v_declName_2384_);
v_a_2402_ = lean_ctor_get(v___x_2386_, 0);
v_isSharedCheck_2410_ = !lean_is_exclusive(v___x_2386_);
if (v_isSharedCheck_2410_ == 0)
{
v___x_2404_ = v___x_2386_;
v_isShared_2405_ = v_isSharedCheck_2410_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_a_2402_);
lean_dec(v___x_2386_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2410_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
lean_object* v_snd_2406_; lean_object* v___x_2408_; 
v_snd_2406_ = lean_ctor_get(v_a_2402_, 1);
lean_inc(v_snd_2406_);
lean_dec(v_a_2402_);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 0, v_snd_2406_);
v___x_2408_ = v___x_2404_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2409_; 
v_reuseFailAlloc_2409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2409_, 0, v_snd_2406_);
v___x_2408_ = v_reuseFailAlloc_2409_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
return v___x_2408_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1(lean_object* v_p_2411_, lean_object* v_tks_2412_){
_start:
{
lean_object* v___x_2413_; 
v___x_2413_ = lean_thunk_get_own(v_p_2411_);
if (lean_obj_tag(v___x_2413_) == 0)
{
lean_dec_ref_known(v___x_2413_, 1);
return v_tks_2412_;
}
else
{
lean_object* v_a_2414_; lean_object* v_info_2415_; lean_object* v_collectTokens_2416_; lean_object* v___x_2417_; 
v_a_2414_ = lean_ctor_get(v___x_2413_, 0);
lean_inc(v_a_2414_);
lean_dec_ref_known(v___x_2413_, 1);
v_info_2415_ = lean_ctor_get(v_a_2414_, 0);
lean_inc_ref(v_info_2415_);
lean_dec(v_a_2414_);
v_collectTokens_2416_ = lean_ctor_get(v_info_2415_, 0);
lean_inc_ref(v_collectTokens_2416_);
lean_dec_ref(v_info_2415_);
v___x_2417_ = lean_apply_1(v_collectTokens_2416_, v_tks_2412_);
return v___x_2417_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1___boxed(lean_object* v_p_2418_, lean_object* v_tks_2419_){
_start:
{
lean_object* v_res_2420_; 
v_res_2420_ = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1(v_p_2418_, v_tks_2419_);
lean_dec_ref(v_p_2418_);
return v_res_2420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2(lean_object* v_p_2421_, lean_object* v_ks_2422_){
_start:
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_thunk_get_own(v_p_2421_);
if (lean_obj_tag(v___x_2423_) == 0)
{
lean_dec_ref_known(v___x_2423_, 1);
return v_ks_2422_;
}
else
{
lean_object* v_a_2424_; lean_object* v_info_2425_; lean_object* v_collectKinds_2426_; lean_object* v___x_2427_; 
v_a_2424_ = lean_ctor_get(v___x_2423_, 0);
lean_inc(v_a_2424_);
lean_dec_ref_known(v___x_2423_, 1);
v_info_2425_ = lean_ctor_get(v_a_2424_, 0);
lean_inc_ref(v_info_2425_);
lean_dec(v_a_2424_);
v_collectKinds_2426_ = lean_ctor_get(v_info_2425_, 1);
lean_inc_ref(v_collectKinds_2426_);
lean_dec_ref(v_info_2425_);
v___x_2427_ = lean_apply_1(v_collectKinds_2426_, v_ks_2422_);
return v___x_2427_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2___boxed(lean_object* v_p_2428_, lean_object* v_ks_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2(v_p_2428_, v_ks_2429_);
lean_dec_ref(v_p_2428_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3(lean_object* v_p_2431_, lean_object* v_c_2432_, lean_object* v_s_2433_){
_start:
{
lean_object* v___x_2434_; 
v___x_2434_ = lean_thunk_get_own(v_p_2431_);
if (lean_obj_tag(v___x_2434_) == 0)
{
lean_object* v_a_2435_; lean_object* v___x_2436_; uint8_t v___x_2437_; lean_object* v___x_2438_; 
lean_dec_ref(v_c_2432_);
v_a_2435_ = lean_ctor_get(v___x_2434_, 0);
lean_inc(v_a_2435_);
lean_dec_ref_known(v___x_2434_, 1);
v___x_2436_ = lean_box(0);
v___x_2437_ = 1;
v___x_2438_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2433_, v_a_2435_, v___x_2436_, v___x_2437_);
return v___x_2438_;
}
else
{
lean_object* v_a_2439_; lean_object* v_fn_2440_; lean_object* v___x_2441_; 
v_a_2439_ = lean_ctor_get(v___x_2434_, 0);
lean_inc(v_a_2439_);
lean_dec_ref_known(v___x_2434_, 1);
v_fn_2440_ = lean_ctor_get(v_a_2439_, 1);
lean_inc_ref(v_fn_2440_);
lean_dec(v_a_2439_);
v___x_2441_ = lean_apply_2(v_fn_2440_, v_c_2432_, v_s_2433_);
return v___x_2441_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3___boxed(lean_object* v_p_2442_, lean_object* v_c_2443_, lean_object* v_s_2444_){
_start:
{
lean_object* v_res_2445_; 
v_res_2445_ = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3(v_p_2442_, v_c_2443_, v_s_2444_);
lean_dec_ref(v_p_2442_);
return v_res_2445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser(lean_object* v_env_2446_, lean_object* v_opts_2447_, lean_object* v_aliases_2448_, lean_object* v_categories_2449_, lean_object* v_declName_2450_, lean_object* v_firstTokens_2451_){
_start:
{
lean_object* v___f_2452_; lean_object* v_p_2453_; lean_object* v___f_2454_; lean_object* v___f_2455_; lean_object* v___f_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___f_2452_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0), 6, 5);
lean_closure_set(v___f_2452_, 0, v_env_2446_);
lean_closure_set(v___f_2452_, 1, v_opts_2447_);
lean_closure_set(v___f_2452_, 2, v_aliases_2448_);
lean_closure_set(v___f_2452_, 3, v_categories_2449_);
lean_closure_set(v___f_2452_, 4, v_declName_2450_);
v_p_2453_ = lean_mk_thunk(v___f_2452_);
lean_inc_ref_n(v_p_2453_, 2);
v___f_2454_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2454_, 0, v_p_2453_);
v___f_2455_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2___boxed), 2, 1);
lean_closure_set(v___f_2455_, 0, v_p_2453_);
v___f_2456_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2456_, 0, v_p_2453_);
v___x_2457_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2457_, 0, v___f_2454_);
lean_ctor_set(v___x_2457_, 1, v___f_2455_);
lean_ctor_set(v___x_2457_, 2, v_firstTokens_2451_);
v___x_2458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2458_, 0, v___x_2457_);
lean_ctor_set(v___x_2458_, 1, v___f_2456_);
return v___x_2458_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry(lean_object* v_s_2459_, lean_object* v_x_2460_, lean_object* v_a_2461_){
_start:
{
switch(lean_ptr_tag(v_x_2460_))
{
case 0:
{
lean_object* v_val_2463_; lean_object* v___x_2465_; uint8_t v_isShared_2466_; uint8_t v_isSharedCheck_2471_; 
lean_dec_ref(v_s_2459_);
v_val_2463_ = lean_ctor_get(v_x_2460_, 0);
v_isSharedCheck_2471_ = !lean_is_exclusive(v_x_2460_);
if (v_isSharedCheck_2471_ == 0)
{
v___x_2465_ = v_x_2460_;
v_isShared_2466_ = v_isSharedCheck_2471_;
goto v_resetjp_2464_;
}
else
{
lean_inc(v_val_2463_);
lean_dec(v_x_2460_);
v___x_2465_ = lean_box(0);
v_isShared_2466_ = v_isSharedCheck_2471_;
goto v_resetjp_2464_;
}
v_resetjp_2464_:
{
lean_object* v___x_2468_; 
if (v_isShared_2466_ == 0)
{
v___x_2468_ = v___x_2465_;
goto v_reusejp_2467_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v_val_2463_);
v___x_2468_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2467_;
}
v_reusejp_2467_:
{
lean_object* v___x_2469_; 
v___x_2469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2468_);
return v___x_2469_;
}
}
}
case 1:
{
lean_object* v_val_2472_; lean_object* v___x_2474_; uint8_t v_isShared_2475_; uint8_t v_isSharedCheck_2480_; 
lean_dec_ref(v_s_2459_);
v_val_2472_ = lean_ctor_get(v_x_2460_, 0);
v_isSharedCheck_2480_ = !lean_is_exclusive(v_x_2460_);
if (v_isSharedCheck_2480_ == 0)
{
v___x_2474_ = v_x_2460_;
v_isShared_2475_ = v_isSharedCheck_2480_;
goto v_resetjp_2473_;
}
else
{
lean_inc(v_val_2472_);
lean_dec(v_x_2460_);
v___x_2474_ = lean_box(0);
v_isShared_2475_ = v_isSharedCheck_2480_;
goto v_resetjp_2473_;
}
v_resetjp_2473_:
{
lean_object* v___x_2477_; 
if (v_isShared_2475_ == 0)
{
v___x_2477_ = v___x_2474_;
goto v_reusejp_2476_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v_val_2472_);
v___x_2477_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2476_;
}
v_reusejp_2476_:
{
lean_object* v___x_2478_; 
v___x_2478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2477_);
return v___x_2478_;
}
}
}
case 2:
{
lean_object* v_catName_2481_; lean_object* v_declName_2482_; uint8_t v_behavior_2483_; lean_object* v___x_2485_; uint8_t v_isShared_2486_; uint8_t v_isSharedCheck_2491_; 
lean_dec_ref(v_s_2459_);
v_catName_2481_ = lean_ctor_get(v_x_2460_, 0);
v_declName_2482_ = lean_ctor_get(v_x_2460_, 1);
v_behavior_2483_ = lean_ctor_get_uint8(v_x_2460_, sizeof(void*)*2);
v_isSharedCheck_2491_ = !lean_is_exclusive(v_x_2460_);
if (v_isSharedCheck_2491_ == 0)
{
v___x_2485_ = v_x_2460_;
v_isShared_2486_ = v_isSharedCheck_2491_;
goto v_resetjp_2484_;
}
else
{
lean_inc(v_declName_2482_);
lean_inc(v_catName_2481_);
lean_dec(v_x_2460_);
v___x_2485_ = lean_box(0);
v_isShared_2486_ = v_isSharedCheck_2491_;
goto v_resetjp_2484_;
}
v_resetjp_2484_:
{
lean_object* v___x_2488_; 
if (v_isShared_2486_ == 0)
{
v___x_2488_ = v___x_2485_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2490_; 
v_reuseFailAlloc_2490_ = lean_alloc_ctor(2, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2490_, 0, v_catName_2481_);
lean_ctor_set(v_reuseFailAlloc_2490_, 1, v_declName_2482_);
lean_ctor_set_uint8(v_reuseFailAlloc_2490_, sizeof(void*)*2, v_behavior_2483_);
v___x_2488_ = v_reuseFailAlloc_2490_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
lean_object* v___x_2489_; 
v___x_2489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2488_);
return v___x_2489_;
}
}
}
case 3:
{
lean_object* v_catName_2492_; lean_object* v_declName_2493_; uint8_t v_leading_2494_; lean_object* v_firstTokens_2495_; lean_object* v_prio_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2509_; 
v_catName_2492_ = lean_ctor_get(v_x_2460_, 0);
v_declName_2493_ = lean_ctor_get(v_x_2460_, 1);
v_leading_2494_ = lean_ctor_get_uint8(v_x_2460_, sizeof(void*)*4);
v_firstTokens_2495_ = lean_ctor_get(v_x_2460_, 2);
v_prio_2496_ = lean_ctor_get(v_x_2460_, 3);
v_isSharedCheck_2509_ = !lean_is_exclusive(v_x_2460_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2498_ = v_x_2460_;
v_isShared_2499_ = v_isSharedCheck_2509_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_prio_2496_);
lean_inc(v_firstTokens_2495_);
lean_inc(v_declName_2493_);
lean_inc(v_catName_2492_);
lean_dec(v_x_2460_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2509_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v_env_2500_; lean_object* v_opts_2501_; lean_object* v_categories_2502_; lean_object* v_aliases_2503_; lean_object* v___x_2504_; lean_object* v___x_2506_; 
v_env_2500_ = lean_ctor_get(v_a_2461_, 0);
v_opts_2501_ = lean_ctor_get(v_a_2461_, 1);
v_categories_2502_ = lean_ctor_get(v_s_2459_, 2);
lean_inc_ref(v_categories_2502_);
v_aliases_2503_ = lean_ctor_get(v_s_2459_, 3);
lean_inc(v_aliases_2503_);
lean_dec_ref(v_s_2459_);
lean_inc(v_declName_2493_);
lean_inc_ref(v_opts_2501_);
lean_inc_ref(v_env_2500_);
v___x_2504_ = l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser(v_env_2500_, v_opts_2501_, v_aliases_2503_, v_categories_2502_, v_declName_2493_, v_firstTokens_2495_);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 2, v___x_2504_);
v___x_2506_ = v___x_2498_;
goto v_reusejp_2505_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(3, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v_catName_2492_);
lean_ctor_set(v_reuseFailAlloc_2508_, 1, v_declName_2493_);
lean_ctor_set(v_reuseFailAlloc_2508_, 2, v___x_2504_);
lean_ctor_set(v_reuseFailAlloc_2508_, 3, v_prio_2496_);
lean_ctor_set_uint8(v_reuseFailAlloc_2508_, sizeof(void*)*4, v_leading_2494_);
v___x_2506_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2505_;
}
v_reusejp_2505_:
{
lean_object* v___x_2507_; 
v___x_2507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2506_);
return v___x_2507_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry___boxed(lean_object* v_s_2510_, lean_object* v_x_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry(v_s_2510_, v_x_2511_, v_a_2512_);
lean_dec_ref(v_a_2512_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial(){
_start:
{
lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; 
v___x_2516_ = l_Lean_Parser_builtinTokenTable;
v___x_2517_ = lean_st_ref_get(v___x_2516_);
v___x_2518_ = l_Lean_Parser_builtinSyntaxNodeKindSetRef;
v___x_2519_ = lean_st_ref_get(v___x_2518_);
v___x_2520_ = l_Lean_Parser_builtinParserCategoriesRef;
v___x_2521_ = lean_st_ref_get(v___x_2520_);
v___x_2522_ = l_Lean_Parser_parserAliasesRef;
v___x_2523_ = lean_st_ref_get(v___x_2522_);
v___x_2524_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2524_, 0, v___x_2517_);
lean_ctor_set(v___x_2524_, 1, v___x_2519_);
lean_ctor_set(v___x_2524_, 2, v___x_2521_);
lean_ctor_set(v___x_2524_, 3, v___x_2523_);
v___x_2525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2525_, 0, v___x_2524_);
return v___x_2525_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial___boxed(lean_object* v_a_2526_){
_start:
{
lean_object* v_res_2527_; 
v_res_2527_ = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial();
return v_res_2527_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(lean_object* v_x_2528_, lean_object* v_a_2529_){
_start:
{
lean_object* v___x_2530_; lean_object* v___x_2531_; 
v___x_2530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2530_, 0, v_a_2529_);
lean_inc_ref_n(v___x_2530_, 2);
v___x_2531_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2531_, 0, v___x_2530_);
lean_ctor_set(v___x_2531_, 1, v___x_2530_);
lean_ctor_set(v___x_2531_, 2, v___x_2530_);
return v___x_2531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object* v_x_2532_, lean_object* v_a_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(v_x_2532_, v_a_2533_);
lean_dec_ref(v_x_2532_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(lean_object* v___y_2535_){
_start:
{
lean_inc_ref(v___y_2535_);
return v___y_2535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object* v___y_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(v___y_2536_);
lean_dec_ref(v___y_2536_);
return v_res_2537_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2548_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2549_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2550_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial___boxed), 1, 0);
v___x_2551_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedGlobals___boxed), 9, 6);
lean_closure_set(v___x_2551_, 0, lean_box(0));
lean_closure_set(v___x_2551_, 1, lean_box(0));
lean_closure_set(v___x_2551_, 2, lean_box(0));
lean_closure_set(v___x_2551_, 3, v___x_2550_);
lean_closure_set(v___x_2551_, 4, v___x_2549_);
lean_closure_set(v___x_2551_, 5, v___x_2548_);
return v___x_2551_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; uint8_t v___x_2554_; lean_object* v___f_2555_; lean_object* v___f_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2552_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_);
v___x_2553_ = lean_box(0);
v___x_2554_ = 0;
v___f_2555_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___f_2556_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2557_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2558_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2559_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2560_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial___boxed), 1, 0);
v___x_2561_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_));
v___x_2562_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_2562_, 0, v___x_2561_);
lean_ctor_set(v___x_2562_, 1, v___x_2560_);
lean_ctor_set(v___x_2562_, 2, v___x_2559_);
lean_ctor_set(v___x_2562_, 3, v___x_2558_);
lean_ctor_set(v___x_2562_, 4, v___x_2557_);
lean_ctor_set(v___x_2562_, 5, v___x_2557_);
lean_ctor_set(v___x_2562_, 6, v___f_2556_);
lean_ctor_set(v___x_2562_, 7, v___f_2555_);
lean_ctor_set(v___x_2562_, 8, v___x_2553_);
lean_ctor_set(v___x_2562_, 9, v___x_2552_);
lean_ctor_set_uint8(v___x_2562_, sizeof(void*)*10, v___x_2554_);
lean_ctor_set_uint8(v___x_2562_, sizeof(void*)*10 + 1, v___x_2554_);
return v___x_2562_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2564_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__8_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_);
v___x_2565_ = l_Lean_registerScopedEnvExtension___redArg(v___x_2564_);
return v___x_2565_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed(lean_object* v_a_2566_){
_start:
{
lean_object* v_res_2567_; 
v_res_2567_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_();
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserCategory_x3f(lean_object* v_env_2568_, lean_object* v_catName_2569_){
_start:
{
lean_object* v___x_2570_; lean_object* v_ext_2571_; lean_object* v_toEnvExtension_2572_; lean_object* v_asyncMode_2573_; lean_object* v___x_2574_; uint8_t v___x_2575_; lean_object* v___x_2576_; lean_object* v_categories_2577_; lean_object* v___x_2578_; 
v___x_2570_ = l_Lean_Parser_parserExtension;
v_ext_2571_ = lean_ctor_get(v___x_2570_, 1);
v_toEnvExtension_2572_ = lean_ctor_get(v_ext_2571_, 0);
v_asyncMode_2573_ = lean_ctor_get(v_toEnvExtension_2572_, 2);
v___x_2574_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2575_ = 0;
v___x_2576_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2574_, v___x_2570_, v_env_2568_, v_asyncMode_2573_, v___x_2575_);
v_categories_2577_ = lean_ctor_get(v___x_2576_, 2);
lean_inc_ref(v_categories_2577_);
lean_dec(v___x_2576_);
v___x_2578_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_2577_, v_catName_2569_);
lean_dec_ref(v_categories_2577_);
return v___x_2578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserCategory_x3f___boxed(lean_object* v_env_2579_, lean_object* v_catName_2580_){
_start:
{
lean_object* v_res_2581_; 
v_res_2581_ = l_Lean_Parser_getParserCategory_x3f(v_env_2579_, v_catName_2580_);
lean_dec(v_catName_2580_);
lean_dec_ref(v_env_2579_);
return v_res_2581_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isParserCategory(lean_object* v_env_2582_, lean_object* v_catName_2583_){
_start:
{
lean_object* v___x_2584_; 
v___x_2584_ = l_Lean_Parser_getParserCategory_x3f(v_env_2582_, v_catName_2583_);
if (!lean_is_scalar(v___x_2584_))
{
uint8_t v___x_2586_; 
lean_dec_ref_known(v___x_2584_, 1);
v___x_2586_ = 1;
return v___x_2586_;
}
else
{
uint8_t v___x_2585_; 
v___x_2585_ = 0;
return v___x_2585_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isParserCategory___boxed(lean_object* v_env_2587_, lean_object* v_catName_2588_){
_start:
{
uint8_t v_res_2589_; lean_object* v_r_2590_; 
v_res_2589_ = l_Lean_Parser_isParserCategory(v_env_2587_, v_catName_2588_);
lean_dec(v_catName_2588_);
lean_dec_ref(v_env_2587_);
v_r_2590_ = lean_box(v_res_2589_);
return v_r_2590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___lam__0(lean_object* v_kind_2591_, lean_object* v_x_2592_, lean_object* v_____s_2593_){
_start:
{
lean_object* v_snd_2594_; lean_object* v_fst_2595_; lean_object* v_kinds_2596_; uint8_t v___x_2597_; 
v_snd_2594_ = lean_ctor_get(v_x_2592_, 1);
lean_inc(v_snd_2594_);
v_fst_2595_ = lean_ctor_get(v_x_2592_, 0);
lean_inc(v_fst_2595_);
lean_dec_ref(v_x_2592_);
v_kinds_2596_ = lean_ctor_get(v_snd_2594_, 1);
lean_inc_ref(v_kinds_2596_);
lean_dec(v_snd_2594_);
v___x_2597_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_kinds_2596_, v_kind_2591_);
lean_dec_ref(v_kinds_2596_);
if (v___x_2597_ == 0)
{
lean_object* v___x_2598_; 
lean_dec(v_fst_2595_);
v___x_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2598_, 0, v_____s_2593_);
return v___x_2598_;
}
else
{
lean_object* v_cats_2599_; lean_object* v___x_2600_; 
v_cats_2599_ = lean_array_push(v_____s_2593_, v_fst_2595_);
v___x_2600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2600_, 0, v_cats_2599_);
return v___x_2600_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___lam__0___boxed(lean_object* v_kind_2601_, lean_object* v_x_2602_, lean_object* v_____s_2603_){
_start:
{
lean_object* v_res_2604_; 
v_res_2604_ = l_Lean_Parser_getSyntaxNodeKindCategories___lam__0(v_kind_2601_, v_x_2602_, v_____s_2603_);
lean_dec(v_kind_2601_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_2605_, lean_object* v_keys_2606_, lean_object* v_vals_2607_, lean_object* v_i_2608_, lean_object* v_acc_2609_){
_start:
{
lean_object* v___x_2610_; uint8_t v___x_2611_; 
v___x_2610_ = lean_array_get_size(v_keys_2606_);
v___x_2611_ = lean_nat_dec_lt(v_i_2608_, v___x_2610_);
if (v___x_2611_ == 0)
{
lean_object* v___x_2612_; 
lean_dec(v_i_2608_);
lean_dec_ref(v_f_2605_);
v___x_2612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2612_, 0, v_acc_2609_);
return v___x_2612_;
}
else
{
lean_object* v_k_2613_; lean_object* v_v_2614_; lean_object* v___x_2615_; 
v_k_2613_ = lean_array_fget_borrowed(v_keys_2606_, v_i_2608_);
v_v_2614_ = lean_array_fget_borrowed(v_vals_2607_, v_i_2608_);
lean_inc_ref(v_f_2605_);
lean_inc(v_v_2614_);
lean_inc(v_k_2613_);
v___x_2615_ = lean_apply_3(v_f_2605_, v_acc_2609_, v_k_2613_, v_v_2614_);
if (lean_ptr_tag(v___x_2615_) == 0)
{
lean_dec(v_i_2608_);
lean_dec_ref(v_f_2605_);
return v___x_2615_;
}
else
{
lean_object* v_a_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; 
v_a_2616_ = lean_ctor_get(v___x_2615_, 0);
lean_inc(v_a_2616_);
lean_dec_ref_known(v___x_2615_, 1);
v___x_2617_ = lean_unsigned_to_nat(1u);
v___x_2618_ = lean_nat_add(v_i_2608_, v___x_2617_);
lean_dec(v_i_2608_);
v_i_2608_ = v___x_2618_;
v_acc_2609_ = v_a_2616_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_2620_, lean_object* v_keys_2621_, lean_object* v_vals_2622_, lean_object* v_i_2623_, lean_object* v_acc_2624_){
_start:
{
lean_object* v_res_2625_; 
v_res_2625_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2620_, v_keys_2621_, v_vals_2622_, v_i_2623_, v_acc_2624_);
lean_dec_ref(v_vals_2622_);
lean_dec_ref(v_keys_2621_);
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_2626_, lean_object* v_as_2627_, size_t v_i_2628_, size_t v_stop_2629_, lean_object* v_b_2630_){
_start:
{
lean_object* v_a_2632_; lean_object* v___y_2637_; uint8_t v___x_2639_; 
v___x_2639_ = lean_usize_dec_eq(v_i_2628_, v_stop_2629_);
if (v___x_2639_ == 0)
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_array_uget_borrowed(v_as_2627_, v_i_2628_);
switch(lean_obj_tag(v___x_2640_))
{
case 0:
{
lean_object* v_key_2641_; lean_object* v_val_2642_; lean_object* v___x_2643_; 
v_key_2641_ = lean_ctor_get(v___x_2640_, 0);
v_val_2642_ = lean_ctor_get(v___x_2640_, 1);
lean_inc_ref(v_f_2626_);
lean_inc(v_val_2642_);
lean_inc(v_key_2641_);
v___x_2643_ = lean_apply_3(v_f_2626_, v_b_2630_, v_key_2641_, v_val_2642_);
v___y_2637_ = v___x_2643_;
goto v___jp_2636_;
}
case 1:
{
lean_object* v_node_2644_; lean_object* v___x_2645_; 
v_node_2644_ = lean_ctor_get(v___x_2640_, 0);
lean_inc(v_node_2644_);
lean_inc_ref(v_f_2626_);
v___x_2645_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2626_, v_node_2644_, v_b_2630_);
v___y_2637_ = v___x_2645_;
goto v___jp_2636_;
}
case 2:
{
v_a_2632_ = v_b_2630_;
goto v___jp_2631_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2646_; 
lean_dec_ref(v_f_2626_);
v___x_2646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2646_, 0, v_b_2630_);
return v___x_2646_;
}
v___jp_2631_:
{
size_t v___x_2633_; size_t v___x_2634_; 
v___x_2633_ = ((size_t)1ULL);
v___x_2634_ = lean_usize_add(v_i_2628_, v___x_2633_);
v_i_2628_ = v___x_2634_;
v_b_2630_ = v_a_2632_;
goto _start;
}
v___jp_2636_:
{
if (lean_ptr_tag(v___y_2637_) == 0)
{
lean_dec_ref(v_f_2626_);
return v___y_2637_;
}
else
{
lean_object* v_a_2638_; 
v_a_2638_ = lean_ctor_get(v___y_2637_, 0);
lean_inc(v_a_2638_);
lean_dec_ref_known(v___y_2637_, 1);
v_a_2632_ = v_a_2638_;
goto v___jp_2631_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(lean_object* v_f_2647_, lean_object* v_x_2648_, lean_object* v_x_2649_){
_start:
{
if (lean_ptr_tag(v_x_2648_) == 0)
{
lean_object* v_es_2650_; lean_object* v___x_2652_; uint8_t v_isShared_2653_; uint8_t v_isSharedCheck_2663_; 
v_es_2650_ = lean_ctor_get(v_x_2648_, 0);
v_isSharedCheck_2663_ = !lean_is_exclusive(v_x_2648_);
if (v_isSharedCheck_2663_ == 0)
{
v___x_2652_ = v_x_2648_;
v_isShared_2653_ = v_isSharedCheck_2663_;
goto v_resetjp_2651_;
}
else
{
lean_inc(v_es_2650_);
lean_dec(v_x_2648_);
v___x_2652_ = lean_box(0);
v_isShared_2653_ = v_isSharedCheck_2663_;
goto v_resetjp_2651_;
}
v_resetjp_2651_:
{
lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v___x_2654_ = lean_unsigned_to_nat(0u);
v___x_2655_ = lean_array_get_size(v_es_2650_);
v___x_2656_ = lean_nat_dec_lt(v___x_2654_, v___x_2655_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2658_; 
lean_dec_ref(v_es_2650_);
lean_dec_ref(v_f_2647_);
if (v_isShared_2653_ == 0)
{
lean_ctor_set_tag(v___x_2652_, 1);
lean_ctor_set(v___x_2652_, 0, v_x_2649_);
v___x_2658_ = v___x_2652_;
goto v_reusejp_2657_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v_x_2649_);
v___x_2658_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2657_;
}
v_reusejp_2657_:
{
return v___x_2658_;
}
}
else
{
size_t v___x_2660_; size_t v___x_2661_; lean_object* v___x_2662_; 
lean_del_object(v___x_2652_);
v___x_2660_ = ((size_t)0ULL);
v___x_2661_ = lean_usize_of_nat(v___x_2655_);
v___x_2662_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2647_, v_es_2650_, v___x_2660_, v___x_2661_, v_x_2649_);
lean_dec_ref(v_es_2650_);
return v___x_2662_;
}
}
}
else
{
lean_object* v_ks_2664_; lean_object* v_vs_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; 
v_ks_2664_ = lean_ctor_get(v_x_2648_, 0);
lean_inc_ref(v_ks_2664_);
v_vs_2665_ = lean_ctor_get(v_x_2648_, 1);
lean_inc_ref(v_vs_2665_);
lean_dec_ref_known(v_x_2648_, 2);
v___x_2666_ = lean_unsigned_to_nat(0u);
v___x_2667_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2647_, v_ks_2664_, v_vs_2665_, v___x_2666_, v_x_2649_);
lean_dec_ref(v_vs_2665_);
lean_dec_ref(v_ks_2664_);
return v___x_2667_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_2668_, lean_object* v_as_2669_, lean_object* v_i_2670_, lean_object* v_stop_2671_, lean_object* v_b_2672_){
_start:
{
size_t v_i_boxed_2673_; size_t v_stop_boxed_2674_; lean_object* v_res_2675_; 
v_i_boxed_2673_ = lean_unbox_usize(v_i_2670_);
lean_dec(v_i_2670_);
v_stop_boxed_2674_ = lean_unbox_usize(v_stop_2671_);
lean_dec(v_stop_2671_);
v_res_2675_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2668_, v_as_2669_, v_i_boxed_2673_, v_stop_boxed_2674_, v_b_2672_);
lean_dec_ref(v_as_2669_);
return v_res_2675_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0(lean_object* v_f_2676_, lean_object* v_s_2677_, lean_object* v_a_2678_, lean_object* v_b_2679_){
_start:
{
lean_object* v___x_2680_; lean_object* v___x_2681_; 
v___x_2680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2680_, 0, v_a_2678_);
lean_ctor_set(v___x_2680_, 1, v_b_2679_);
v___x_2681_ = lean_apply_2(v_f_2676_, v___x_2680_, v_s_2677_);
if (lean_ptr_tag(v___x_2681_) == 0)
{
lean_object* v_a_2682_; lean_object* v___x_2684_; uint8_t v_isShared_2685_; uint8_t v_isSharedCheck_2689_; 
v_a_2682_ = lean_ctor_get(v___x_2681_, 0);
v_isSharedCheck_2689_ = !lean_is_exclusive(v___x_2681_);
if (v_isSharedCheck_2689_ == 0)
{
v___x_2684_ = v___x_2681_;
v_isShared_2685_ = v_isSharedCheck_2689_;
goto v_resetjp_2683_;
}
else
{
lean_inc(v_a_2682_);
lean_dec(v___x_2681_);
v___x_2684_ = lean_box(0);
v_isShared_2685_ = v_isSharedCheck_2689_;
goto v_resetjp_2683_;
}
v_resetjp_2683_:
{
lean_object* v___x_2687_; 
if (v_isShared_2685_ == 0)
{
v___x_2687_ = v___x_2684_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v_a_2682_);
v___x_2687_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
return v___x_2687_;
}
}
}
else
{
lean_object* v_a_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2697_; 
v_a_2690_ = lean_ctor_get(v___x_2681_, 0);
v_isSharedCheck_2697_ = !lean_is_exclusive(v___x_2681_);
if (v_isSharedCheck_2697_ == 0)
{
v___x_2692_ = v___x_2681_;
v_isShared_2693_ = v_isSharedCheck_2697_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_a_2690_);
lean_dec(v___x_2681_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2697_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2695_; 
if (v_isShared_2693_ == 0)
{
v___x_2695_ = v___x_2692_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v_a_2690_);
v___x_2695_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
return v___x_2695_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(lean_object* v_map_2698_, lean_object* v_init_2699_, lean_object* v_f_2700_){
_start:
{
lean_object* v___f_2701_; lean_object* v___x_2702_; lean_object* v_a_2703_; 
v___f_2701_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2701_, 0, v_f_2700_);
lean_inc_ref(v_map_2698_);
v___x_2702_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v___f_2701_, v_map_2698_, v_init_2699_);
v_a_2703_ = lean_ctor_get(v___x_2702_, 0);
lean_inc(v_a_2703_);
lean_dec_ref(v___x_2702_);
return v_a_2703_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg___boxed(lean_object* v_map_2704_, lean_object* v_init_2705_, lean_object* v_f_2706_){
_start:
{
lean_object* v_res_2707_; 
v_res_2707_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(v_map_2704_, v_init_2705_, v_f_2706_);
lean_dec_ref(v_map_2704_);
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories(lean_object* v_env_2710_, lean_object* v_kind_2711_){
_start:
{
lean_object* v___x_2712_; lean_object* v_ext_2713_; lean_object* v_toEnvExtension_2714_; lean_object* v_asyncMode_2715_; lean_object* v___x_2716_; uint8_t v___x_2717_; lean_object* v___x_2718_; lean_object* v_categories_2719_; lean_object* v___f_2720_; lean_object* v_cats_2721_; lean_object* v___x_2722_; 
v___x_2712_ = l_Lean_Parser_parserExtension;
v_ext_2713_ = lean_ctor_get(v___x_2712_, 1);
v_toEnvExtension_2714_ = lean_ctor_get(v_ext_2713_, 0);
v_asyncMode_2715_ = lean_ctor_get(v_toEnvExtension_2714_, 2);
v___x_2716_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2717_ = 0;
v___x_2718_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2716_, v___x_2712_, v_env_2710_, v_asyncMode_2715_, v___x_2717_);
v_categories_2719_ = lean_ctor_get(v___x_2718_, 2);
lean_inc_ref(v_categories_2719_);
lean_dec(v___x_2718_);
v___f_2720_ = lean_alloc_closure((void*)(l_Lean_Parser_getSyntaxNodeKindCategories___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2720_, 0, v_kind_2711_);
v_cats_2721_ = ((lean_object*)(l_Lean_Parser_getSyntaxNodeKindCategories___closed__0));
v___x_2722_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(v_categories_2719_, v_cats_2721_, v___f_2720_);
lean_dec_ref(v_categories_2719_);
return v___x_2722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKindCategories___boxed(lean_object* v_env_2723_, lean_object* v_kind_2724_){
_start:
{
lean_object* v_res_2725_; 
v_res_2725_ = l_Lean_Parser_getSyntaxNodeKindCategories(v_env_2723_, v_kind_2724_);
lean_dec_ref(v_env_2723_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0(lean_object* v_00_u03c3_2726_, lean_object* v_00_u03b2_2727_, lean_object* v_map_2728_, lean_object* v_init_2729_, lean_object* v_f_2730_){
_start:
{
lean_object* v___x_2731_; 
v___x_2731_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___redArg(v_map_2728_, v_init_2729_, v_f_2730_);
return v___x_2731_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0___boxed(lean_object* v_00_u03c3_2732_, lean_object* v_00_u03b2_2733_, lean_object* v_map_2734_, lean_object* v_init_2735_, lean_object* v_f_2736_){
_start:
{
lean_object* v_res_2737_; 
v_res_2737_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0(v_00_u03c3_2732_, v_00_u03b2_2733_, v_map_2734_, v_init_2735_, v_f_2736_);
lean_dec_ref(v_map_2734_);
return v_res_2737_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0___redArg(lean_object* v_map_2738_, lean_object* v_f_2739_, lean_object* v_init_2740_){
_start:
{
lean_object* v___x_2741_; 
v___x_2741_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2739_, v_map_2738_, v_init_2740_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0(lean_object* v_00_u03c3_2742_, lean_object* v_00_u03c3_2743_, lean_object* v_00_u03b2_2744_, lean_object* v_map_2745_, lean_object* v_f_2746_, lean_object* v_init_2747_){
_start:
{
lean_object* v___x_2748_; 
v___x_2748_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2746_, v_map_2745_, v_init_2747_);
return v___x_2748_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_2749_, lean_object* v_00_u03c3_2750_, lean_object* v_00_u03b1_2751_, lean_object* v_00_u03b2_2752_, lean_object* v_f_2753_, lean_object* v_x_2754_, lean_object* v_x_2755_){
_start:
{
lean_object* v___x_2756_; 
v___x_2756_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1___redArg(v_f_2753_, v_x_2754_, v_x_2755_);
return v___x_2756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_2757_, lean_object* v_00_u03b2_2758_, lean_object* v_00_u03c3_2759_, lean_object* v_00_u03c3_2760_, lean_object* v_f_2761_, lean_object* v_as_2762_, size_t v_i_2763_, size_t v_stop_2764_, lean_object* v_b_2765_){
_start:
{
lean_object* v___x_2766_; 
v___x_2766_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2761_, v_as_2762_, v_i_2763_, v_stop_2764_, v_b_2765_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2767_, lean_object* v_00_u03b2_2768_, lean_object* v_00_u03c3_2769_, lean_object* v_00_u03c3_2770_, lean_object* v_f_2771_, lean_object* v_as_2772_, lean_object* v_i_2773_, lean_object* v_stop_2774_, lean_object* v_b_2775_){
_start:
{
size_t v_i_boxed_2776_; size_t v_stop_boxed_2777_; lean_object* v_res_2778_; 
v_i_boxed_2776_ = lean_unbox_usize(v_i_2773_);
lean_dec(v_i_2773_);
v_stop_boxed_2777_ = lean_unbox_usize(v_stop_2774_);
lean_dec(v_stop_2774_);
v_res_2778_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_2767_, v_00_u03b2_2768_, v_00_u03c3_2769_, v_00_u03c3_2770_, v_f_2771_, v_as_2772_, v_i_boxed_2776_, v_stop_boxed_2777_, v_b_2775_);
lean_dec_ref(v_as_2772_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_2779_, lean_object* v_00_u03c3_2780_, lean_object* v_00_u03b1_2781_, lean_object* v_00_u03b2_2782_, lean_object* v_f_2783_, lean_object* v_keys_2784_, lean_object* v_vals_2785_, lean_object* v_heq_2786_, lean_object* v_i_2787_, lean_object* v_acc_2788_){
_start:
{
lean_object* v___x_2789_; 
v___x_2789_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2783_, v_keys_2784_, v_vals_2785_, v_i_2787_, v_acc_2788_);
return v___x_2789_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03c3_2790_, lean_object* v_00_u03c3_2791_, lean_object* v_00_u03b1_2792_, lean_object* v_00_u03b2_2793_, lean_object* v_f_2794_, lean_object* v_keys_2795_, lean_object* v_vals_2796_, lean_object* v_heq_2797_, lean_object* v_i_2798_, lean_object* v_acc_2799_){
_start:
{
lean_object* v_res_2800_; 
v_res_2800_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Parser_getSyntaxNodeKindCategories_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_2790_, v_00_u03c3_2791_, v_00_u03b1_2792_, v_00_u03b2_2793_, v_f_2794_, v_keys_2795_, v_vals_2796_, v_heq_2797_, v_i_2798_, v_acc_2799_);
lean_dec_ref(v_vals_2796_);
lean_dec_ref(v_keys_2795_);
return v_res_2800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addParserCategory(lean_object* v_env_2801_, lean_object* v_catName_2802_, lean_object* v_declName_2803_, uint8_t v_behavior_2804_){
_start:
{
uint8_t v___x_2805_; 
v___x_2805_ = l_Lean_Parser_isParserCategory(v_env_2801_, v_catName_2802_);
if (v___x_2805_ == 0)
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2806_ = l_Lean_Parser_parserExtension;
v___x_2807_ = lean_alloc_ctor(2, 2, 1);
lean_ctor_set(v___x_2807_, 0, v_catName_2802_);
lean_ctor_set(v___x_2807_, 1, v_declName_2803_);
lean_ctor_set_uint8(v___x_2807_, sizeof(void*)*2, v_behavior_2804_);
v___x_2808_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v___x_2806_, v_env_2801_, v___x_2807_);
v___x_2809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
return v___x_2809_;
}
else
{
lean_object* v___x_2810_; 
lean_dec(v_declName_2803_);
lean_dec_ref(v_env_2801_);
v___x_2810_ = l___private_Lean_Parser_Extension_0__Lean_Parser_throwParserCategoryAlreadyDefined___redArg(v_catName_2802_);
return v___x_2810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addParserCategory___boxed(lean_object* v_env_2811_, lean_object* v_catName_2812_, lean_object* v_declName_2813_, lean_object* v_behavior_2814_){
_start:
{
uint8_t v_behavior_boxed_2815_; lean_object* v_res_2816_; 
v_behavior_boxed_2815_ = lean_unbox(v_behavior_2814_);
v_res_2816_ = l_Lean_Parser_addParserCategory(v_env_2811_, v_catName_2812_, v_declName_2813_, v_behavior_boxed_2815_);
return v_res_2816_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_leadingIdentBehavior(lean_object* v_env_2817_, lean_object* v_catName_2818_){
_start:
{
lean_object* v___x_2819_; lean_object* v_ext_2820_; lean_object* v_toEnvExtension_2821_; lean_object* v_asyncMode_2822_; lean_object* v___x_2823_; uint8_t v___x_2824_; lean_object* v___x_2825_; lean_object* v_categories_2826_; lean_object* v___x_2827_; 
v___x_2819_ = l_Lean_Parser_parserExtension;
v_ext_2820_ = lean_ctor_get(v___x_2819_, 1);
v_toEnvExtension_2821_ = lean_ctor_get(v_ext_2820_, 0);
v_asyncMode_2822_ = lean_ctor_get(v_toEnvExtension_2821_, 2);
v___x_2823_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2824_ = 0;
v___x_2825_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2823_, v___x_2819_, v_env_2817_, v_asyncMode_2822_, v___x_2824_);
v_categories_2826_ = lean_ctor_get(v___x_2825_, 2);
lean_inc_ref(v_categories_2826_);
lean_dec(v___x_2825_);
v___x_2827_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_2826_, v_catName_2818_);
lean_dec_ref(v_categories_2826_);
if (!lean_is_scalar(v___x_2827_))
{
lean_object* v_val_2829_; uint8_t v_behavior_2830_; 
v_val_2829_ = lean_ctor_get(v___x_2827_, 0);
lean_inc(v_val_2829_);
lean_dec_ref_known(v___x_2827_, 1);
v_behavior_2830_ = lean_ctor_get_uint8(v_val_2829_, sizeof(void*)*3);
lean_dec(v_val_2829_);
return v_behavior_2830_;
}
else
{
uint8_t v___x_2828_; 
v___x_2828_ = 0;
return v___x_2828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingIdentBehavior___boxed(lean_object* v_env_2831_, lean_object* v_catName_2832_){
_start:
{
uint8_t v_res_2833_; lean_object* v_r_2834_; 
v_res_2833_ = l_Lean_Parser_leadingIdentBehavior(v_env_2831_, v_catName_2832_);
lean_dec(v_catName_2832_);
lean_dec_ref(v_env_2831_);
v_r_2834_ = lean_box(v_res_2833_);
return v_r_2834_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Parser_evalParserConst_spec__0(lean_object* v_x_2835_, lean_object* v_x_2836_){
_start:
{
if (!lean_is_scalar(v_x_2836_))
{
lean_object* v_head_2837_; lean_object* v_tail_2838_; lean_object* v___x_2839_; 
v_head_2837_ = lean_ctor_get(v_x_2836_, 0);
lean_inc_n(v_head_2837_, 2);
v_tail_2838_ = lean_ctor_get(v_x_2836_, 1);
lean_inc(v_tail_2838_);
lean_dec_ref_known(v_x_2836_, 2);
v___x_2839_ = l_Lean_Data_Trie_insert___redArg(v_x_2835_, v_head_2837_, v_head_2837_);
lean_dec(v_head_2837_);
v_x_2835_ = v___x_2839_;
v_x_2836_ = v_tail_2838_;
goto _start;
}
else
{
return v_x_2835_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalParserConst___lam__0(lean_object* v_info_2841_, lean_object* v_ctx_2842_){
_start:
{
lean_object* v_toInputContext_2843_; lean_object* v_toParserModuleContext_2844_; lean_object* v_toCacheableParserContext_2845_; lean_object* v_tokens_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2857_; 
v_toInputContext_2843_ = lean_ctor_get(v_ctx_2842_, 0);
v_toParserModuleContext_2844_ = lean_ctor_get(v_ctx_2842_, 1);
v_toCacheableParserContext_2845_ = lean_ctor_get(v_ctx_2842_, 2);
v_tokens_2846_ = lean_ctor_get(v_ctx_2842_, 3);
v_isSharedCheck_2857_ = !lean_is_exclusive(v_ctx_2842_);
if (v_isSharedCheck_2857_ == 0)
{
v___x_2848_ = v_ctx_2842_;
v_isShared_2849_ = v_isSharedCheck_2857_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_tokens_2846_);
lean_inc(v_toCacheableParserContext_2845_);
lean_inc(v_toParserModuleContext_2844_);
lean_inc(v_toInputContext_2843_);
lean_dec(v_ctx_2842_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2857_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v_collectTokens_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2855_; 
v_collectTokens_2850_ = lean_ctor_get(v_info_2841_, 0);
lean_inc_ref(v_collectTokens_2850_);
lean_dec_ref(v_info_2841_);
v___x_2851_ = lean_box(0);
v___x_2852_ = lean_apply_1(v_collectTokens_2850_, v___x_2851_);
v___x_2853_ = l_List_foldl___at___00Lean_Parser_evalParserConst_spec__0(v_tokens_2846_, v___x_2852_);
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 3, v___x_2853_);
v___x_2855_ = v___x_2848_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v_toInputContext_2843_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_toParserModuleContext_2844_);
lean_ctor_set(v_reuseFailAlloc_2856_, 2, v_toCacheableParserContext_2845_);
lean_ctor_set(v_reuseFailAlloc_2856_, 3, v___x_2853_);
v___x_2855_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
return v___x_2855_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalParserConst(lean_object* v_declName_2858_, lean_object* v_evalFallback_x3f_2859_, lean_object* v_ctx_2860_, lean_object* v_s_2861_){
_start:
{
lean_object* v_toParserModuleContext_2862_; lean_object* v_env_2863_; lean_object* v_options_2864_; lean_object* v___x_2865_; lean_object* v_ext_2866_; lean_object* v_toEnvExtension_2867_; lean_object* v_asyncMode_2868_; lean_object* v___x_2869_; uint8_t v___x_2870_; lean_object* v___x_2871_; lean_object* v_categories_2872_; lean_object* v_aliases_2873_; lean_object* v___x_2874_; 
v_toParserModuleContext_2862_ = lean_ctor_get(v_ctx_2860_, 1);
v_env_2863_ = lean_ctor_get(v_toParserModuleContext_2862_, 0);
v_options_2864_ = lean_ctor_get(v_toParserModuleContext_2862_, 1);
v___x_2865_ = l_Lean_Parser_parserExtension;
v_ext_2866_ = lean_ctor_get(v___x_2865_, 1);
v_toEnvExtension_2867_ = lean_ctor_get(v_ext_2866_, 0);
v_asyncMode_2868_ = lean_ctor_get(v_toEnvExtension_2867_, 2);
v___x_2869_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_2870_ = 0;
v___x_2871_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2869_, v___x_2865_, v_env_2863_, v_asyncMode_2868_, v___x_2870_);
v_categories_2872_ = lean_ctor_get(v___x_2871_, 2);
lean_inc_ref(v_categories_2872_);
v_aliases_2873_ = lean_ctor_get(v___x_2871_, 3);
lean_inc(v_aliases_2873_);
lean_dec(v___x_2871_);
lean_inc_ref(v_options_2864_);
lean_inc_ref(v_env_2863_);
v___x_2874_ = l_Lean_Parser_mkParserOfConstantCore(v_env_2863_, v_options_2864_, v_aliases_2873_, v_categories_2872_, v_declName_2858_);
if (lean_ptr_tag(v___x_2874_) == 0)
{
if (lean_obj_tag(v_evalFallback_x3f_2859_) == 1)
{
lean_object* v_val_2875_; lean_object* v___x_2876_; 
lean_dec_ref_known(v___x_2874_, 1);
v_val_2875_ = lean_ctor_get(v_evalFallback_x3f_2859_, 0);
lean_inc(v_val_2875_);
lean_dec_ref_known(v_evalFallback_x3f_2859_, 1);
v___x_2876_ = lean_apply_2(v_val_2875_, v_ctx_2860_, v_s_2861_);
return v___x_2876_;
}
else
{
lean_object* v_a_2877_; lean_object* v___x_2878_; uint8_t v___x_2879_; lean_object* v___x_2880_; 
lean_dec_ref(v_ctx_2860_);
lean_dec(v_evalFallback_x3f_2859_);
v_a_2877_ = lean_ctor_get(v___x_2874_, 0);
lean_inc(v_a_2877_);
lean_dec_ref_known(v___x_2874_, 1);
v___x_2878_ = lean_box(0);
v___x_2879_ = 1;
v___x_2880_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2861_, v_a_2877_, v___x_2878_, v___x_2879_);
return v___x_2880_;
}
}
else
{
lean_object* v_a_2881_; lean_object* v_snd_2882_; lean_object* v_info_2883_; lean_object* v_fn_2884_; lean_object* v___f_2885_; lean_object* v___x_2886_; 
lean_dec(v_evalFallback_x3f_2859_);
v_a_2881_ = lean_ctor_get(v___x_2874_, 0);
lean_inc(v_a_2881_);
lean_dec_ref_known(v___x_2874_, 1);
v_snd_2882_ = lean_ctor_get(v_a_2881_, 1);
lean_inc(v_snd_2882_);
lean_dec(v_a_2881_);
v_info_2883_ = lean_ctor_get(v_snd_2882_, 0);
lean_inc_ref(v_info_2883_);
v_fn_2884_ = lean_ctor_get(v_snd_2882_, 1);
lean_inc_ref(v_fn_2884_);
lean_dec(v_snd_2882_);
v___f_2885_ = lean_alloc_closure((void*)(l_Lean_Parser_evalParserConst___lam__0), 2, 1);
lean_closure_set(v___f_2885_, 0, v_info_2883_);
v___x_2886_ = l_Lean_Parser_adaptUncacheableContextFn(v___f_2885_, v_fn_2884_, v_ctx_2860_, v_s_2861_);
return v___x_2886_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0(lean_object* v_name_2887_, lean_object* v_decl_2888_, lean_object* v_ref_2889_){
_start:
{
lean_object* v_defValue_2891_; lean_object* v_descr_2892_; lean_object* v_deprecation_x3f_2893_; lean_object* v___x_2894_; uint8_t v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; 
v_defValue_2891_ = lean_ctor_get(v_decl_2888_, 0);
v_descr_2892_ = lean_ctor_get(v_decl_2888_, 1);
v_deprecation_x3f_2893_ = lean_ctor_get(v_decl_2888_, 2);
v___x_2894_ = lean_alloc_ctor(1, 0, 1);
v___x_2895_ = lean_unbox(v_defValue_2891_);
lean_ctor_set_uint8(v___x_2894_, 0, v___x_2895_);
lean_inc(v_deprecation_x3f_2893_);
lean_inc_ref(v_descr_2892_);
lean_inc_n(v_name_2887_, 2);
v___x_2896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2896_, 0, v_name_2887_);
lean_ctor_set(v___x_2896_, 1, v_ref_2889_);
lean_ctor_set(v___x_2896_, 2, v___x_2894_);
lean_ctor_set(v___x_2896_, 3, v_descr_2892_);
lean_ctor_set(v___x_2896_, 4, v_deprecation_x3f_2893_);
v___x_2897_ = lean_register_option(v_name_2887_, v___x_2896_);
if (lean_ptr_tag(v___x_2897_) == 0)
{
lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2905_; 
v_isSharedCheck_2905_ = !lean_is_exclusive(v___x_2897_);
if (v_isSharedCheck_2905_ == 0)
{
lean_object* v_unused_2906_; 
v_unused_2906_ = lean_ctor_get(v___x_2897_, 0);
lean_dec(v_unused_2906_);
v___x_2899_ = v___x_2897_;
v_isShared_2900_ = v_isSharedCheck_2905_;
goto v_resetjp_2898_;
}
else
{
lean_dec(v___x_2897_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2905_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v___x_2901_; lean_object* v___x_2903_; 
lean_inc(v_defValue_2891_);
v___x_2901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2901_, 0, v_name_2887_);
lean_ctor_set(v___x_2901_, 1, v_defValue_2891_);
if (v_isShared_2900_ == 0)
{
lean_ctor_set(v___x_2899_, 0, v___x_2901_);
v___x_2903_ = v___x_2899_;
goto v_reusejp_2902_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v___x_2901_);
v___x_2903_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2902_;
}
v_reusejp_2902_:
{
return v___x_2903_;
}
}
}
else
{
lean_object* v_a_2907_; lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2914_; 
lean_dec(v_name_2887_);
v_a_2907_ = lean_ctor_get(v___x_2897_, 0);
v_isSharedCheck_2914_ = !lean_is_exclusive(v___x_2897_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2909_ = v___x_2897_;
v_isShared_2910_ = v_isSharedCheck_2914_;
goto v_resetjp_2908_;
}
else
{
lean_inc(v_a_2907_);
lean_dec(v___x_2897_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2914_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2912_; 
if (v_isShared_2910_ == 0)
{
v___x_2912_ = v___x_2909_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2913_; 
v_reuseFailAlloc_2913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2913_, 0, v_a_2907_);
v___x_2912_ = v_reuseFailAlloc_2913_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
return v___x_2912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_2915_, lean_object* v_decl_2916_, lean_object* v_ref_2917_, lean_object* v_a_2918_){
_start:
{
lean_object* v_res_2919_; 
v_res_2919_ = l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0(v_name_2915_, v_decl_2916_, v_ref_2917_);
lean_dec_ref(v_decl_2916_);
return v_res_2919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; 
v___x_2937_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_));
v___x_2938_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_));
v___x_2939_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_));
v___x_2940_ = l_Lean_Option_register___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4__spec__0(v___x_2937_, v___x_2938_, v___x_2939_);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4____boxed(lean_object* v_a_2941_){
_start:
{
lean_object* v_res_2942_; 
v_res_2942_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_();
return v_res_2942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(lean_object* v_o_2946_, lean_object* v_k_2947_, uint8_t v_v_2948_){
_start:
{
lean_object* v_map_2949_; uint8_t v_hasTrace_2950_; lean_object* v___x_2952_; uint8_t v_isShared_2953_; uint8_t v_isSharedCheck_2964_; 
v_map_2949_ = lean_ctor_get(v_o_2946_, 0);
v_hasTrace_2950_ = lean_ctor_get_uint8(v_o_2946_, sizeof(void*)*1);
v_isSharedCheck_2964_ = !lean_is_exclusive(v_o_2946_);
if (v_isSharedCheck_2964_ == 0)
{
v___x_2952_ = v_o_2946_;
v_isShared_2953_ = v_isSharedCheck_2964_;
goto v_resetjp_2951_;
}
else
{
lean_inc(v_map_2949_);
lean_dec(v_o_2946_);
v___x_2952_ = lean_box(0);
v_isShared_2953_ = v_isSharedCheck_2964_;
goto v_resetjp_2951_;
}
v_resetjp_2951_:
{
lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___x_2954_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2954_, 0, v_v_2948_);
lean_inc(v_k_2947_);
v___x_2955_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_2947_, v___x_2954_, v_map_2949_);
if (v_hasTrace_2950_ == 0)
{
lean_object* v___x_2956_; uint8_t v___x_2957_; lean_object* v___x_2959_; 
v___x_2956_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__1));
v___x_2957_ = l_Lean_Name_isPrefixOf(v___x_2956_, v_k_2947_);
lean_dec(v_k_2947_);
if (v_isShared_2953_ == 0)
{
lean_ctor_set(v___x_2952_, 0, v___x_2955_);
v___x_2959_ = v___x_2952_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v___x_2955_);
v___x_2959_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2958_;
}
v_reusejp_2958_:
{
lean_ctor_set_uint8(v___x_2959_, sizeof(void*)*1, v___x_2957_);
return v___x_2959_;
}
}
else
{
lean_object* v___x_2962_; 
lean_dec(v_k_2947_);
if (v_isShared_2953_ == 0)
{
lean_ctor_set(v___x_2952_, 0, v___x_2955_);
v___x_2962_ = v___x_2952_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2963_; 
v_reuseFailAlloc_2963_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2963_, 0, v___x_2955_);
lean_ctor_set_uint8(v_reuseFailAlloc_2963_, sizeof(void*)*1, v_hasTrace_2950_);
v___x_2962_ = v_reuseFailAlloc_2963_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
return v___x_2962_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___boxed(lean_object* v_o_2965_, lean_object* v_k_2966_, lean_object* v_v_2967_){
_start:
{
uint8_t v_v_boxed_2968_; lean_object* v_res_2969_; 
v_v_boxed_2968_ = lean_unbox(v_v_2967_);
v_res_2969_ = l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(v_o_2965_, v_k_2966_, v_v_boxed_2968_);
return v_res_2969_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(lean_object* v_opts_2970_, lean_object* v_opt_2971_){
_start:
{
lean_object* v_name_2972_; lean_object* v_defValue_2973_; lean_object* v_map_2974_; lean_object* v___x_2975_; 
v_name_2972_ = lean_ctor_get(v_opt_2971_, 0);
v_defValue_2973_ = lean_ctor_get(v_opt_2971_, 1);
v_map_2974_ = lean_ctor_get(v_opts_2970_, 0);
v___x_2975_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2974_, v_name_2972_);
if (!lean_is_scalar(v___x_2975_))
{
lean_object* v_val_2977_; 
v_val_2977_ = lean_ctor_get(v___x_2975_, 0);
lean_inc(v_val_2977_);
lean_dec_ref_known(v___x_2975_, 1);
if (lean_obj_tag(v_val_2977_) == 1)
{
uint8_t v_v_2978_; 
v_v_2978_ = lean_ctor_get_uint8(v_val_2977_, 0);
lean_dec_ref_known(v_val_2977_, 0);
return v_v_2978_;
}
else
{
uint8_t v___x_2979_; 
lean_dec(v_val_2977_);
v___x_2979_ = lean_unbox(v_defValue_2973_);
return v___x_2979_;
}
}
else
{
uint8_t v___x_2976_; 
v___x_2976_ = lean_unbox(v_defValue_2973_);
return v___x_2976_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1___boxed(lean_object* v_opts_2980_, lean_object* v_opt_2981_){
_start:
{
uint8_t v_res_2982_; lean_object* v_r_2983_; 
v_res_2982_ = l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(v_opts_2980_, v_opt_2981_);
lean_dec_ref(v_opt_2981_);
lean_dec_ref(v_opts_2980_);
v_r_2983_ = lean_box(v_res_2982_);
return v_r_2983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__0(uint8_t v_suppressInsideQuot_2989_, lean_object* v_ctx_2990_){
_start:
{
lean_object* v_toParserModuleContext_2991_; lean_object* v_toInputContext_2992_; lean_object* v_toCacheableParserContext_2993_; lean_object* v_tokens_2994_; lean_object* v___x_2996_; uint8_t v_isShared_2997_; uint8_t v_isSharedCheck_3014_; 
v_toParserModuleContext_2991_ = lean_ctor_get(v_ctx_2990_, 1);
v_toInputContext_2992_ = lean_ctor_get(v_ctx_2990_, 0);
v_toCacheableParserContext_2993_ = lean_ctor_get(v_ctx_2990_, 2);
v_tokens_2994_ = lean_ctor_get(v_ctx_2990_, 3);
v_isSharedCheck_3014_ = !lean_is_exclusive(v_ctx_2990_);
if (v_isSharedCheck_3014_ == 0)
{
v___x_2996_ = v_ctx_2990_;
v_isShared_2997_ = v_isSharedCheck_3014_;
goto v_resetjp_2995_;
}
else
{
lean_inc(v_tokens_2994_);
lean_inc(v_toCacheableParserContext_2993_);
lean_inc(v_toParserModuleContext_2991_);
lean_inc(v_toInputContext_2992_);
lean_dec(v_ctx_2990_);
v___x_2996_ = lean_box(0);
v_isShared_2997_ = v_isSharedCheck_3014_;
goto v_resetjp_2995_;
}
v_resetjp_2995_:
{
lean_object* v_env_2998_; lean_object* v_options_2999_; lean_object* v_currNamespace_3000_; lean_object* v_openDecls_3001_; lean_object* v___x_3003_; uint8_t v_isShared_3004_; uint8_t v_isSharedCheck_3013_; 
v_env_2998_ = lean_ctor_get(v_toParserModuleContext_2991_, 0);
v_options_2999_ = lean_ctor_get(v_toParserModuleContext_2991_, 1);
v_currNamespace_3000_ = lean_ctor_get(v_toParserModuleContext_2991_, 2);
v_openDecls_3001_ = lean_ctor_get(v_toParserModuleContext_2991_, 3);
v_isSharedCheck_3013_ = !lean_is_exclusive(v_toParserModuleContext_2991_);
if (v_isSharedCheck_3013_ == 0)
{
v___x_3003_ = v_toParserModuleContext_2991_;
v_isShared_3004_ = v_isSharedCheck_3013_;
goto v_resetjp_3002_;
}
else
{
lean_inc(v_openDecls_3001_);
lean_inc(v_currNamespace_3000_);
lean_inc(v_options_2999_);
lean_inc(v_env_2998_);
lean_dec(v_toParserModuleContext_2991_);
v___x_3003_ = lean_box(0);
v_isShared_3004_ = v_isSharedCheck_3013_;
goto v_resetjp_3002_;
}
v_resetjp_3002_:
{
lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3008_; 
v___x_3005_ = ((lean_object*)(l_Lean_Parser_evalInsideQuot___lam__0___closed__2));
v___x_3006_ = l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(v_options_2999_, v___x_3005_, v_suppressInsideQuot_2989_);
if (v_isShared_3004_ == 0)
{
lean_ctor_set(v___x_3003_, 1, v___x_3006_);
v___x_3008_ = v___x_3003_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3012_; 
v_reuseFailAlloc_3012_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3012_, 0, v_env_2998_);
lean_ctor_set(v_reuseFailAlloc_3012_, 1, v___x_3006_);
lean_ctor_set(v_reuseFailAlloc_3012_, 2, v_currNamespace_3000_);
lean_ctor_set(v_reuseFailAlloc_3012_, 3, v_openDecls_3001_);
v___x_3008_ = v_reuseFailAlloc_3012_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
lean_object* v___x_3010_; 
if (v_isShared_2997_ == 0)
{
lean_ctor_set(v___x_2996_, 1, v___x_3008_);
v___x_3010_ = v___x_2996_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v_toInputContext_2992_);
lean_ctor_set(v_reuseFailAlloc_3011_, 1, v___x_3008_);
lean_ctor_set(v_reuseFailAlloc_3011_, 2, v_toCacheableParserContext_2993_);
lean_ctor_set(v_reuseFailAlloc_3011_, 3, v_tokens_2994_);
v___x_3010_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
return v___x_3010_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__0___boxed(lean_object* v_suppressInsideQuot_3015_, lean_object* v_ctx_3016_){
_start:
{
uint8_t v_suppressInsideQuot_boxed_3017_; lean_object* v_res_3018_; 
v_suppressInsideQuot_boxed_3017_ = lean_unbox(v_suppressInsideQuot_3015_);
v_res_3018_ = l_Lean_Parser_evalInsideQuot___lam__0(v_suppressInsideQuot_boxed_3017_, v_ctx_3016_);
return v_res_3018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot___lam__1(lean_object* v_fn_3019_, lean_object* v_declName_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_){
_start:
{
lean_object* v_toCacheableParserContext_3023_; lean_object* v_toParserModuleContext_3024_; lean_object* v_quotDepth_3025_; uint8_t v_suppressInsideQuot_3026_; lean_object* v___x_3027_; uint8_t v___x_3028_; 
v_toCacheableParserContext_3023_ = lean_ctor_get(v___y_3021_, 2);
v_toParserModuleContext_3024_ = lean_ctor_get(v___y_3021_, 1);
v_quotDepth_3025_ = lean_ctor_get(v_toCacheableParserContext_3023_, 1);
v_suppressInsideQuot_3026_ = lean_ctor_get_uint8(v_toCacheableParserContext_3023_, sizeof(void*)*4);
v___x_3027_ = lean_unsigned_to_nat(0u);
v___x_3028_ = lean_nat_dec_lt(v___x_3027_, v_quotDepth_3025_);
if (v___x_3028_ == 0)
{
lean_object* v___x_3029_; 
lean_dec(v_declName_3020_);
v___x_3029_ = lean_apply_2(v_fn_3019_, v___y_3021_, v___y_3022_);
return v___x_3029_;
}
else
{
if (v_suppressInsideQuot_3026_ == 0)
{
lean_object* v_env_3030_; lean_object* v_options_3031_; lean_object* v___x_3032_; uint8_t v___x_3033_; 
v_env_3030_ = lean_ctor_get(v_toParserModuleContext_3024_, 0);
v_options_3031_ = lean_ctor_get(v_toParserModuleContext_3024_, 1);
v___x_3032_ = l_Lean_Parser_internal_parseQuotWithCurrentStage;
v___x_3033_ = l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(v_options_3031_, v___x_3032_);
if (v___x_3033_ == 0)
{
lean_object* v___x_3034_; 
lean_dec(v_declName_3020_);
v___x_3034_ = lean_apply_2(v_fn_3019_, v___y_3021_, v___y_3022_);
return v___x_3034_;
}
else
{
uint8_t v___x_3035_; 
v___x_3035_ = l_Lean_Environment_contains(v_env_3030_, v_declName_3020_, v___x_3033_);
if (v___x_3035_ == 0)
{
lean_object* v___x_3036_; 
lean_dec(v_declName_3020_);
v___x_3036_ = lean_apply_2(v_fn_3019_, v___y_3021_, v___y_3022_);
return v___x_3036_;
}
else
{
lean_object* v___x_3037_; lean_object* v___f_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3037_ = lean_box(v_suppressInsideQuot_3026_);
v___f_3038_ = lean_alloc_closure((void*)(l_Lean_Parser_evalInsideQuot___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3038_, 0, v___x_3037_);
v___x_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3039_, 0, v_fn_3019_);
v___x_3040_ = lean_alloc_closure((void*)(l_Lean_Parser_evalParserConst), 4, 2);
lean_closure_set(v___x_3040_, 0, v_declName_3020_);
lean_closure_set(v___x_3040_, 1, v___x_3039_);
v___x_3041_ = l_Lean_Parser_adaptUncacheableContextFn(v___f_3038_, v___x_3040_, v___y_3021_, v___y_3022_);
return v___x_3041_;
}
}
}
else
{
lean_object* v___x_3042_; 
lean_dec(v_declName_3020_);
v___x_3042_ = lean_apply_2(v_fn_3019_, v___y_3021_, v___y_3022_);
return v___x_3042_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_evalInsideQuot(lean_object* v_declName_3043_, lean_object* v_p_3044_){
_start:
{
lean_object* v_info_3045_; lean_object* v_fn_3046_; lean_object* v___x_3048_; uint8_t v_isShared_3049_; uint8_t v_isSharedCheck_3054_; 
v_info_3045_ = lean_ctor_get(v_p_3044_, 0);
v_fn_3046_ = lean_ctor_get(v_p_3044_, 1);
v_isSharedCheck_3054_ = !lean_is_exclusive(v_p_3044_);
if (v_isSharedCheck_3054_ == 0)
{
v___x_3048_ = v_p_3044_;
v_isShared_3049_ = v_isSharedCheck_3054_;
goto v_resetjp_3047_;
}
else
{
lean_inc(v_fn_3046_);
lean_inc(v_info_3045_);
lean_dec(v_p_3044_);
v___x_3048_ = lean_box(0);
v_isShared_3049_ = v_isSharedCheck_3054_;
goto v_resetjp_3047_;
}
v_resetjp_3047_:
{
lean_object* v___f_3050_; lean_object* v___x_3052_; 
v___f_3050_ = lean_alloc_closure((void*)(l_Lean_Parser_evalInsideQuot___lam__1), 4, 2);
lean_closure_set(v___f_3050_, 0, v_fn_3046_);
lean_closure_set(v___f_3050_, 1, v_declName_3043_);
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 1, v___f_3050_);
v___x_3052_ = v___x_3048_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3053_; 
v_reuseFailAlloc_3053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3053_, 0, v_info_3045_);
lean_ctor_set(v_reuseFailAlloc_3053_, 1, v___f_3050_);
v___x_3052_ = v_reuseFailAlloc_3053_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
return v___x_3052_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinParser(lean_object* v_catName_3055_, lean_object* v_declName_3056_, uint8_t v_leading_3057_, lean_object* v_p_3058_, lean_object* v_prio_3059_){
_start:
{
lean_object* v_p_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; 
lean_inc_n(v_declName_3056_, 2);
v_p_3061_ = l_Lean_Parser_evalInsideQuot(v_declName_3056_, v_p_3058_);
v___x_3062_ = l_Lean_Parser_builtinParserCategoriesRef;
v___x_3063_ = lean_st_ref_get(v___x_3062_);
lean_inc_ref(v_p_3061_);
v___x_3064_ = l_Lean_Parser_addParser(v___x_3063_, v_catName_3055_, v_declName_3056_, v_leading_3057_, v_p_3061_, v_prio_3059_);
v___x_3065_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_3064_);
if (lean_ptr_tag(v___x_3065_) == 0)
{
lean_object* v_a_3066_; lean_object* v___x_3067_; lean_object* v_info_3068_; lean_object* v_collectKinds_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; 
v_a_3066_ = lean_ctor_get(v___x_3065_, 0);
lean_inc(v_a_3066_);
lean_dec_ref_known(v___x_3065_, 1);
v___x_3067_ = lean_st_ref_swap(v___x_3062_, v_a_3066_);
lean_dec(v___x_3067_);
v_info_3068_ = lean_ctor_get(v_p_3061_, 0);
lean_inc_ref(v_info_3068_);
lean_dec_ref(v_p_3061_);
v_collectKinds_3069_ = lean_ctor_get(v_info_3068_, 1);
v___x_3070_ = l_Lean_Parser_builtinSyntaxNodeKindSetRef;
v___x_3071_ = lean_st_ref_take(v___x_3070_);
lean_inc_ref(v_collectKinds_3069_);
v___x_3072_ = lean_apply_1(v_collectKinds_3069_, v___x_3071_);
v___x_3073_ = lean_st_ref_put(v___x_3070_, v___x_3072_);
v___x_3074_ = l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens(v_info_3068_, v_declName_3056_);
return v___x_3074_;
}
else
{
lean_object* v_a_3075_; lean_object* v___x_3077_; uint8_t v_isShared_3078_; uint8_t v_isSharedCheck_3082_; 
lean_dec_ref(v_p_3061_);
lean_dec(v_declName_3056_);
v_a_3075_ = lean_ctor_get(v___x_3065_, 0);
v_isSharedCheck_3082_ = !lean_is_exclusive(v___x_3065_);
if (v_isSharedCheck_3082_ == 0)
{
v___x_3077_ = v___x_3065_;
v_isShared_3078_ = v_isSharedCheck_3082_;
goto v_resetjp_3076_;
}
else
{
lean_inc(v_a_3075_);
lean_dec(v___x_3065_);
v___x_3077_ = lean_box(0);
v_isShared_3078_ = v_isSharedCheck_3082_;
goto v_resetjp_3076_;
}
v_resetjp_3076_:
{
lean_object* v___x_3080_; 
if (v_isShared_3078_ == 0)
{
v___x_3080_ = v___x_3077_;
goto v_reusejp_3079_;
}
else
{
lean_object* v_reuseFailAlloc_3081_; 
v_reuseFailAlloc_3081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3081_, 0, v_a_3075_);
v___x_3080_ = v_reuseFailAlloc_3081_;
goto v_reusejp_3079_;
}
v_reusejp_3079_:
{
return v___x_3080_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinParser___boxed(lean_object* v_catName_3083_, lean_object* v_declName_3084_, lean_object* v_leading_3085_, lean_object* v_p_3086_, lean_object* v_prio_3087_, lean_object* v_a_3088_){
_start:
{
uint8_t v_leading_boxed_3089_; lean_object* v_res_3090_; 
v_leading_boxed_3089_ = lean_unbox(v_leading_3085_);
v_res_3090_ = l_Lean_Parser_addBuiltinParser(v_catName_3083_, v_declName_3084_, v_leading_boxed_3089_, v_p_3086_, v_prio_3087_);
return v_res_3090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinLeadingParser(lean_object* v_catName_3091_, lean_object* v_declName_3092_, lean_object* v_p_3093_, lean_object* v_prio_3094_){
_start:
{
uint8_t v___x_3096_; lean_object* v___x_3097_; 
v___x_3096_ = 1;
v___x_3097_ = l_Lean_Parser_addBuiltinParser(v_catName_3091_, v_declName_3092_, v___x_3096_, v_p_3093_, v_prio_3094_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinLeadingParser___boxed(lean_object* v_catName_3098_, lean_object* v_declName_3099_, lean_object* v_p_3100_, lean_object* v_prio_3101_, lean_object* v_a_3102_){
_start:
{
lean_object* v_res_3103_; 
v_res_3103_ = l_Lean_Parser_addBuiltinLeadingParser(v_catName_3098_, v_declName_3099_, v_p_3100_, v_prio_3101_);
return v_res_3103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinTrailingParser(lean_object* v_catName_3104_, lean_object* v_declName_3105_, lean_object* v_p_3106_, lean_object* v_prio_3107_){
_start:
{
uint8_t v___x_3109_; lean_object* v___x_3110_; 
v___x_3109_ = 0;
v___x_3110_ = l_Lean_Parser_addBuiltinParser(v_catName_3104_, v_declName_3105_, v___x_3109_, v_p_3106_, v_prio_3107_);
return v___x_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addBuiltinTrailingParser___boxed(lean_object* v_catName_3111_, lean_object* v_declName_3112_, lean_object* v_p_3113_, lean_object* v_prio_3114_, lean_object* v_a_3115_){
_start:
{
lean_object* v_res_3116_; 
v_res_3116_ = l_Lean_Parser_addBuiltinTrailingParser(v_catName_3111_, v_declName_3112_, v_p_3113_, v_prio_3114_);
return v_res_3116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkCategoryAntiquotParser(lean_object* v_kind_3117_){
_start:
{
uint8_t v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; 
v___x_3118_ = 1;
lean_inc(v_kind_3117_);
v___x_3119_ = l_Lean_Name_toString(v_kind_3117_, v___x_3118_);
v___x_3120_ = l_Lean_Parser_mkAntiquot(v___x_3119_, v_kind_3117_, v___x_3118_, v___x_3118_);
return v___x_3120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_mkCategoryAntiquotParserFn(lean_object* v_kind_3121_, lean_object* v_a_3122_, lean_object* v_a_3123_){
_start:
{
lean_object* v___x_3124_; lean_object* v_fn_3125_; lean_object* v___x_3126_; 
v___x_3124_ = l_Lean_Parser_mkCategoryAntiquotParser(v_kind_3121_);
v_fn_3125_ = lean_ctor_get(v___x_3124_, 1);
lean_inc_ref(v_fn_3125_);
lean_dec_ref(v___x_3124_);
v___x_3126_ = lean_apply_2(v_fn_3125_, v_a_3122_, v_a_3123_);
return v___x_3126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnImpl___lam__0(lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_){
_start:
{
lean_object* v___x_3130_; lean_object* v_fn_3131_; lean_object* v___x_3132_; 
v___x_3130_ = l_Lean_Parser_mkCategoryAntiquotParser(v___y_3127_);
v_fn_3131_ = lean_ctor_get(v___x_3130_, 1);
lean_inc_ref(v_fn_3131_);
lean_dec_ref(v___x_3130_);
v___x_3132_ = lean_apply_2(v_fn_3131_, v___y_3128_, v___y_3129_);
return v___x_3132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnImpl(lean_object* v_catName_3141_, lean_object* v_ctx_3142_, lean_object* v_s_3143_){
_start:
{
lean_object* v___x_3144_; lean_object* v___x_3145_; uint8_t v___x_3146_; uint8_t v___x_3147_; lean_object* v___y_3149_; 
v___x_3144_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3145_ = ((lean_object*)(l_Lean_Parser_categoryParserFnImpl___closed__1));
v___x_3146_ = lean_name_eq(v_catName_3141_, v___x_3145_);
v___x_3147_ = 1;
if (v___x_3146_ == 0)
{
v___y_3149_ = v_catName_3141_;
goto v___jp_3148_;
}
else
{
lean_object* v___x_3172_; 
lean_dec(v_catName_3141_);
v___x_3172_ = ((lean_object*)(l_Lean_Parser_categoryParserFnImpl___closed__5));
v___y_3149_ = v___x_3172_;
goto v___jp_3148_;
}
v___jp_3148_:
{
lean_object* v_toParserModuleContext_3150_; lean_object* v_env_3151_; lean_object* v___x_3152_; lean_object* v_ext_3153_; lean_object* v_toEnvExtension_3154_; lean_object* v_asyncMode_3155_; uint8_t v___x_3156_; lean_object* v___x_3157_; lean_object* v_categories_3158_; lean_object* v___x_3159_; 
v_toParserModuleContext_3150_ = lean_ctor_get(v_ctx_3142_, 1);
v_env_3151_ = lean_ctor_get(v_toParserModuleContext_3150_, 0);
v___x_3152_ = l_Lean_Parser_parserExtension;
v_ext_3153_ = lean_ctor_get(v___x_3152_, 1);
v_toEnvExtension_3154_ = lean_ctor_get(v_ext_3153_, 0);
v_asyncMode_3155_ = lean_ctor_get(v_toEnvExtension_3154_, 2);
v___x_3156_ = 0;
v___x_3157_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3144_, v___x_3152_, v_env_3151_, v_asyncMode_3155_, v___x_3156_);
v_categories_3158_ = lean_ctor_get(v___x_3157_, 2);
lean_inc_ref(v_categories_3158_);
lean_dec(v___x_3157_);
v___x_3159_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Parser_addLeadingParser_spec__0___redArg(v_categories_3158_, v___y_3149_);
lean_dec_ref(v_categories_3158_);
if (!lean_is_scalar(v___x_3159_))
{
lean_object* v_val_3167_; lean_object* v_tables_3168_; uint8_t v_behavior_3169_; lean_object* v___f_3170_; lean_object* v___x_3171_; 
v_val_3167_ = lean_ctor_get(v___x_3159_, 0);
lean_inc(v_val_3167_);
lean_dec_ref_known(v___x_3159_, 1);
v_tables_3168_ = lean_ctor_get(v_val_3167_, 2);
lean_inc_ref(v_tables_3168_);
v_behavior_3169_ = lean_ctor_get_uint8(v_val_3167_, sizeof(void*)*3);
lean_dec(v_val_3167_);
lean_inc(v___y_3149_);
v___f_3170_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParserFnImpl___lam__0), 3, 1);
lean_closure_set(v___f_3170_, 0, v___y_3149_);
v___x_3171_ = l_Lean_Parser_prattParser(v___y_3149_, v_tables_3168_, v_behavior_3169_, v___f_3170_, v_ctx_3142_, v_s_3143_);
return v___x_3171_;
}
else
{
lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
lean_dec_ref(v_ctx_3142_);
v___x_3160_ = ((lean_object*)(l_Lean_Parser_categoryParserFnImpl___closed__2));
v___x_3161_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_3149_, v___x_3147_);
v___x_3162_ = lean_string_append(v___x_3160_, v___x_3161_);
lean_dec_ref(v___x_3161_);
v___x_3163_ = ((lean_object*)(l_Lean_Parser_categoryParserFnImpl___closed__3));
v___x_3164_ = lean_string_append(v___x_3162_, v___x_3163_);
v___x_3165_ = lean_box(0);
v___x_3166_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_3143_, v___x_3164_, v___x_3165_, v___x_3147_);
return v___x_3166_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; 
v___x_3175_ = l_Lean_Parser_categoryParserFnRef;
v___x_3176_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_));
v___x_3177_ = lean_box(0);
v___x_3178_ = lean_st_ref_swap(v___x_3175_, v___x_3176_);
lean_dec(v___x_3178_);
v___x_3179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3179_, 0, v___x_3177_);
return v___x_3179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2____boxed(lean_object* v_a_3180_){
_start:
{
lean_object* v_res_3181_; 
v_res_3181_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_();
return v_res_3181_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3182_; lean_object* v___x_3183_; 
v___x_3182_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
v___x_3183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3183_, 0, v___x_3182_);
return v___x_3183_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_3184_; lean_object* v___x_3185_; 
v___x_3184_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__0);
v___x_3185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3185_, 0, v___x_3184_);
lean_ctor_set(v___x_3185_, 1, v___x_3184_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(lean_object* v_ext_3186_, lean_object* v_b_3187_, uint8_t v_kind_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_){
_start:
{
lean_object* v_toCold_3192_; lean_object* v_currNamespace_3193_; lean_object* v___x_3194_; lean_object* v_env_3195_; lean_object* v_nextMacroScope_3196_; lean_object* v_ngen_3197_; lean_object* v_auxDeclNGen_3198_; lean_object* v_traceState_3199_; lean_object* v_recordedDeps_3200_; lean_object* v_messages_3201_; lean_object* v_infoState_3202_; lean_object* v_snapshotTasks_3203_; lean_object* v___x_3205_; uint8_t v_isShared_3206_; uint8_t v_isSharedCheck_3215_; 
v_toCold_3192_ = lean_ctor_get(v___y_3189_, 0);
v_currNamespace_3193_ = lean_ctor_get(v_toCold_3192_, 4);
v___x_3194_ = lean_st_ref_take(v___y_3190_);
v_env_3195_ = lean_ctor_get(v___x_3194_, 0);
v_nextMacroScope_3196_ = lean_ctor_get(v___x_3194_, 1);
v_ngen_3197_ = lean_ctor_get(v___x_3194_, 2);
v_auxDeclNGen_3198_ = lean_ctor_get(v___x_3194_, 3);
v_traceState_3199_ = lean_ctor_get(v___x_3194_, 4);
v_recordedDeps_3200_ = lean_ctor_get(v___x_3194_, 6);
v_messages_3201_ = lean_ctor_get(v___x_3194_, 7);
v_infoState_3202_ = lean_ctor_get(v___x_3194_, 8);
v_snapshotTasks_3203_ = lean_ctor_get(v___x_3194_, 9);
v_isSharedCheck_3215_ = !lean_is_exclusive(v___x_3194_);
if (v_isSharedCheck_3215_ == 0)
{
lean_object* v_unused_3216_; 
v_unused_3216_ = lean_ctor_get(v___x_3194_, 5);
lean_dec(v_unused_3216_);
v___x_3205_ = v___x_3194_;
v_isShared_3206_ = v_isSharedCheck_3215_;
goto v_resetjp_3204_;
}
else
{
lean_inc(v_snapshotTasks_3203_);
lean_inc(v_infoState_3202_);
lean_inc(v_messages_3201_);
lean_inc(v_recordedDeps_3200_);
lean_inc(v_traceState_3199_);
lean_inc(v_auxDeclNGen_3198_);
lean_inc(v_ngen_3197_);
lean_inc(v_nextMacroScope_3196_);
lean_inc(v_env_3195_);
lean_dec(v___x_3194_);
v___x_3205_ = lean_box(0);
v_isShared_3206_ = v_isSharedCheck_3215_;
goto v_resetjp_3204_;
}
v_resetjp_3204_:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3211_; 
v___x_3207_ = lean_box(0);
lean_inc(v_currNamespace_3193_);
v___x_3208_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_3195_, v_ext_3186_, v_b_3187_, v_kind_3188_, v_currNamespace_3193_);
v___x_3209_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1);
if (v_isShared_3206_ == 0)
{
lean_ctor_set(v___x_3205_, 5, v___x_3209_);
lean_ctor_set(v___x_3205_, 0, v___x_3208_);
v___x_3211_ = v___x_3205_;
goto v_reusejp_3210_;
}
else
{
lean_object* v_reuseFailAlloc_3214_; 
v_reuseFailAlloc_3214_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3214_, 0, v___x_3208_);
lean_ctor_set(v_reuseFailAlloc_3214_, 1, v_nextMacroScope_3196_);
lean_ctor_set(v_reuseFailAlloc_3214_, 2, v_ngen_3197_);
lean_ctor_set(v_reuseFailAlloc_3214_, 3, v_auxDeclNGen_3198_);
lean_ctor_set(v_reuseFailAlloc_3214_, 4, v_traceState_3199_);
lean_ctor_set(v_reuseFailAlloc_3214_, 5, v___x_3209_);
lean_ctor_set(v_reuseFailAlloc_3214_, 6, v_recordedDeps_3200_);
lean_ctor_set(v_reuseFailAlloc_3214_, 7, v_messages_3201_);
lean_ctor_set(v_reuseFailAlloc_3214_, 8, v_infoState_3202_);
lean_ctor_set(v_reuseFailAlloc_3214_, 9, v_snapshotTasks_3203_);
v___x_3211_ = v_reuseFailAlloc_3214_;
goto v_reusejp_3210_;
}
v_reusejp_3210_:
{
lean_object* v___x_3212_; lean_object* v___x_3213_; 
v___x_3212_ = lean_st_ref_put(v___y_3190_, v___x_3211_);
v___x_3213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3213_, 0, v___x_3207_);
return v___x_3213_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___boxed(lean_object* v_ext_3217_, lean_object* v_b_3218_, lean_object* v_kind_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_){
_start:
{
uint8_t v_kind_boxed_3223_; lean_object* v_res_3224_; 
v_kind_boxed_3223_ = lean_unbox(v_kind_3219_);
v_res_3224_ = l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(v_ext_3217_, v_b_3218_, v_kind_boxed_3223_, v___y_3220_, v___y_3221_);
lean_dec(v___y_3221_);
lean_dec_ref(v___y_3220_);
return v_res_3224_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1(lean_object* v_00_u03b1_3225_, lean_object* v_00_u03b2_3226_, lean_object* v_00_u03c3_3227_, lean_object* v_ext_3228_, lean_object* v_b_3229_, uint8_t v_kind_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_){
_start:
{
lean_object* v___x_3234_; 
v___x_3234_ = l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(v_ext_3228_, v_b_3229_, v_kind_3230_, v___y_3231_, v___y_3232_);
return v___x_3234_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___boxed(lean_object* v_00_u03b1_3235_, lean_object* v_00_u03b2_3236_, lean_object* v_00_u03c3_3237_, lean_object* v_ext_3238_, lean_object* v_b_3239_, lean_object* v_kind_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_){
_start:
{
uint8_t v_kind_boxed_3244_; lean_object* v_res_3245_; 
v_kind_boxed_3244_ = lean_unbox(v_kind_3240_);
v_res_3245_ = l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1(v_00_u03b1_3235_, v_00_u03b2_3236_, v_00_u03c3_3237_, v_ext_3238_, v_b_3239_, v_kind_boxed_3244_, v___y_3241_, v___y_3242_);
lean_dec(v___y_3242_);
lean_dec_ref(v___y_3241_);
return v_res_3245_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(lean_object* v_x_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_){
_start:
{
if (lean_ptr_tag(v_x_3246_) == 0)
{
lean_object* v_a_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; 
v_a_3250_ = lean_ctor_get(v_x_3246_, 0);
lean_inc(v_a_3250_);
lean_dec_ref_known(v_x_3246_, 1);
v___x_3251_ = l_Lean_stringToMessageData(v_a_3250_);
v___x_3252_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_3251_, v___y_3247_, v___y_3248_);
return v___x_3252_;
}
else
{
lean_object* v_a_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3260_; 
v_a_3253_ = lean_ctor_get(v_x_3246_, 0);
v_isSharedCheck_3260_ = !lean_is_exclusive(v_x_3246_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3255_ = v_x_3246_;
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_a_3253_);
lean_dec(v_x_3246_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___x_3258_; 
if (v_isShared_3256_ == 0)
{
lean_ctor_set_tag(v___x_3255_, 0);
v___x_3258_ = v___x_3255_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_a_3253_);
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
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg___boxed(lean_object* v_x_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_){
_start:
{
lean_object* v_res_3265_; 
v_res_3265_ = l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(v_x_3261_, v___y_3262_, v___y_3263_);
lean_dec(v___y_3263_);
lean_dec_ref(v___y_3262_);
return v_res_3265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addToken(lean_object* v_tk_3266_, uint8_t v_kind_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_){
_start:
{
lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v_env_3273_; lean_object* v___x_3274_; lean_object* v_ext_3275_; lean_object* v_toEnvExtension_3276_; lean_object* v_asyncMode_3277_; uint8_t v___x_3278_; lean_object* v___x_3279_; lean_object* v_tokens_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; 
v___x_3271_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3272_ = lean_st_ref_get(v_a_3269_);
v_env_3273_ = lean_ctor_get(v___x_3272_, 0);
lean_inc_ref(v_env_3273_);
lean_dec(v___x_3272_);
v___x_3274_ = l_Lean_Parser_parserExtension;
v_ext_3275_ = lean_ctor_get(v___x_3274_, 1);
v_toEnvExtension_3276_ = lean_ctor_get(v_ext_3275_, 0);
v_asyncMode_3277_ = lean_ctor_get(v_toEnvExtension_3276_, 2);
v___x_3278_ = 0;
v___x_3279_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3271_, v___x_3274_, v_env_3273_, v_asyncMode_3277_, v___x_3278_);
lean_dec_ref(v_env_3273_);
v_tokens_3280_ = lean_ctor_get(v___x_3279_, 0);
lean_inc_ref(v_tokens_3280_);
lean_dec(v___x_3279_);
lean_inc_ref(v_tk_3266_);
v___x_3281_ = l___private_Lean_Parser_Extension_0__Lean_Parser_addTokenConfig(v_tokens_3280_, v_tk_3266_);
v___x_3282_ = l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(v___x_3281_, v_a_3268_, v_a_3269_);
if (lean_ptr_tag(v___x_3282_) == 0)
{
lean_object* v___x_3283_; lean_object* v___x_3284_; 
lean_dec_ref_known(v___x_3282_, 1);
v___x_3283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3283_, 0, v_tk_3266_);
v___x_3284_ = l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(v___x_3274_, v___x_3283_, v_kind_3267_, v_a_3268_, v_a_3269_);
return v___x_3284_;
}
else
{
lean_object* v_a_3285_; lean_object* v___x_3287_; uint8_t v_isShared_3288_; uint8_t v_isSharedCheck_3292_; 
lean_dec_ref(v_tk_3266_);
v_a_3285_ = lean_ctor_get(v___x_3282_, 0);
v_isSharedCheck_3292_ = !lean_is_exclusive(v___x_3282_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_3287_ = v___x_3282_;
v_isShared_3288_ = v_isSharedCheck_3292_;
goto v_resetjp_3286_;
}
else
{
lean_inc(v_a_3285_);
lean_dec(v___x_3282_);
v___x_3287_ = lean_box(0);
v_isShared_3288_ = v_isSharedCheck_3292_;
goto v_resetjp_3286_;
}
v_resetjp_3286_:
{
lean_object* v___x_3290_; 
if (v_isShared_3288_ == 0)
{
v___x_3290_ = v___x_3287_;
goto v_reusejp_3289_;
}
else
{
lean_object* v_reuseFailAlloc_3291_; 
v_reuseFailAlloc_3291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3291_, 0, v_a_3285_);
v___x_3290_ = v_reuseFailAlloc_3291_;
goto v_reusejp_3289_;
}
v_reusejp_3289_:
{
return v___x_3290_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addToken___boxed(lean_object* v_tk_3293_, lean_object* v_kind_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_){
_start:
{
uint8_t v_kind_boxed_3298_; lean_object* v_res_3299_; 
v_kind_boxed_3298_ = lean_unbox(v_kind_3294_);
v_res_3299_ = l_Lean_Parser_addToken(v_tk_3293_, v_kind_boxed_3298_, v_a_3295_, v_a_3296_);
lean_dec(v_a_3296_);
lean_dec_ref(v_a_3295_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0(lean_object* v_00_u03b1_3300_, lean_object* v_x_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_){
_start:
{
lean_object* v___x_3305_; 
v___x_3305_ = l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___redArg(v_x_3301_, v___y_3302_, v___y_3303_);
return v___x_3305_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0___boxed(lean_object* v_00_u03b1_3306_, lean_object* v_x_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_){
_start:
{
lean_object* v_res_3311_; 
v_res_3311_ = l_Lean_ofExcept___at___00Lean_Parser_addToken_spec__0(v_00_u03b1_3306_, v_x_3307_, v___y_3308_, v___y_3309_);
lean_dec(v___y_3309_);
lean_dec_ref(v___y_3308_);
return v_res_3311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_addSyntaxNodeKind(lean_object* v_env_3312_, lean_object* v_k_3313_){
_start:
{
lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___x_3314_ = l_Lean_Parser_parserExtension;
v___x_3315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3315_, 0, v_k_3313_);
v___x_3316_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v___x_3314_, v_env_3312_, v___x_3315_);
return v___x_3316_;
}
}
static uint8_t _init_l_Lean_Parser_isValidSyntaxNodeKind___closed__0(void){
_start:
{
lean_object* v___x_3317_; uint8_t v___x_3318_; 
v___x_3317_ = lean_box(0);
v___x_3318_ = lean_internal_is_stage0(v___x_3317_);
return v___x_3318_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isValidSyntaxNodeKind(lean_object* v_env_3319_, lean_object* v_k_3320_){
_start:
{
lean_object* v___x_3321_; lean_object* v_ext_3322_; lean_object* v_toEnvExtension_3323_; lean_object* v_asyncMode_3324_; lean_object* v___x_3325_; uint8_t v___x_3326_; lean_object* v___x_3327_; lean_object* v_kinds_3328_; uint8_t v___x_3329_; 
v___x_3321_ = l_Lean_Parser_parserExtension;
v_ext_3322_ = lean_ctor_get(v___x_3321_, 1);
v_toEnvExtension_3323_ = lean_ctor_get(v_ext_3322_, 0);
v_asyncMode_3324_ = lean_ctor_get(v_toEnvExtension_3323_, 2);
v___x_3325_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3326_ = 0;
v___x_3327_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3325_, v___x_3321_, v_env_3319_, v_asyncMode_3324_, v___x_3326_);
v_kinds_3328_ = lean_ctor_get(v___x_3327_, 1);
lean_inc_ref(v_kinds_3328_);
lean_dec(v___x_3327_);
v___x_3329_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addParserCategoryCore_spec__0___redArg(v_kinds_3328_, v_k_3320_);
lean_dec_ref(v_kinds_3328_);
if (v___x_3329_ == 0)
{
uint8_t v___x_3330_; 
v___x_3330_ = lean_uint8_once(&l_Lean_Parser_isValidSyntaxNodeKind___closed__0, &l_Lean_Parser_isValidSyntaxNodeKind___closed__0_once, _init_l_Lean_Parser_isValidSyntaxNodeKind___closed__0);
if (v___x_3330_ == 0)
{
return v___x_3326_;
}
else
{
uint8_t v___x_3331_; 
v___x_3331_ = l_Lean_Environment_contains(v_env_3319_, v_k_3320_, v___x_3330_);
return v___x_3331_;
}
}
else
{
return v___x_3329_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isValidSyntaxNodeKind___boxed(lean_object* v_env_3332_, lean_object* v_k_3333_){
_start:
{
uint8_t v_res_3334_; lean_object* v_r_3335_; 
v_res_3334_ = l_Lean_Parser_isValidSyntaxNodeKind(v_env_3332_, v_k_3333_);
lean_dec(v_k_3333_);
lean_dec_ref(v_env_3332_);
v_r_3335_ = lean_box(v_res_3334_);
return v_r_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds___lam__0(lean_object* v_ks_3336_, lean_object* v_k_3337_, lean_object* v_x_3338_){
_start:
{
lean_object* v___x_3339_; 
v___x_3339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3339_, 0, v_k_3337_);
lean_ctor_set(v___x_3339_, 1, v_ks_3336_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_3340_, lean_object* v_keys_3341_, lean_object* v_vals_3342_, lean_object* v_i_3343_, lean_object* v_acc_3344_){
_start:
{
lean_object* v___x_3345_; uint8_t v___x_3346_; 
v___x_3345_ = lean_array_get_size(v_keys_3341_);
v___x_3346_ = lean_nat_dec_lt(v_i_3343_, v___x_3345_);
if (v___x_3346_ == 0)
{
lean_dec(v_i_3343_);
lean_dec(v_f_3340_);
return v_acc_3344_;
}
else
{
lean_object* v_k_3347_; lean_object* v_v_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; 
v_k_3347_ = lean_array_fget_borrowed(v_keys_3341_, v_i_3343_);
v_v_3348_ = lean_array_fget_borrowed(v_vals_3342_, v_i_3343_);
lean_inc(v_f_3340_);
lean_inc(v_v_3348_);
lean_inc(v_k_3347_);
v___x_3349_ = lean_apply_3(v_f_3340_, v_acc_3344_, v_k_3347_, v_v_3348_);
v___x_3350_ = lean_unsigned_to_nat(1u);
v___x_3351_ = lean_nat_add(v_i_3343_, v___x_3350_);
lean_dec(v_i_3343_);
v_i_3343_ = v___x_3351_;
v_acc_3344_ = v___x_3349_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_3353_, lean_object* v_keys_3354_, lean_object* v_vals_3355_, lean_object* v_i_3356_, lean_object* v_acc_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(v_f_3353_, v_keys_3354_, v_vals_3355_, v_i_3356_, v_acc_3357_);
lean_dec_ref(v_vals_3355_);
lean_dec_ref(v_keys_3354_);
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3359_, lean_object* v_as_3360_, size_t v_i_3361_, size_t v_stop_3362_, lean_object* v_b_3363_){
_start:
{
lean_object* v___y_3365_; uint8_t v___x_3369_; 
v___x_3369_ = lean_usize_dec_eq(v_i_3361_, v_stop_3362_);
if (v___x_3369_ == 0)
{
lean_object* v___x_3370_; 
v___x_3370_ = lean_array_uget_borrowed(v_as_3360_, v_i_3361_);
switch(lean_obj_tag(v___x_3370_))
{
case 0:
{
lean_object* v_key_3371_; lean_object* v_val_3372_; lean_object* v___x_3373_; 
v_key_3371_ = lean_ctor_get(v___x_3370_, 0);
v_val_3372_ = lean_ctor_get(v___x_3370_, 1);
lean_inc(v_f_3359_);
lean_inc(v_val_3372_);
lean_inc(v_key_3371_);
v___x_3373_ = lean_apply_3(v_f_3359_, v_b_3363_, v_key_3371_, v_val_3372_);
v___y_3365_ = v___x_3373_;
goto v___jp_3364_;
}
case 1:
{
lean_object* v_node_3374_; lean_object* v___x_3375_; 
v_node_3374_ = lean_ctor_get(v___x_3370_, 0);
lean_inc(v_f_3359_);
v___x_3375_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3359_, v_node_3374_, v_b_3363_);
v___y_3365_ = v___x_3375_;
goto v___jp_3364_;
}
case 2:
{
v___y_3365_ = v_b_3363_;
goto v___jp_3364_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_3359_);
return v_b_3363_;
}
v___jp_3364_:
{
size_t v___x_3366_; size_t v___x_3367_; 
v___x_3366_ = ((size_t)1ULL);
v___x_3367_ = lean_usize_add(v_i_3361_, v___x_3366_);
v_i_3361_ = v___x_3367_;
v_b_3363_ = v___y_3365_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(lean_object* v_f_3376_, lean_object* v_x_3377_, lean_object* v_x_3378_){
_start:
{
if (lean_ptr_tag(v_x_3377_) == 0)
{
lean_object* v_es_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; uint8_t v___x_3382_; 
v_es_3379_ = lean_ctor_get(v_x_3377_, 0);
v___x_3380_ = lean_unsigned_to_nat(0u);
v___x_3381_ = lean_array_get_size(v_es_3379_);
v___x_3382_ = lean_nat_dec_lt(v___x_3380_, v___x_3381_);
if (v___x_3382_ == 0)
{
lean_dec(v_f_3376_);
return v_x_3378_;
}
else
{
size_t v___x_3383_; size_t v___x_3384_; lean_object* v___x_3385_; 
v___x_3383_ = ((size_t)0ULL);
v___x_3384_ = lean_usize_of_nat(v___x_3381_);
v___x_3385_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3376_, v_es_3379_, v___x_3383_, v___x_3384_, v_x_3378_);
return v___x_3385_;
}
}
else
{
lean_object* v_ks_3386_; lean_object* v_vs_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
v_ks_3386_ = lean_ctor_get(v_x_3377_, 0);
v_vs_3387_ = lean_ctor_get(v_x_3377_, 1);
v___x_3388_ = lean_unsigned_to_nat(0u);
v___x_3389_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(v_f_3376_, v_ks_3386_, v_vs_3387_, v___x_3388_, v_x_3378_);
return v___x_3389_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_3390_, lean_object* v_x_3391_, lean_object* v_x_3392_){
_start:
{
lean_object* v_res_3393_; 
v_res_3393_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3390_, v_x_3391_, v_x_3392_);
lean_dec_ref(v_x_3391_);
return v_res_3393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3394_, lean_object* v_as_3395_, lean_object* v_i_3396_, lean_object* v_stop_3397_, lean_object* v_b_3398_){
_start:
{
size_t v_i_boxed_3399_; size_t v_stop_boxed_3400_; lean_object* v_res_3401_; 
v_i_boxed_3399_ = lean_unbox_usize(v_i_3396_);
lean_dec(v_i_3396_);
v_stop_boxed_3400_ = lean_unbox_usize(v_stop_3397_);
lean_dec(v_stop_3397_);
v_res_3401_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3394_, v_as_3395_, v_i_boxed_3399_, v_stop_boxed_3400_, v_b_3398_);
lean_dec_ref(v_as_3395_);
return v_res_3401_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg___lam__0(lean_object* v_f_3402_, lean_object* v_x1_3403_, lean_object* v_x2_3404_, lean_object* v_x3_3405_){
_start:
{
lean_object* v___x_3406_; 
v___x_3406_ = lean_apply_3(v_f_3402_, v_x1_3403_, v_x2_3404_, v_x3_3405_);
return v___x_3406_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(lean_object* v_map_3407_, lean_object* v_f_3408_, lean_object* v_init_3409_){
_start:
{
lean_object* v___f_3410_; lean_object* v___x_3411_; 
v___f_3410_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3410_, 0, v_f_3408_);
v___x_3411_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v___f_3410_, v_map_3407_, v_init_3409_);
return v___x_3411_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg___boxed(lean_object* v_map_3412_, lean_object* v_f_3413_, lean_object* v_init_3414_){
_start:
{
lean_object* v_res_3415_; 
v_res_3415_ = l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(v_map_3412_, v_f_3413_, v_init_3414_);
lean_dec_ref(v_map_3412_);
return v_res_3415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds(lean_object* v_env_3417_){
_start:
{
lean_object* v___x_3418_; lean_object* v_ext_3419_; lean_object* v_toEnvExtension_3420_; lean_object* v_asyncMode_3421_; lean_object* v___x_3422_; uint8_t v___x_3423_; lean_object* v___x_3424_; lean_object* v_kinds_3425_; lean_object* v___f_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; 
v___x_3418_ = l_Lean_Parser_parserExtension;
v_ext_3419_ = lean_ctor_get(v___x_3418_, 1);
v_toEnvExtension_3420_ = lean_ctor_get(v_ext_3419_, 0);
v_asyncMode_3421_ = lean_ctor_get(v_toEnvExtension_3420_, 2);
v___x_3422_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3423_ = 0;
v___x_3424_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3422_, v___x_3418_, v_env_3417_, v_asyncMode_3421_, v___x_3423_);
v_kinds_3425_ = lean_ctor_get(v___x_3424_, 1);
lean_inc_ref(v_kinds_3425_);
lean_dec(v___x_3424_);
v___f_3426_ = ((lean_object*)(l_Lean_Parser_getSyntaxNodeKinds___closed__0));
v___x_3427_ = lean_box(0);
v___x_3428_ = l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(v_kinds_3425_, v___f_3426_, v___x_3427_);
lean_dec_ref(v_kinds_3425_);
return v___x_3428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getSyntaxNodeKinds___boxed(lean_object* v_env_3429_){
_start:
{
lean_object* v_res_3430_; 
v_res_3430_ = l_Lean_Parser_getSyntaxNodeKinds(v_env_3429_);
lean_dec_ref(v_env_3429_);
return v_res_3430_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0(lean_object* v_00_u03c3_3431_, lean_object* v_00_u03b2_3432_, lean_object* v_map_3433_, lean_object* v_f_3434_, lean_object* v_init_3435_){
_start:
{
lean_object* v___x_3436_; 
v___x_3436_ = l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___redArg(v_map_3433_, v_f_3434_, v_init_3435_);
return v___x_3436_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0___boxed(lean_object* v_00_u03c3_3437_, lean_object* v_00_u03b2_3438_, lean_object* v_map_3439_, lean_object* v_f_3440_, lean_object* v_init_3441_){
_start:
{
lean_object* v_res_3442_; 
v_res_3442_ = l_Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0(v_00_u03c3_3437_, v_00_u03b2_3438_, v_map_3439_, v_f_3440_, v_init_3441_);
lean_dec_ref(v_map_3439_);
return v_res_3442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___redArg(lean_object* v_map_3443_, lean_object* v_f_3444_, lean_object* v_init_3445_){
_start:
{
lean_object* v___x_3446_; 
v___x_3446_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3444_, v_map_3443_, v_init_3445_);
return v___x_3446_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___redArg___boxed(lean_object* v_map_3447_, lean_object* v_f_3448_, lean_object* v_init_3449_){
_start:
{
lean_object* v_res_3450_; 
v_res_3450_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___redArg(v_map_3447_, v_f_3448_, v_init_3449_);
lean_dec_ref(v_map_3447_);
return v_res_3450_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0(lean_object* v_00_u03c3_3451_, lean_object* v_00_u03b2_3452_, lean_object* v_map_3453_, lean_object* v_f_3454_, lean_object* v_init_3455_){
_start:
{
lean_object* v___x_3456_; 
v___x_3456_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3454_, v_map_3453_, v_init_3455_);
return v___x_3456_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0___boxed(lean_object* v_00_u03c3_3457_, lean_object* v_00_u03b2_3458_, lean_object* v_map_3459_, lean_object* v_f_3460_, lean_object* v_init_3461_){
_start:
{
lean_object* v_res_3462_; 
v_res_3462_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0(v_00_u03c3_3457_, v_00_u03b2_3458_, v_map_3459_, v_f_3460_, v_init_3461_);
lean_dec_ref(v_map_3459_);
return v_res_3462_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_3463_, lean_object* v_00_u03b1_3464_, lean_object* v_00_u03b2_3465_, lean_object* v_f_3466_, lean_object* v_x_3467_, lean_object* v_x_3468_){
_start:
{
lean_object* v___x_3469_; 
v___x_3469_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___redArg(v_f_3466_, v_x_3467_, v_x_3468_);
return v___x_3469_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_3470_, lean_object* v_00_u03b1_3471_, lean_object* v_00_u03b2_3472_, lean_object* v_f_3473_, lean_object* v_x_3474_, lean_object* v_x_3475_){
_start:
{
lean_object* v_res_3476_; 
v_res_3476_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1(v_00_u03c3_3470_, v_00_u03b1_3471_, v_00_u03b2_3472_, v_f_3473_, v_x_3474_, v_x_3475_);
lean_dec_ref(v_x_3474_);
return v_res_3476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3477_, lean_object* v_00_u03b2_3478_, lean_object* v_00_u03c3_3479_, lean_object* v_f_3480_, lean_object* v_as_3481_, size_t v_i_3482_, size_t v_stop_3483_, lean_object* v_b_3484_){
_start:
{
lean_object* v___x_3485_; 
v___x_3485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3480_, v_as_3481_, v_i_3482_, v_stop_3483_, v_b_3484_);
return v___x_3485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3486_, lean_object* v_00_u03b2_3487_, lean_object* v_00_u03c3_3488_, lean_object* v_f_3489_, lean_object* v_as_3490_, lean_object* v_i_3491_, lean_object* v_stop_3492_, lean_object* v_b_3493_){
_start:
{
size_t v_i_boxed_3494_; size_t v_stop_boxed_3495_; lean_object* v_res_3496_; 
v_i_boxed_3494_ = lean_unbox_usize(v_i_3491_);
lean_dec(v_i_3491_);
v_stop_boxed_3495_ = lean_unbox_usize(v_stop_3492_);
lean_dec(v_stop_3492_);
v_res_3496_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3486_, v_00_u03b2_3487_, v_00_u03c3_3488_, v_f_3489_, v_as_3490_, v_i_boxed_3494_, v_stop_boxed_3495_, v_b_3493_);
lean_dec_ref(v_as_3490_);
return v_res_3496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_3497_, lean_object* v_00_u03b1_3498_, lean_object* v_00_u03b2_3499_, lean_object* v_f_3500_, lean_object* v_keys_3501_, lean_object* v_vals_3502_, lean_object* v_heq_3503_, lean_object* v_i_3504_, lean_object* v_acc_3505_){
_start:
{
lean_object* v___x_3506_; 
v___x_3506_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___redArg(v_f_3500_, v_keys_3501_, v_vals_3502_, v_i_3504_, v_acc_3505_);
return v___x_3506_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03c3_3507_, lean_object* v_00_u03b1_3508_, lean_object* v_00_u03b2_3509_, lean_object* v_f_3510_, lean_object* v_keys_3511_, lean_object* v_vals_3512_, lean_object* v_heq_3513_, lean_object* v_i_3514_, lean_object* v_acc_3515_){
_start:
{
lean_object* v_res_3516_; 
v_res_3516_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_Parser_getSyntaxNodeKinds_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_3507_, v_00_u03b1_3508_, v_00_u03b2_3509_, v_f_3510_, v_keys_3511_, v_vals_3512_, v_heq_3513_, v_i_3514_, v_acc_3515_);
lean_dec_ref(v_vals_3512_);
lean_dec_ref(v_keys_3511_);
return v_res_3516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getTokenTable(lean_object* v_env_3517_){
_start:
{
lean_object* v___x_3518_; lean_object* v_ext_3519_; lean_object* v_toEnvExtension_3520_; lean_object* v_asyncMode_3521_; lean_object* v___x_3522_; uint8_t v___x_3523_; lean_object* v___x_3524_; lean_object* v_tokens_3525_; 
v___x_3518_ = l_Lean_Parser_parserExtension;
v_ext_3519_ = lean_ctor_get(v___x_3518_, 1);
v_toEnvExtension_3520_ = lean_ctor_get(v_ext_3519_, 0);
v_asyncMode_3521_ = lean_ctor_get(v_toEnvExtension_3520_, 2);
v___x_3522_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_3523_ = 0;
v___x_3524_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3522_, v___x_3518_, v_env_3517_, v_asyncMode_3521_, v___x_3523_);
v_tokens_3525_ = lean_ctor_get(v___x_3524_, 0);
lean_inc_ref(v_tokens_3525_);
lean_dec(v___x_3524_);
return v_tokens_3525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getTokenTable___boxed(lean_object* v_env_3526_){
_start:
{
lean_object* v_res_3527_; 
v_res_3527_ = l_Lean_Parser_getTokenTable(v_env_3526_);
lean_dec_ref(v_env_3526_);
return v_res_3527_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__10(void){
_start:
{
lean_object* v___x_3552_; lean_object* v___x_3553_; 
v___x_3552_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__8));
v___x_3553_ = l_Lean_mkAtom(v___x_3552_);
return v___x_3553_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__11(void){
_start:
{
lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; 
v___x_3554_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__10, &l_Lean_Parser_mkInputContext___auto__1___closed__10_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__10);
v___x_3555_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3556_ = lean_array_push(v___x_3555_, v___x_3554_);
return v___x_3556_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__15(void){
_start:
{
lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; 
v___x_3567_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3568_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3569_ = lean_array_push(v___x_3568_, v___x_3567_);
return v___x_3569_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__16(void){
_start:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; 
v___x_3570_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__15, &l_Lean_Parser_mkInputContext___auto__1___closed__15_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__15);
v___x_3571_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__13));
v___x_3572_ = lean_box(2);
v___x_3573_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3573_, 0, v___x_3572_);
lean_ctor_set(v___x_3573_, 1, v___x_3571_);
lean_ctor_set(v___x_3573_, 2, v___x_3570_);
return v___x_3573_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__17(void){
_start:
{
lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; 
v___x_3574_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__16, &l_Lean_Parser_mkInputContext___auto__1___closed__16_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__16);
v___x_3575_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__11, &l_Lean_Parser_mkInputContext___auto__1___closed__11_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__11);
v___x_3576_ = lean_array_push(v___x_3575_, v___x_3574_);
return v___x_3576_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__18(void){
_start:
{
lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; 
v___x_3577_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3578_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__17, &l_Lean_Parser_mkInputContext___auto__1___closed__17_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__17);
v___x_3579_ = lean_array_push(v___x_3578_, v___x_3577_);
return v___x_3579_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__19(void){
_start:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; 
v___x_3580_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3581_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__18, &l_Lean_Parser_mkInputContext___auto__1___closed__18_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__18);
v___x_3582_ = lean_array_push(v___x_3581_, v___x_3580_);
return v___x_3582_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__20(void){
_start:
{
lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3583_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3584_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__19, &l_Lean_Parser_mkInputContext___auto__1___closed__19_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__19);
v___x_3585_ = lean_array_push(v___x_3584_, v___x_3583_);
return v___x_3585_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__21(void){
_start:
{
lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; 
v___x_3586_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__14));
v___x_3587_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__20, &l_Lean_Parser_mkInputContext___auto__1___closed__20_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__20);
v___x_3588_ = lean_array_push(v___x_3587_, v___x_3586_);
return v___x_3588_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__22(void){
_start:
{
lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; 
v___x_3589_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__21, &l_Lean_Parser_mkInputContext___auto__1___closed__21_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__21);
v___x_3590_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__9));
v___x_3591_ = lean_box(2);
v___x_3592_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3592_, 0, v___x_3591_);
lean_ctor_set(v___x_3592_, 1, v___x_3590_);
lean_ctor_set(v___x_3592_, 2, v___x_3589_);
return v___x_3592_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__23(void){
_start:
{
lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___x_3593_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__22, &l_Lean_Parser_mkInputContext___auto__1___closed__22_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__22);
v___x_3594_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3595_ = lean_array_push(v___x_3594_, v___x_3593_);
return v___x_3595_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__24(void){
_start:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3596_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__23, &l_Lean_Parser_mkInputContext___auto__1___closed__23_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__23);
v___x_3597_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__7));
v___x_3598_ = lean_box(2);
v___x_3599_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3599_, 0, v___x_3598_);
lean_ctor_set(v___x_3599_, 1, v___x_3597_);
lean_ctor_set(v___x_3599_, 2, v___x_3596_);
return v___x_3599_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__25(void){
_start:
{
lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; 
v___x_3600_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__24, &l_Lean_Parser_mkInputContext___auto__1___closed__24_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__24);
v___x_3601_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3602_ = lean_array_push(v___x_3601_, v___x_3600_);
return v___x_3602_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__26(void){
_start:
{
lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; 
v___x_3603_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__25, &l_Lean_Parser_mkInputContext___auto__1___closed__25_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__25);
v___x_3604_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__5));
v___x_3605_ = lean_box(2);
v___x_3606_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3606_, 0, v___x_3605_);
lean_ctor_set(v___x_3606_, 1, v___x_3604_);
lean_ctor_set(v___x_3606_, 2, v___x_3603_);
return v___x_3606_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__27(void){
_start:
{
lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; 
v___x_3607_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__26, &l_Lean_Parser_mkInputContext___auto__1___closed__26_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__26);
v___x_3608_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_3609_ = lean_array_push(v___x_3608_, v___x_3607_);
return v___x_3609_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1___closed__28(void){
_start:
{
lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; 
v___x_3610_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__27, &l_Lean_Parser_mkInputContext___auto__1___closed__27_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__27);
v___x_3611_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__2));
v___x_3612_ = lean_box(2);
v___x_3613_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3613_, 0, v___x_3612_);
lean_ctor_set(v___x_3613_, 1, v___x_3611_);
lean_ctor_set(v___x_3613_, 2, v___x_3610_);
return v___x_3613_;
}
}
static lean_object* _init_l_Lean_Parser_mkInputContext___auto__1(void){
_start:
{
lean_object* v___x_3614_; 
v___x_3614_ = lean_obj_once(&l_Lean_Parser_mkInputContext___auto__1___closed__28, &l_Lean_Parser_mkInputContext___auto__1___closed__28_once, _init_l_Lean_Parser_mkInputContext___auto__1___closed__28);
return v___x_3614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object* v_input_3615_, lean_object* v_fileName_3616_, uint8_t v_normalizeLineEndings_3617_, lean_object* v_endPos_3618_){
_start:
{
lean_object* v_fst_3620_; lean_object* v_snd_3621_; lean_object* v_text_3627_; 
v_text_3627_ = l_Lean_FileMap_ofString(v_input_3615_);
if (v_normalizeLineEndings_3617_ == 0)
{
v_fst_3620_ = v_text_3627_;
v_snd_3621_ = v_endPos_3618_;
goto v___jp_3619_;
}
else
{
lean_object* v_source_3628_; lean_object* v_endPos_x27_3629_; lean_object* v___x_3630_; lean_object* v_text_3631_; lean_object* v___x_3632_; 
v_source_3628_ = lean_ctor_get(v_text_3627_, 0);
lean_inc_ref(v_source_3628_);
v_endPos_x27_3629_ = l_Lean_FileMap_toPosition(v_text_3627_, v_endPos_3618_);
lean_dec(v_endPos_3618_);
v___x_3630_ = l_String_crlfToLf(v_source_3628_);
lean_dec_ref(v_source_3628_);
v_text_3631_ = l_Lean_FileMap_ofString(v___x_3630_);
v___x_3632_ = l_Lean_FileMap_ofPosition(v_text_3631_, v_endPos_x27_3629_);
v_fst_3620_ = v_text_3631_;
v_snd_3621_ = v___x_3632_;
goto v___jp_3619_;
}
v___jp_3619_:
{
lean_object* v_source_3622_; lean_object* v___x_3623_; uint8_t v___x_3624_; 
v_source_3622_ = lean_ctor_get(v_fst_3620_, 0);
lean_inc_ref(v_source_3622_);
v___x_3623_ = lean_string_utf8_byte_size(v_source_3622_);
v___x_3624_ = lean_nat_dec_le(v_snd_3621_, v___x_3623_);
if (v___x_3624_ == 0)
{
lean_object* v___x_3625_; 
lean_dec(v_snd_3621_);
v___x_3625_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3625_, 0, v_source_3622_);
lean_ctor_set(v___x_3625_, 1, v_fileName_3616_);
lean_ctor_set(v___x_3625_, 2, v_fst_3620_);
lean_ctor_set(v___x_3625_, 3, v___x_3623_);
return v___x_3625_;
}
else
{
lean_object* v___x_3626_; 
v___x_3626_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3626_, 0, v_source_3622_);
lean_ctor_set(v___x_3626_, 1, v_fileName_3616_);
lean_ctor_set(v___x_3626_, 2, v_fst_3620_);
lean_ctor_set(v___x_3626_, 3, v_snd_3621_);
return v___x_3626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___redArg___boxed(lean_object* v_input_3633_, lean_object* v_fileName_3634_, lean_object* v_normalizeLineEndings_3635_, lean_object* v_endPos_3636_){
_start:
{
uint8_t v_normalizeLineEndings_boxed_3637_; lean_object* v_res_3638_; 
v_normalizeLineEndings_boxed_3637_ = lean_unbox(v_normalizeLineEndings_3635_);
v_res_3638_ = l_Lean_Parser_mkInputContext___redArg(v_input_3633_, v_fileName_3634_, v_normalizeLineEndings_boxed_3637_, v_endPos_3636_);
return v_res_3638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext(lean_object* v_input_3639_, lean_object* v_fileName_3640_, uint8_t v_normalizeLineEndings_3641_, lean_object* v_endPos_3642_, lean_object* v_endPos__valid_3643_){
_start:
{
lean_object* v___x_3644_; 
v___x_3644_ = l_Lean_Parser_mkInputContext___redArg(v_input_3639_, v_fileName_3640_, v_normalizeLineEndings_3641_, v_endPos_3642_);
return v___x_3644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkInputContext___boxed(lean_object* v_input_3645_, lean_object* v_fileName_3646_, lean_object* v_normalizeLineEndings_3647_, lean_object* v_endPos_3648_, lean_object* v_endPos__valid_3649_){
_start:
{
uint8_t v_normalizeLineEndings_boxed_3650_; lean_object* v_res_3651_; 
v_normalizeLineEndings_boxed_3650_ = lean_unbox(v_normalizeLineEndings_3647_);
v_res_3651_ = l_Lean_Parser_mkInputContext(v_input_3645_, v_fileName_3646_, v_normalizeLineEndings_boxed_3650_, v_endPos_3648_, v_endPos__valid_3649_);
return v_res_3651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserState(lean_object* v_input_3654_){
_start:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; 
v___x_3655_ = l_Lean_Parser_SyntaxStack_empty;
v___x_3656_ = lean_unsigned_to_nat(0u);
v___x_3657_ = l_Lean_Parser_initCacheForInput(v_input_3654_);
v___x_3658_ = lean_box(0);
v___x_3659_ = ((lean_object*)(l_Lean_Parser_mkParserState___closed__0));
v___x_3660_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3660_, 0, v___x_3655_);
lean_ctor_set(v___x_3660_, 1, v___x_3656_);
lean_ctor_set(v___x_3660_, 2, v___x_3656_);
lean_ctor_set(v___x_3660_, 3, v___x_3657_);
lean_ctor_set(v___x_3660_, 4, v___x_3658_);
lean_ctor_set(v___x_3660_, 5, v___x_3659_);
return v___x_3660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserState___boxed(lean_object* v_input_3661_){
_start:
{
lean_object* v_res_3662_; 
v_res_3662_ = l_Lean_Parser_mkParserState(v_input_3661_);
lean_dec_ref(v_input_3661_);
return v_res_3662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_runParserCategory(lean_object* v_env_3665_, lean_object* v_catName_3666_, lean_object* v_input_3667_, lean_object* v_fileName_3668_){
_start:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v_p_3671_; uint8_t v___x_3672_; lean_object* v___x_3673_; lean_object* v_ictx_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v_s_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; uint8_t v___x_3685_; 
v___x_3669_ = ((lean_object*)(l_Lean_Parser_runParserCategory___closed__0));
v___x_3670_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParserFnImpl), 3, 1);
lean_closure_set(v___x_3670_, 0, v_catName_3666_);
v_p_3671_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v_p_3671_, 0, v___x_3669_);
lean_closure_set(v_p_3671_, 1, v___x_3670_);
v___x_3672_ = 1;
v___x_3673_ = lean_string_utf8_byte_size(v_input_3667_);
lean_inc_ref(v_input_3667_);
v_ictx_3674_ = l_Lean_Parser_mkInputContext___redArg(v_input_3667_, v_fileName_3668_, v___x_3672_, v___x_3673_);
v___x_3675_ = l_Lean_Options_empty;
v___x_3676_ = lean_box(0);
v___x_3677_ = lean_box(0);
lean_inc_ref(v_env_3665_);
v___x_3678_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3678_, 0, v_env_3665_);
lean_ctor_set(v___x_3678_, 1, v___x_3675_);
lean_ctor_set(v___x_3678_, 2, v___x_3676_);
lean_ctor_set(v___x_3678_, 3, v___x_3677_);
v___x_3679_ = l_Lean_Parser_getTokenTable(v_env_3665_);
lean_dec_ref(v_env_3665_);
v___x_3680_ = l_Lean_Parser_mkParserState(v_input_3667_);
lean_dec_ref(v_input_3667_);
lean_inc_ref(v_ictx_3674_);
v_s_3681_ = l_Lean_Parser_ParserFn_run(v_p_3671_, v_ictx_3674_, v___x_3678_, v___x_3679_, v___x_3680_);
lean_inc_ref(v_s_3681_);
v___x_3682_ = l_Lean_Parser_ParserState_allErrors(v_s_3681_);
v___x_3683_ = lean_array_get_size(v___x_3682_);
lean_dec_ref(v___x_3682_);
v___x_3684_ = lean_unsigned_to_nat(0u);
v___x_3685_ = lean_nat_dec_eq(v___x_3683_, v___x_3684_);
if (v___x_3685_ == 0)
{
lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___x_3686_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_3674_, v_s_3681_);
v___x_3687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3687_, 0, v___x_3686_);
return v___x_3687_;
}
else
{
lean_object* v_stxStack_3688_; lean_object* v_pos_3689_; uint8_t v___x_3690_; 
v_stxStack_3688_ = lean_ctor_get(v_s_3681_, 0);
v_pos_3689_ = lean_ctor_get(v_s_3681_, 2);
v___x_3690_ = l_Lean_Parser_InputContext_atEnd(v_ictx_3674_, v_pos_3689_);
if (v___x_3690_ == 0)
{
lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; 
v___x_3691_ = ((lean_object*)(l_Lean_Parser_runParserCategory___closed__1));
v___x_3692_ = l_Lean_Parser_ParserState_mkError(v_s_3681_, v___x_3691_);
v___x_3693_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_3674_, v___x_3692_);
v___x_3694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3694_, 0, v___x_3693_);
return v___x_3694_;
}
else
{
lean_object* v___x_3695_; lean_object* v___x_3696_; 
lean_inc_ref(v_stxStack_3688_);
lean_dec_ref(v_s_3681_);
lean_dec_ref(v_ictx_3674_);
v___x_3695_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3688_);
lean_dec_ref(v_stxStack_3688_);
v___x_3696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3696_, 0, v___x_3695_);
return v___x_3696_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareBuiltinParser(lean_object* v_addFnName_3697_, lean_object* v_catName_3698_, lean_object* v_declName_3699_, lean_object* v_prio_3700_, lean_object* v_a_3701_, lean_object* v_a_3702_){
_start:
{
lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v_val_3716_; lean_object* v___x_3717_; 
v___x_3704_ = lean_box(0);
v___x_3705_ = l_Lean_mkConst(v_addFnName_3697_, v___x_3704_);
v___x_3706_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_catName_3698_);
lean_inc_n(v_declName_3699_, 2);
v___x_3707_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_declName_3699_);
v___x_3708_ = l_Lean_mkConst(v_declName_3699_, v___x_3704_);
v___x_3709_ = l_Lean_mkRawNatLit(v_prio_3700_);
v___x_3710_ = lean_unsigned_to_nat(4u);
v___x_3711_ = lean_mk_empty_array_with_capacity(v___x_3710_);
v___x_3712_ = lean_array_push(v___x_3711_, v___x_3706_);
v___x_3713_ = lean_array_push(v___x_3712_, v___x_3707_);
v___x_3714_ = lean_array_push(v___x_3713_, v___x_3708_);
v___x_3715_ = lean_array_push(v___x_3714_, v___x_3709_);
v_val_3716_ = l_Lean_mkAppN(v___x_3705_, v___x_3715_);
lean_dec_ref(v___x_3715_);
v___x_3717_ = l_Lean_declareBuiltin(v_declName_3699_, v_val_3716_, v_a_3701_, v_a_3702_);
return v___x_3717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareBuiltinParser___boxed(lean_object* v_addFnName_3718_, lean_object* v_catName_3719_, lean_object* v_declName_3720_, lean_object* v_prio_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_){
_start:
{
lean_object* v_res_3725_; 
v_res_3725_ = l_Lean_Parser_declareBuiltinParser(v_addFnName_3718_, v_catName_3719_, v_declName_3720_, v_prio_3721_, v_a_3722_, v_a_3723_);
lean_dec(v_a_3723_);
lean_dec_ref(v_a_3722_);
return v_res_3725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareLeadingBuiltinParser(lean_object* v_catName_3731_, lean_object* v_declName_3732_, lean_object* v_prio_3733_, lean_object* v_a_3734_, lean_object* v_a_3735_){
_start:
{
lean_object* v___x_3737_; lean_object* v___x_3738_; 
v___x_3737_ = ((lean_object*)(l_Lean_Parser_declareLeadingBuiltinParser___closed__1));
v___x_3738_ = l_Lean_Parser_declareBuiltinParser(v___x_3737_, v_catName_3731_, v_declName_3732_, v_prio_3733_, v_a_3734_, v_a_3735_);
return v___x_3738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareLeadingBuiltinParser___boxed(lean_object* v_catName_3739_, lean_object* v_declName_3740_, lean_object* v_prio_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_){
_start:
{
lean_object* v_res_3745_; 
v_res_3745_ = l_Lean_Parser_declareLeadingBuiltinParser(v_catName_3739_, v_declName_3740_, v_prio_3741_, v_a_3742_, v_a_3743_);
lean_dec(v_a_3743_);
lean_dec_ref(v_a_3742_);
return v_res_3745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareTrailingBuiltinParser(lean_object* v_catName_3751_, lean_object* v_declName_3752_, lean_object* v_prio_3753_, lean_object* v_a_3754_, lean_object* v_a_3755_){
_start:
{
lean_object* v___x_3757_; lean_object* v___x_3758_; 
v___x_3757_ = ((lean_object*)(l_Lean_Parser_declareTrailingBuiltinParser___closed__1));
v___x_3758_ = l_Lean_Parser_declareBuiltinParser(v___x_3757_, v_catName_3751_, v_declName_3752_, v_prio_3753_, v_a_3754_, v_a_3755_);
return v___x_3758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_declareTrailingBuiltinParser___boxed(lean_object* v_catName_3759_, lean_object* v_declName_3760_, lean_object* v_prio_3761_, lean_object* v_a_3762_, lean_object* v_a_3763_, lean_object* v_a_3764_){
_start:
{
lean_object* v_res_3765_; 
v_res_3765_ = l_Lean_Parser_declareTrailingBuiltinParser(v_catName_3759_, v_declName_3760_, v_prio_3761_, v_a_3762_, v_a_3763_);
lean_dec(v_a_3763_);
lean_dec_ref(v_a_3762_);
return v_res_3765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserPriority(lean_object* v_args_3772_){
_start:
{
lean_object* v___x_3773_; lean_object* v___x_3774_; uint8_t v___x_3775_; 
v___x_3773_ = l_Lean_Syntax_getNumArgs(v_args_3772_);
v___x_3774_ = lean_unsigned_to_nat(0u);
v___x_3775_ = lean_nat_dec_eq(v___x_3773_, v___x_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3776_; uint8_t v___x_3777_; 
v___x_3776_ = lean_unsigned_to_nat(1u);
v___x_3777_ = lean_nat_dec_eq(v___x_3773_, v___x_3776_);
lean_dec(v___x_3773_);
if (v___x_3777_ == 0)
{
lean_object* v___x_3778_; 
v___x_3778_ = ((lean_object*)(l_Lean_Parser_getParserPriority___closed__1));
return v___x_3778_;
}
else
{
lean_object* v___x_3779_; lean_object* v___x_3780_; 
v___x_3779_ = l_Lean_Syntax_getArg(v_args_3772_, v___x_3774_);
v___x_3780_ = l_Lean_Syntax_isNatLit_x3f(v___x_3779_);
if (!lean_is_scalar(v___x_3780_))
{
lean_object* v_val_3789_; lean_object* v___x_3791_; uint8_t v_isShared_3792_; uint8_t v_isSharedCheck_3796_; 
lean_dec(v___x_3779_);
v_val_3789_ = lean_ctor_get(v___x_3780_, 0);
v_isSharedCheck_3796_ = !lean_is_exclusive(v___x_3780_);
if (v_isSharedCheck_3796_ == 0)
{
v___x_3791_ = v___x_3780_;
v_isShared_3792_ = v_isSharedCheck_3796_;
goto v_resetjp_3790_;
}
else
{
lean_inc(v_val_3789_);
lean_dec(v___x_3780_);
v___x_3791_ = lean_box(0);
v_isShared_3792_ = v_isSharedCheck_3796_;
goto v_resetjp_3790_;
}
v_resetjp_3790_:
{
lean_object* v___x_3794_; 
if (v_isShared_3792_ == 0)
{
v___x_3794_ = v___x_3791_;
goto v_reusejp_3793_;
}
else
{
lean_object* v_reuseFailAlloc_3795_; 
v_reuseFailAlloc_3795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3795_, 0, v_val_3789_);
v___x_3794_ = v_reuseFailAlloc_3795_;
goto v_reusejp_3793_;
}
v_reusejp_3793_:
{
return v___x_3794_;
}
}
}
else
{
lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; 
v___x_3781_ = ((lean_object*)(l_Lean_Parser_getParserPriority___closed__2));
v___x_3782_ = l_Lean_Syntax_formatStx(v___x_3779_, v___x_3780_, v___x_3775_);
v___x_3783_ = l_Std_Format_defWidth;
v___x_3784_ = l_Std_Format_pretty(v___x_3782_, v___x_3783_, v___x_3774_, v___x_3774_);
v___x_3785_ = lean_string_append(v___x_3781_, v___x_3784_);
lean_dec_ref(v___x_3784_);
v___x_3786_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1));
v___x_3787_ = lean_string_append(v___x_3785_, v___x_3786_);
v___x_3788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3788_, 0, v___x_3787_);
return v___x_3788_;
}
}
}
else
{
lean_object* v___x_3797_; 
lean_dec(v___x_3773_);
v___x_3797_ = ((lean_object*)(l_Lean_Parser_getParserPriority___closed__3));
return v___x_3797_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getParserPriority___boxed(lean_object* v_args_3798_){
_start:
{
lean_object* v_res_3799_; 
v_res_3799_ = l_Lean_Parser_getParserPriority(v_args_3798_);
lean_dec(v_args_3798_);
return v_res_3799_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_3801_; lean_object* v___x_3802_; 
v___x_3801_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__0));
v___x_3802_ = l_Lean_stringToMessageData(v___x_3801_);
return v___x_3802_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_3804_; lean_object* v___x_3805_; 
v___x_3804_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__2));
v___x_3805_ = l_Lean_stringToMessageData(v___x_3804_);
return v___x_3805_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_3806_; lean_object* v___x_3807_; 
v___x_3806_ = ((lean_object*)(l_Lean_Parser_throwUnknownParserCategory___redArg___closed__1));
v___x_3807_ = l_Lean_stringToMessageData(v___x_3806_);
return v___x_3807_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(lean_object* v_name_3811_, uint8_t v_kind_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_){
_start:
{
lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___y_3822_; 
v___x_3816_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__1);
v___x_3817_ = l_Lean_MessageData_ofName(v_name_3811_);
v___x_3818_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3818_, 0, v___x_3816_);
lean_ctor_set(v___x_3818_, 1, v___x_3817_);
v___x_3819_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__3);
v___x_3820_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3820_, 0, v___x_3818_);
lean_ctor_set(v___x_3820_, 1, v___x_3819_);
switch(v_kind_3812_)
{
case 0:
{
lean_object* v___x_3829_; 
v___x_3829_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__5));
v___y_3822_ = v___x_3829_;
goto v___jp_3821_;
}
case 1:
{
lean_object* v___x_3830_; 
v___x_3830_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__6));
v___y_3822_ = v___x_3830_;
goto v___jp_3821_;
}
case 2:
{
lean_object* v___x_3831_; 
v___x_3831_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__7));
v___y_3822_ = v___x_3831_;
goto v___jp_3821_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3821_:
{
lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; 
lean_inc_ref(v___y_3822_);
v___x_3823_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3823_, 0, v___y_3822_);
v___x_3824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3824_, 0, v___x_3823_);
v___x_3825_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3825_, 0, v___x_3820_);
lean_ctor_set(v___x_3825_, 1, v___x_3824_);
v___x_3826_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4);
v___x_3827_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3827_, 0, v___x_3825_);
lean_ctor_set(v___x_3827_, 1, v___x_3826_);
v___x_3828_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_3827_, v___y_3813_, v___y_3814_);
return v___x_3828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___boxed(lean_object* v_name_3832_, lean_object* v_kind_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_){
_start:
{
uint8_t v_kind_boxed_3837_; lean_object* v_res_3838_; 
v_kind_boxed_3837_ = lean_unbox(v_kind_3833_);
v_res_3838_ = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(v_name_3832_, v_kind_boxed_3837_, v___y_3834_, v___y_3835_);
lean_dec(v___y_3835_);
lean_dec_ref(v___y_3834_);
return v_res_3838_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_ref_3839_, lean_object* v_msg_3840_, lean_object* v___y_3841_, lean_object* v___y_3842_){
_start:
{
lean_object* v_toCold_3844_; lean_object* v_currRecDepth_3845_; lean_object* v_ref_3846_; uint16_t v_optionFlags_3847_; uint8_t v_suppressElabErrors_3848_; uint8_t v_checkDeprecated_3849_; uint8_t v_isRecordingDeps_3850_; lean_object* v_ref_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; 
v_toCold_3844_ = lean_ctor_get(v___y_3841_, 0);
v_currRecDepth_3845_ = lean_ctor_get(v___y_3841_, 1);
v_ref_3846_ = lean_ctor_get(v___y_3841_, 2);
v_optionFlags_3847_ = lean_ctor_get_uint16(v___y_3841_, sizeof(void*)*3);
v_suppressElabErrors_3848_ = lean_ctor_get_uint8(v___y_3841_, sizeof(void*)*3 + 2);
v_checkDeprecated_3849_ = lean_ctor_get_uint8(v___y_3841_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3850_ = lean_ctor_get_uint8(v___y_3841_, sizeof(void*)*3 + 4);
v_ref_3851_ = l_Lean_replaceRef(v_ref_3839_, v_ref_3846_);
lean_inc(v_currRecDepth_3845_);
lean_inc_ref(v_toCold_3844_);
v___x_3852_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3852_, 0, v_toCold_3844_);
lean_ctor_set(v___x_3852_, 1, v_currRecDepth_3845_);
lean_ctor_set(v___x_3852_, 2, v_ref_3851_);
lean_ctor_set_uint16(v___x_3852_, sizeof(void*)*3, v_optionFlags_3847_);
lean_ctor_set_uint8(v___x_3852_, sizeof(void*)*3 + 2, v_suppressElabErrors_3848_);
lean_ctor_set_uint8(v___x_3852_, sizeof(void*)*3 + 3, v_checkDeprecated_3849_);
lean_ctor_set_uint8(v___x_3852_, sizeof(void*)*3 + 4, v_isRecordingDeps_3850_);
v___x_3853_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v_msg_3840_, v___x_3852_, v___y_3842_);
lean_dec_ref_known(v___x_3852_, 3);
return v___x_3853_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_ref_3854_, lean_object* v_msg_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_){
_start:
{
lean_object* v_res_3859_; 
v_res_3859_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_3854_, v_msg_3855_, v___y_3856_, v___y_3857_);
lean_dec(v___y_3857_);
lean_dec_ref(v___y_3856_);
lean_dec(v_ref_3854_);
return v_res_3859_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_3861_; lean_object* v___x_3862_; 
v___x_3861_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0));
v___x_3862_ = l_Lean_stringToMessageData(v___x_3861_);
return v___x_3862_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; 
v___x_3864_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2));
v___x_3865_ = l_Lean_stringToMessageData(v___x_3864_);
return v___x_3865_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_3867_; lean_object* v___x_3868_; 
v___x_3867_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4));
v___x_3868_ = l_Lean_stringToMessageData(v___x_3867_);
return v___x_3868_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_3870_; lean_object* v___x_3871_; 
v___x_3870_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_3871_ = l_Lean_stringToMessageData(v___x_3870_);
return v___x_3871_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_3873_; lean_object* v___x_3874_; 
v___x_3873_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_3874_ = l_Lean_stringToMessageData(v___x_3873_);
return v___x_3874_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_3876_; lean_object* v___x_3877_; 
v___x_3876_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_3877_ = l_Lean_stringToMessageData(v___x_3876_);
return v___x_3877_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_3879_; lean_object* v___x_3880_; 
v___x_3879_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_3880_ = l_Lean_stringToMessageData(v___x_3879_);
return v___x_3880_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_3882_; lean_object* v___x_3883_; 
v___x_3882_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_3883_ = l_Lean_stringToMessageData(v___x_3882_);
return v___x_3883_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; 
v___x_3885_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_3886_ = l_Lean_stringToMessageData(v___x_3885_);
return v___x_3886_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; 
v___x_3888_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_3889_ = l_Lean_stringToMessageData(v___x_3888_);
return v___x_3889_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___x_3891_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_3892_ = l_Lean_stringToMessageData(v___x_3891_);
return v___x_3892_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_3893_, lean_object* v_declHint_3894_, lean_object* v___y_3895_){
_start:
{
lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v_env_3899_; uint8_t v___x_3900_; 
v___x_3897_ = lean_box(0);
v___x_3898_ = lean_st_ref_get(v___y_3895_);
v_env_3899_ = lean_ctor_get(v___x_3898_, 0);
lean_inc_ref(v_env_3899_);
lean_dec(v___x_3898_);
v___x_3900_ = l_Lean_Name_isAnonymous(v_declHint_3894_);
if (v___x_3900_ == 0)
{
uint8_t v_isExporting_3901_; 
v_isExporting_3901_ = lean_ctor_get_uint8(v_env_3899_, sizeof(void*)*13);
if (v_isExporting_3901_ == 0)
{
lean_object* v___x_3902_; 
lean_dec_ref(v_env_3899_);
lean_dec(v_declHint_3894_);
v___x_3902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3902_, 0, v_msg_3893_);
return v___x_3902_;
}
else
{
lean_object* v___x_3903_; uint8_t v___x_3904_; 
lean_inc_ref(v_env_3899_);
v___x_3903_ = l_Lean_Environment_setExporting(v_env_3899_, v___x_3900_);
v___x_3904_ = l_Lean_Environment_contains(v___x_3903_, v_declHint_3894_, v_isExporting_3901_);
if (v___x_3904_ == 0)
{
lean_object* v___x_3905_; 
lean_dec_ref(v___x_3903_);
lean_dec_ref(v_env_3899_);
lean_dec(v_declHint_3894_);
v___x_3905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3905_, 0, v_msg_3893_);
return v___x_3905_;
}
else
{
lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v_c_3911_; lean_object* v___x_3912_; 
v___x_3906_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_3907_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_3908_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3903_);
v___x_3909_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3909_, 0, v___x_3903_);
lean_ctor_set(v___x_3909_, 1, v___x_3906_);
lean_ctor_set(v___x_3909_, 2, v___x_3907_);
lean_ctor_set(v___x_3909_, 3, v___x_3908_);
lean_inc(v_declHint_3894_);
v___x_3910_ = l_Lean_MessageData_ofConstName(v_declHint_3894_, v___x_3900_);
v_c_3911_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_3911_, 0, v___x_3909_);
lean_ctor_set(v_c_3911_, 1, v___x_3910_);
v___x_3912_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3903_, v_declHint_3894_);
lean_dec_ref(v___x_3903_);
if (!lean_is_scalar(v___x_3912_))
{
lean_object* v_val_3920_; lean_object* v___x_3922_; uint8_t v_isShared_3923_; uint8_t v_isSharedCheck_3973_; 
v_val_3920_ = lean_ctor_get(v___x_3912_, 0);
v_isSharedCheck_3973_ = !lean_is_exclusive(v___x_3912_);
if (v_isSharedCheck_3973_ == 0)
{
v___x_3922_ = v___x_3912_;
v_isShared_3923_ = v_isSharedCheck_3973_;
goto v_resetjp_3921_;
}
else
{
lean_inc(v_val_3920_);
lean_dec(v___x_3912_);
v___x_3922_ = lean_box(0);
v_isShared_3923_ = v_isSharedCheck_3973_;
goto v_resetjp_3921_;
}
v_resetjp_3921_:
{
lean_object* v___x_3924_; lean_object* v_modules_3925_; lean_object* v_moduleNames_3926_; lean_object* v_mod_3927_; uint8_t v___x_3942_; 
v___x_3924_ = l_Lean_Environment_header(v_env_3899_);
lean_dec_ref(v_env_3899_);
v_modules_3925_ = lean_ctor_get(v___x_3924_, 3);
lean_inc_ref(v_modules_3925_);
v_moduleNames_3926_ = lean_ctor_get(v___x_3924_, 4);
lean_inc_ref(v_moduleNames_3926_);
lean_dec_ref(v___x_3924_);
v_mod_3927_ = lean_array_get(v___x_3897_, v_moduleNames_3926_, v_val_3920_);
lean_dec_ref(v_moduleNames_3926_);
v___x_3942_ = l_Lean_isPrivateName(v_declHint_3894_);
lean_dec(v_declHint_3894_);
if (v___x_3942_ == 0)
{
lean_object* v___x_3943_; uint8_t v___x_3944_; 
v___x_3943_ = lean_array_get_size(v_modules_3925_);
v___x_3944_ = lean_nat_dec_lt(v_val_3920_, v___x_3943_);
if (v___x_3944_ == 0)
{
lean_dec_ref(v_modules_3925_);
lean_dec(v_val_3920_);
goto v___jp_3928_;
}
else
{
lean_object* v___x_3945_; lean_object* v_toImport_3946_; uint8_t v_isExported_3947_; 
v___x_3945_ = lean_array_fget(v_modules_3925_, v_val_3920_);
lean_dec(v_val_3920_);
lean_dec_ref(v_modules_3925_);
v_toImport_3946_ = lean_ctor_get(v___x_3945_, 0);
lean_inc_ref(v_toImport_3946_);
lean_dec(v___x_3945_);
v_isExported_3947_ = lean_ctor_get_uint8(v_toImport_3946_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3946_);
if (v_isExported_3947_ == 0)
{
goto v___jp_3928_;
}
else
{
lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; 
lean_del_object(v___x_3922_);
v___x_3948_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_3949_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3949_, 0, v___x_3948_);
lean_ctor_set(v___x_3949_, 1, v_c_3911_);
v___x_3950_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_3951_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3951_, 0, v___x_3949_);
lean_ctor_set(v___x_3951_, 1, v___x_3950_);
v___x_3952_ = l_Lean_MessageData_ofName(v_mod_3927_);
lean_inc_ref(v___x_3952_);
v___x_3953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3953_, 0, v___x_3951_);
lean_ctor_set(v___x_3953_, 1, v___x_3952_);
v___x_3954_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_3955_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3953_);
lean_ctor_set(v___x_3955_, 1, v___x_3954_);
v___x_3956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3956_, 0, v___x_3955_);
lean_ctor_set(v___x_3956_, 1, v___x_3952_);
v___x_3957_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_3958_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3958_, 0, v___x_3956_);
lean_ctor_set(v___x_3958_, 1, v___x_3957_);
v___x_3959_ = l_Lean_MessageData_note(v___x_3958_);
v___x_3960_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3960_, 0, v_msg_3893_);
lean_ctor_set(v___x_3960_, 1, v___x_3959_);
v___x_3961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3961_, 0, v___x_3960_);
return v___x_3961_;
}
}
}
else
{
lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; 
lean_dec_ref(v_modules_3925_);
lean_del_object(v___x_3922_);
lean_dec(v_val_3920_);
v___x_3962_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_3963_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3963_, 0, v___x_3962_);
lean_ctor_set(v___x_3963_, 1, v_c_3911_);
v___x_3964_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_3965_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3965_, 0, v___x_3963_);
lean_ctor_set(v___x_3965_, 1, v___x_3964_);
v___x_3966_ = l_Lean_MessageData_ofName(v_mod_3927_);
v___x_3967_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3967_, 0, v___x_3965_);
lean_ctor_set(v___x_3967_, 1, v___x_3966_);
v___x_3968_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_3969_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3969_, 0, v___x_3967_);
lean_ctor_set(v___x_3969_, 1, v___x_3968_);
v___x_3970_ = l_Lean_MessageData_note(v___x_3969_);
v___x_3971_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3971_, 0, v_msg_3893_);
lean_ctor_set(v___x_3971_, 1, v___x_3970_);
v___x_3972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3972_, 0, v___x_3971_);
return v___x_3972_;
}
v___jp_3928_:
{
lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3940_; 
v___x_3929_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_3930_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3929_);
lean_ctor_set(v___x_3930_, 1, v_c_3911_);
v___x_3931_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_3932_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3932_, 0, v___x_3930_);
lean_ctor_set(v___x_3932_, 1, v___x_3931_);
v___x_3933_ = l_Lean_MessageData_ofName(v_mod_3927_);
v___x_3934_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3934_, 0, v___x_3932_);
lean_ctor_set(v___x_3934_, 1, v___x_3933_);
v___x_3935_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_3936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3936_, 0, v___x_3934_);
lean_ctor_set(v___x_3936_, 1, v___x_3935_);
v___x_3937_ = l_Lean_MessageData_note(v___x_3936_);
v___x_3938_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3938_, 0, v_msg_3893_);
lean_ctor_set(v___x_3938_, 1, v___x_3937_);
if (v_isShared_3923_ == 0)
{
lean_ctor_set_tag(v___x_3922_, 0);
lean_ctor_set(v___x_3922_, 0, v___x_3938_);
v___x_3940_ = v___x_3922_;
goto v_reusejp_3939_;
}
else
{
lean_object* v_reuseFailAlloc_3941_; 
v_reuseFailAlloc_3941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3941_, 0, v___x_3938_);
v___x_3940_ = v_reuseFailAlloc_3941_;
goto v_reusejp_3939_;
}
v_reusejp_3939_:
{
return v___x_3940_;
}
}
}
}
else
{
lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; 
lean_dec_ref(v_env_3899_);
lean_dec(v_declHint_3894_);
v___x_3913_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_3914_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3914_, 0, v___x_3913_);
lean_ctor_set(v___x_3914_, 1, v_c_3911_);
v___x_3915_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_3916_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3916_, 0, v___x_3914_);
lean_ctor_set(v___x_3916_, 1, v___x_3915_);
v___x_3917_ = l_Lean_MessageData_note(v___x_3916_);
v___x_3918_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3918_, 0, v_msg_3893_);
lean_ctor_set(v___x_3918_, 1, v___x_3917_);
v___x_3919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3919_, 0, v___x_3918_);
return v___x_3919_;
}
}
}
}
else
{
lean_object* v___x_3974_; 
lean_dec_ref(v_env_3899_);
lean_dec(v_declHint_3894_);
v___x_3974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3974_, 0, v_msg_3893_);
return v___x_3974_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_3975_, lean_object* v_declHint_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_){
_start:
{
lean_object* v_res_3979_; 
v_res_3979_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_3975_, v_declHint_3976_, v___y_3977_);
lean_dec(v___y_3977_);
return v_res_3979_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_msg_3980_, lean_object* v_declHint_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_){
_start:
{
lean_object* v___x_3985_; lean_object* v_a_3986_; lean_object* v___x_3988_; uint8_t v_isShared_3989_; uint8_t v_isSharedCheck_3995_; 
v___x_3985_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_3980_, v_declHint_3981_, v___y_3983_);
v_a_3986_ = lean_ctor_get(v___x_3985_, 0);
v_isSharedCheck_3995_ = !lean_is_exclusive(v___x_3985_);
if (v_isSharedCheck_3995_ == 0)
{
v___x_3988_ = v___x_3985_;
v_isShared_3989_ = v_isSharedCheck_3995_;
goto v_resetjp_3987_;
}
else
{
lean_inc(v_a_3986_);
lean_dec(v___x_3985_);
v___x_3988_ = lean_box(0);
v_isShared_3989_ = v_isSharedCheck_3995_;
goto v_resetjp_3987_;
}
v_resetjp_3987_:
{
lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3993_; 
v___x_3990_ = l_Lean_unknownIdentifierMessageTag;
v___x_3991_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3991_, 0, v___x_3990_);
lean_ctor_set(v___x_3991_, 1, v_a_3986_);
if (v_isShared_3989_ == 0)
{
lean_ctor_set(v___x_3988_, 0, v___x_3991_);
v___x_3993_ = v___x_3988_;
goto v_reusejp_3992_;
}
else
{
lean_object* v_reuseFailAlloc_3994_; 
v_reuseFailAlloc_3994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3994_, 0, v___x_3991_);
v___x_3993_ = v_reuseFailAlloc_3994_;
goto v_reusejp_3992_;
}
v_reusejp_3992_:
{
return v___x_3993_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_msg_3996_, lean_object* v_declHint_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_){
_start:
{
lean_object* v_res_4001_; 
v_res_4001_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_3996_, v_declHint_3997_, v___y_3998_, v___y_3999_);
lean_dec(v___y_3999_);
lean_dec_ref(v___y_3998_);
return v_res_4001_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_ref_4002_, lean_object* v_msg_4003_, lean_object* v_declHint_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_){
_start:
{
lean_object* v___x_4008_; lean_object* v_a_4009_; lean_object* v___x_4010_; 
v___x_4008_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_4003_, v_declHint_4004_, v___y_4005_, v___y_4006_);
v_a_4009_ = lean_ctor_get(v___x_4008_, 0);
lean_inc(v_a_4009_);
lean_dec_ref(v___x_4008_);
v___x_4010_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_4002_, v_a_4009_, v___y_4005_, v___y_4006_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_ref_4011_, lean_object* v_msg_4012_, lean_object* v_declHint_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_){
_start:
{
lean_object* v_res_4017_; 
v_res_4017_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_4011_, v_msg_4012_, v_declHint_4013_, v___y_4014_, v___y_4015_);
lean_dec(v___y_4015_);
lean_dec_ref(v___y_4014_);
lean_dec(v_ref_4011_);
return v_res_4017_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_4018_; lean_object* v___x_4019_; 
v___x_4018_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__2));
v___x_4019_ = l_Lean_stringToMessageData(v___x_4018_);
return v___x_4019_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_4020_, lean_object* v_constName_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_){
_start:
{
lean_object* v___x_4025_; uint8_t v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; 
v___x_4025_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_4026_ = 0;
lean_inc(v_constName_4021_);
v___x_4027_ = l_Lean_MessageData_ofConstName(v_constName_4021_, v___x_4026_);
v___x_4028_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4028_, 0, v___x_4025_);
lean_ctor_set(v___x_4028_, 1, v___x_4027_);
v___x_4029_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg___closed__4);
v___x_4030_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4030_, 0, v___x_4028_);
lean_ctor_set(v___x_4030_, 1, v___x_4029_);
v___x_4031_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_4020_, v___x_4030_, v_constName_4021_, v___y_4022_, v___y_4023_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_4032_, lean_object* v_constName_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_){
_start:
{
lean_object* v_res_4037_; 
v_res_4037_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(v_ref_4032_, v_constName_4033_, v___y_4034_, v___y_4035_);
lean_dec(v___y_4035_);
lean_dec_ref(v___y_4034_);
lean_dec(v_ref_4032_);
return v_res_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(lean_object* v_constName_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_){
_start:
{
lean_object* v_ref_4042_; lean_object* v___x_4043_; 
v_ref_4042_ = lean_ctor_get(v___y_4039_, 2);
v___x_4043_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(v_ref_4042_, v_constName_4038_, v___y_4039_, v___y_4040_);
return v___x_4043_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg___boxed(lean_object* v_constName_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_){
_start:
{
lean_object* v_res_4048_; 
v_res_4048_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(v_constName_4044_, v___y_4045_, v___y_4046_);
lean_dec(v___y_4046_);
lean_dec_ref(v___y_4045_);
return v_res_4048_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0(lean_object* v_constName_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_){
_start:
{
lean_object* v___x_4053_; lean_object* v_env_4054_; uint8_t v___x_4055_; lean_object* v___x_4056_; 
v___x_4053_ = lean_st_ref_get(v___y_4051_);
v_env_4054_ = lean_ctor_get(v___x_4053_, 0);
lean_inc_ref(v_env_4054_);
lean_dec(v___x_4053_);
v___x_4055_ = 0;
v___x_4056_ = l_Lean_Environment_find_x3f(v_env_4054_, v_constName_4049_, v___x_4055_);
lean_dec_ref(v_env_4054_);
if (!lean_is_scalar(v___x_4056_))
{
lean_object* v_val_4058_; lean_object* v___x_4060_; uint8_t v_isShared_4061_; uint8_t v_isSharedCheck_4065_; 
lean_dec(v_constName_4049_);
v_val_4058_ = lean_ctor_get(v___x_4056_, 0);
v_isSharedCheck_4065_ = !lean_is_exclusive(v___x_4056_);
if (v_isSharedCheck_4065_ == 0)
{
v___x_4060_ = v___x_4056_;
v_isShared_4061_ = v_isSharedCheck_4065_;
goto v_resetjp_4059_;
}
else
{
lean_inc(v_val_4058_);
lean_dec(v___x_4056_);
v___x_4060_ = lean_box(0);
v_isShared_4061_ = v_isSharedCheck_4065_;
goto v_resetjp_4059_;
}
v_resetjp_4059_:
{
lean_object* v___x_4063_; 
if (v_isShared_4061_ == 0)
{
lean_ctor_set_tag(v___x_4060_, 0);
v___x_4063_ = v___x_4060_;
goto v_reusejp_4062_;
}
else
{
lean_object* v_reuseFailAlloc_4064_; 
v_reuseFailAlloc_4064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4064_, 0, v_val_4058_);
v___x_4063_ = v_reuseFailAlloc_4064_;
goto v_reusejp_4062_;
}
v_reusejp_4062_:
{
return v___x_4063_;
}
}
}
else
{
lean_object* v___x_4057_; 
v___x_4057_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(v_constName_4049_, v___y_4050_, v___y_4051_);
return v___x_4057_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0___boxed(lean_object* v_constName_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_){
_start:
{
lean_object* v_res_4070_; 
v_res_4070_ = l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0(v_constName_4066_, v___y_4067_, v___y_4068_);
lean_dec(v___y_4068_);
lean_dec_ref(v___y_4067_);
return v_res_4070_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1(void){
_start:
{
lean_object* v___x_4072_; lean_object* v___x_4073_; 
v___x_4072_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__0));
v___x_4073_ = l_Lean_stringToMessageData(v___x_4072_);
return v___x_4073_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3(void){
_start:
{
lean_object* v___x_4075_; lean_object* v___x_4076_; 
v___x_4075_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__2));
v___x_4076_ = l_Lean_stringToMessageData(v___x_4075_);
return v___x_4076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add(lean_object* v_attrName_4077_, lean_object* v_catName_4078_, lean_object* v_declName_4079_, lean_object* v_stx_4080_, uint8_t v_kind_4081_, lean_object* v_a_4082_, lean_object* v_a_4083_){
_start:
{
lean_object* v___y_4086_; lean_object* v___y_4087_; lean_object* v___y_4092_; lean_object* v___y_4093_; lean_object* v___y_4094_; lean_object* v___x_4105_; 
v___x_4105_ = l_Lean_Attribute_Builtin_getPrio(v_stx_4080_, v_a_4082_, v_a_4083_);
if (lean_ptr_tag(v___x_4105_) == 0)
{
lean_object* v_a_4106_; lean_object* v___y_4108_; lean_object* v___y_4109_; uint8_t v___x_4137_; uint8_t v___x_4138_; 
v_a_4106_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4106_);
lean_dec_ref_known(v___x_4105_, 1);
v___x_4137_ = 0;
v___x_4138_ = l_Lean_instBEqAttributeKind_beq(v_kind_4081_, v___x_4137_);
if (v___x_4138_ == 0)
{
lean_object* v___x_4139_; 
lean_dec(v_a_4106_);
lean_dec(v_declName_4079_);
lean_dec(v_catName_4078_);
v___x_4139_ = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(v_attrName_4077_, v_kind_4081_, v_a_4082_, v_a_4083_);
return v___x_4139_;
}
else
{
lean_dec(v_attrName_4077_);
v___y_4108_ = v_a_4082_;
v___y_4109_ = v_a_4083_;
goto v___jp_4107_;
}
v___jp_4107_:
{
lean_object* v___x_4110_; 
lean_inc(v_declName_4079_);
v___x_4110_ = l_Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0(v_declName_4079_, v___y_4108_, v___y_4109_);
if (lean_ptr_tag(v___x_4110_) == 0)
{
lean_object* v_a_4111_; lean_object* v___x_4112_; 
v_a_4111_ = lean_ctor_get(v___x_4110_, 0);
lean_inc(v_a_4111_);
lean_dec_ref_known(v___x_4110_, 1);
v___x_4112_ = l_Lean_ConstantInfo_type(v_a_4111_);
if (lean_ptr_tag(v___x_4112_) == 4)
{
lean_object* v_declName_4113_; 
v_declName_4113_ = lean_ctor_get(v___x_4112_, 0);
lean_inc(v_declName_4113_);
lean_dec_ref_known(v___x_4112_, 2);
if (lean_obj_tag(v_declName_4113_) == 1)
{
lean_object* v_pre_4114_; 
v_pre_4114_ = lean_ctor_get(v_declName_4113_, 0);
lean_inc(v_pre_4114_);
if (lean_obj_tag(v_pre_4114_) == 1)
{
lean_object* v_pre_4115_; 
v_pre_4115_ = lean_ctor_get(v_pre_4114_, 0);
lean_inc(v_pre_4115_);
if (lean_obj_tag(v_pre_4115_) == 1)
{
lean_object* v_pre_4116_; 
v_pre_4116_ = lean_ctor_get(v_pre_4115_, 0);
if (lean_obj_tag(v_pre_4116_) == 0)
{
lean_object* v_str_4117_; lean_object* v_str_4118_; lean_object* v_str_4119_; lean_object* v___x_4120_; uint8_t v___x_4121_; 
v_str_4117_ = lean_ctor_get(v_declName_4113_, 1);
lean_inc_ref(v_str_4117_);
lean_dec_ref_known(v_declName_4113_, 2);
v_str_4118_ = lean_ctor_get(v_pre_4114_, 1);
lean_inc_ref(v_str_4118_);
lean_dec_ref_known(v_pre_4114_, 2);
v_str_4119_ = lean_ctor_get(v_pre_4115_, 1);
lean_inc_ref(v_str_4119_);
lean_dec_ref_known(v_pre_4115_, 2);
v___x_4120_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_4121_ = lean_string_dec_eq(v_str_4119_, v___x_4120_);
lean_dec_ref(v_str_4119_);
if (v___x_4121_ == 0)
{
lean_dec_ref(v_str_4118_);
lean_dec_ref(v_str_4117_);
lean_dec(v_a_4106_);
lean_dec(v_catName_4078_);
v___y_4092_ = v_a_4111_;
v___y_4093_ = v___y_4108_;
v___y_4094_ = v___y_4109_;
goto v___jp_4091_;
}
else
{
lean_object* v___x_4122_; uint8_t v___x_4123_; 
v___x_4122_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__4));
v___x_4123_ = lean_string_dec_eq(v_str_4118_, v___x_4122_);
lean_dec_ref(v_str_4118_);
if (v___x_4123_ == 0)
{
lean_dec_ref(v_str_4117_);
lean_dec(v_a_4106_);
lean_dec(v_catName_4078_);
v___y_4092_ = v_a_4111_;
v___y_4093_ = v___y_4108_;
v___y_4094_ = v___y_4109_;
goto v___jp_4091_;
}
else
{
lean_object* v___x_4124_; uint8_t v___x_4125_; 
v___x_4124_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__5));
v___x_4125_ = lean_string_dec_eq(v_str_4117_, v___x_4124_);
if (v___x_4125_ == 0)
{
uint8_t v___x_4126_; 
v___x_4126_ = lean_string_dec_eq(v_str_4117_, v___x_4122_);
lean_dec_ref(v_str_4117_);
if (v___x_4126_ == 0)
{
lean_dec(v_a_4106_);
lean_dec(v_catName_4078_);
v___y_4092_ = v_a_4111_;
v___y_4093_ = v___y_4108_;
v___y_4094_ = v___y_4109_;
goto v___jp_4091_;
}
else
{
lean_object* v___x_4127_; 
lean_dec(v_a_4111_);
lean_inc(v_declName_4079_);
lean_inc(v_catName_4078_);
v___x_4127_ = l_Lean_Parser_declareLeadingBuiltinParser(v_catName_4078_, v_declName_4079_, v_a_4106_, v___y_4108_, v___y_4109_);
if (lean_ptr_tag(v___x_4127_) == 0)
{
lean_dec_ref_known(v___x_4127_, 1);
v___y_4086_ = v___y_4108_;
v___y_4087_ = v___y_4109_;
goto v___jp_4085_;
}
else
{
lean_dec(v_declName_4079_);
lean_dec(v_catName_4078_);
return v___x_4127_;
}
}
}
else
{
lean_object* v___x_4128_; 
lean_dec_ref(v_str_4117_);
lean_dec(v_a_4111_);
lean_inc(v_declName_4079_);
lean_inc(v_catName_4078_);
v___x_4128_ = l_Lean_Parser_declareTrailingBuiltinParser(v_catName_4078_, v_declName_4079_, v_a_4106_, v___y_4108_, v___y_4109_);
if (lean_ptr_tag(v___x_4128_) == 0)
{
lean_dec_ref_known(v___x_4128_, 1);
v___y_4086_ = v___y_4108_;
v___y_4087_ = v___y_4109_;
goto v___jp_4085_;
}
else
{
lean_dec(v_declName_4079_);
lean_dec(v_catName_4078_);
return v___x_4128_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_4115_, 2);
lean_dec_ref_known(v_pre_4114_, 2);
lean_dec_ref_known(v_declName_4113_, 2);
lean_dec(v_a_4106_);
lean_dec(v_catName_4078_);
v___y_4092_ = v_a_4111_;
v___y_4093_ = v___y_4108_;
v___y_4094_ = v___y_4109_;
goto v___jp_4091_;
}
}
else
{
lean_dec(v_pre_4115_);
lean_dec_ref_known(v_pre_4114_, 2);
lean_dec_ref_known(v_declName_4113_, 2);
lean_dec(v_a_4106_);
lean_dec(v_catName_4078_);
v___y_4092_ = v_a_4111_;
v___y_4093_ = v___y_4108_;
v___y_4094_ = v___y_4109_;
goto v___jp_4091_;
}
}
else
{
lean_dec(v_pre_4114_);
lean_dec_ref_known(v_declName_4113_, 2);
lean_dec(v_a_4106_);
lean_dec(v_catName_4078_);
v___y_4092_ = v_a_4111_;
v___y_4093_ = v___y_4108_;
v___y_4094_ = v___y_4109_;
goto v___jp_4091_;
}
}
else
{
lean_dec(v_declName_4113_);
lean_dec(v_a_4106_);
lean_dec(v_catName_4078_);
v___y_4092_ = v_a_4111_;
v___y_4093_ = v___y_4108_;
v___y_4094_ = v___y_4109_;
goto v___jp_4091_;
}
}
else
{
lean_dec_ref(v___x_4112_);
lean_dec(v_a_4106_);
lean_dec(v_catName_4078_);
v___y_4092_ = v_a_4111_;
v___y_4093_ = v___y_4108_;
v___y_4094_ = v___y_4109_;
goto v___jp_4091_;
}
}
else
{
lean_object* v_a_4129_; lean_object* v___x_4131_; uint8_t v_isShared_4132_; uint8_t v_isSharedCheck_4136_; 
lean_dec(v_a_4106_);
lean_dec(v_declName_4079_);
lean_dec(v_catName_4078_);
v_a_4129_ = lean_ctor_get(v___x_4110_, 0);
v_isSharedCheck_4136_ = !lean_is_exclusive(v___x_4110_);
if (v_isSharedCheck_4136_ == 0)
{
v___x_4131_ = v___x_4110_;
v_isShared_4132_ = v_isSharedCheck_4136_;
goto v_resetjp_4130_;
}
else
{
lean_inc(v_a_4129_);
lean_dec(v___x_4110_);
v___x_4131_ = lean_box(0);
v_isShared_4132_ = v_isSharedCheck_4136_;
goto v_resetjp_4130_;
}
v_resetjp_4130_:
{
lean_object* v___x_4134_; 
if (v_isShared_4132_ == 0)
{
v___x_4134_ = v___x_4131_;
goto v_reusejp_4133_;
}
else
{
lean_object* v_reuseFailAlloc_4135_; 
v_reuseFailAlloc_4135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4135_, 0, v_a_4129_);
v___x_4134_ = v_reuseFailAlloc_4135_;
goto v_reusejp_4133_;
}
v_reusejp_4133_:
{
return v___x_4134_;
}
}
}
}
}
else
{
lean_object* v_a_4140_; lean_object* v___x_4142_; uint8_t v_isShared_4143_; uint8_t v_isSharedCheck_4147_; 
lean_dec(v_declName_4079_);
lean_dec(v_catName_4078_);
lean_dec(v_attrName_4077_);
v_a_4140_ = lean_ctor_get(v___x_4105_, 0);
v_isSharedCheck_4147_ = !lean_is_exclusive(v___x_4105_);
if (v_isSharedCheck_4147_ == 0)
{
v___x_4142_ = v___x_4105_;
v_isShared_4143_ = v_isSharedCheck_4147_;
goto v_resetjp_4141_;
}
else
{
lean_inc(v_a_4140_);
lean_dec(v___x_4105_);
v___x_4142_ = lean_box(0);
v_isShared_4143_ = v_isSharedCheck_4147_;
goto v_resetjp_4141_;
}
v_resetjp_4141_:
{
lean_object* v___x_4145_; 
if (v_isShared_4143_ == 0)
{
v___x_4145_ = v___x_4142_;
goto v_reusejp_4144_;
}
else
{
lean_object* v_reuseFailAlloc_4146_; 
v_reuseFailAlloc_4146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4146_, 0, v_a_4140_);
v___x_4145_ = v_reuseFailAlloc_4146_;
goto v_reusejp_4144_;
}
v_reusejp_4144_:
{
return v___x_4145_;
}
}
}
v___jp_4085_:
{
lean_object* v___x_4088_; 
lean_inc(v_declName_4079_);
v___x_4088_ = l_Lean_declareBuiltinDocStringAndRanges(v_declName_4079_, v___y_4086_, v___y_4087_);
if (lean_ptr_tag(v___x_4088_) == 0)
{
uint8_t v___x_4089_; lean_object* v___x_4090_; 
lean_dec_ref_known(v___x_4088_, 1);
v___x_4089_ = 1;
v___x_4090_ = l_Lean_Parser_runParserAttributeHooks(v_catName_4078_, v_declName_4079_, v___x_4089_, v___y_4086_, v___y_4087_);
return v___x_4090_;
}
else
{
lean_dec(v_declName_4079_);
lean_dec(v_catName_4078_);
return v___x_4088_;
}
}
v___jp_4091_:
{
lean_object* v___x_4095_; uint8_t v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4095_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1, &l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1_once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__1);
v___x_4096_ = 0;
v___x_4097_ = l_Lean_MessageData_ofConstName(v_declName_4079_, v___x_4096_);
v___x_4098_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4098_, 0, v___x_4095_);
lean_ctor_set(v___x_4098_, 1, v___x_4097_);
v___x_4099_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3, &l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3_once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___closed__3);
v___x_4100_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4100_, 0, v___x_4098_);
lean_ctor_set(v___x_4100_, 1, v___x_4099_);
v___x_4101_ = l_Lean_ConstantInfo_type(v___y_4092_);
lean_dec_ref(v___y_4092_);
v___x_4102_ = l_Lean_indentExpr(v___x_4101_);
v___x_4103_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4103_, 0, v___x_4100_);
lean_ctor_set(v___x_4103_, 1, v___x_4102_);
v___x_4104_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_4103_, v___y_4093_, v___y_4094_);
return v___x_4104_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add___boxed(lean_object* v_attrName_4148_, lean_object* v_catName_4149_, lean_object* v_declName_4150_, lean_object* v_stx_4151_, lean_object* v_kind_4152_, lean_object* v_a_4153_, lean_object* v_a_4154_, lean_object* v_a_4155_){
_start:
{
uint8_t v_kind_boxed_4156_; lean_object* v_res_4157_; 
v_kind_boxed_4156_ = lean_unbox(v_kind_4152_);
v_res_4157_ = l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add(v_attrName_4148_, v_catName_4149_, v_declName_4150_, v_stx_4151_, v_kind_boxed_4156_, v_a_4153_, v_a_4154_);
lean_dec(v_a_4154_);
lean_dec_ref(v_a_4153_);
return v_res_4157_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1(lean_object* v_00_u03b1_4158_, lean_object* v_name_4159_, uint8_t v_kind_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_){
_start:
{
lean_object* v___x_4164_; 
v___x_4164_ = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___redArg(v_name_4159_, v_kind_4160_, v___y_4161_, v___y_4162_);
return v___x_4164_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1___boxed(lean_object* v_00_u03b1_4165_, lean_object* v_name_4166_, lean_object* v_kind_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_, lean_object* v___y_4170_){
_start:
{
uint8_t v_kind_boxed_4171_; lean_object* v_res_4172_; 
v_kind_boxed_4171_ = lean_unbox(v_kind_4167_);
v_res_4172_ = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__1(v_00_u03b1_4165_, v_name_4166_, v_kind_boxed_4171_, v___y_4168_, v___y_4169_);
lean_dec(v___y_4169_);
lean_dec_ref(v___y_4168_);
return v_res_4172_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0(lean_object* v_00_u03b1_4173_, lean_object* v_constName_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_){
_start:
{
lean_object* v___x_4178_; 
v___x_4178_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___redArg(v_constName_4174_, v___y_4175_, v___y_4176_);
return v___x_4178_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0___boxed(lean_object* v_00_u03b1_4179_, lean_object* v_constName_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_){
_start:
{
lean_object* v_res_4184_; 
v_res_4184_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0(v_00_u03b1_4179_, v_constName_4180_, v___y_4181_, v___y_4182_);
lean_dec(v___y_4182_);
lean_dec_ref(v___y_4181_);
return v_res_4184_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4185_, lean_object* v_ref_4186_, lean_object* v_constName_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_){
_start:
{
lean_object* v___x_4191_; 
v___x_4191_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___redArg(v_ref_4186_, v_constName_4187_, v___y_4188_, v___y_4189_);
return v___x_4191_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_4192_, lean_object* v_ref_4193_, lean_object* v_constName_4194_, lean_object* v___y_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_){
_start:
{
lean_object* v_res_4198_; 
v_res_4198_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1(v_00_u03b1_4192_, v_ref_4193_, v_constName_4194_, v___y_4195_, v___y_4196_);
lean_dec(v___y_4196_);
lean_dec_ref(v___y_4195_);
lean_dec(v_ref_4193_);
return v_res_4198_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_4199_, lean_object* v_ref_4200_, lean_object* v_msg_4201_, lean_object* v_declHint_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_){
_start:
{
lean_object* v___x_4206_; 
v___x_4206_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_4200_, v_msg_4201_, v_declHint_4202_, v___y_4203_, v___y_4204_);
return v___x_4206_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_4207_, lean_object* v_ref_4208_, lean_object* v_msg_4209_, lean_object* v_declHint_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_){
_start:
{
lean_object* v_res_4214_; 
v_res_4214_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_4207_, v_ref_4208_, v_msg_4209_, v_declHint_4210_, v___y_4211_, v___y_4212_);
lean_dec(v___y_4212_);
lean_dec_ref(v___y_4211_);
lean_dec(v_ref_4208_);
return v_res_4214_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object* v_msg_4215_, lean_object* v_declHint_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_){
_start:
{
lean_object* v___x_4220_; 
v___x_4220_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_4215_, v_declHint_4216_, v___y_4218_);
return v___x_4220_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_4221_, lean_object* v_declHint_4222_, lean_object* v___y_4223_, lean_object* v___y_4224_, lean_object* v___y_4225_){
_start:
{
lean_object* v_res_4226_; 
v_res_4226_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(v_msg_4221_, v_declHint_4222_, v___y_4223_, v___y_4224_);
lean_dec(v___y_4224_);
lean_dec_ref(v___y_4223_);
return v_res_4226_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_4227_, lean_object* v_ref_4228_, lean_object* v_msg_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_){
_start:
{
lean_object* v___x_4233_; 
v___x_4233_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_4228_, v_msg_4229_, v___y_4230_, v___y_4231_);
return v___x_4233_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_4234_, lean_object* v_ref_4235_, lean_object* v_msg_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_){
_start:
{
lean_object* v_res_4240_; 
v_res_4240_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add_spec__0_spec__0_spec__1_spec__3_spec__5(v_00_u03b1_4234_, v_ref_4235_, v_msg_4236_, v___y_4237_, v___y_4238_);
lean_dec(v___y_4238_);
lean_dec_ref(v___y_4237_);
lean_dec(v_ref_4235_);
return v_res_4240_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2(void){
_start:
{
lean_object* v___x_4247_; lean_object* v___x_4248_; 
v___x_4247_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__0));
v___x_4248_ = l_Lean_mkAtom(v___x_4247_);
return v___x_4248_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3(void){
_start:
{
lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; 
v___x_4249_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__2);
v___x_4250_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4251_ = lean_array_push(v___x_4250_, v___x_4249_);
return v___x_4251_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8(void){
_start:
{
lean_object* v___x_4260_; lean_object* v___x_4261_; 
v___x_4260_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__7));
v___x_4261_ = l_Lean_mkAtom(v___x_4260_);
return v___x_4261_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9(void){
_start:
{
lean_object* v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; 
v___x_4262_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__8);
v___x_4263_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4264_ = lean_array_push(v___x_4263_, v___x_4262_);
return v___x_4264_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10(void){
_start:
{
lean_object* v___x_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___x_4265_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__9);
v___x_4266_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__6));
v___x_4267_ = lean_box(2);
v___x_4268_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4268_, 0, v___x_4267_);
lean_ctor_set(v___x_4268_, 1, v___x_4266_);
lean_ctor_set(v___x_4268_, 2, v___x_4265_);
return v___x_4268_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11(void){
_start:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v___x_4269_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__10);
v___x_4270_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__3);
v___x_4271_ = lean_array_push(v___x_4270_, v___x_4269_);
return v___x_4271_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12(void){
_start:
{
lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; 
v___x_4272_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__11);
v___x_4273_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__1));
v___x_4274_ = lean_box(2);
v___x_4275_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4275_, 0, v___x_4274_);
lean_ctor_set(v___x_4275_, 1, v___x_4273_);
lean_ctor_set(v___x_4275_, 2, v___x_4272_);
return v___x_4275_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13(void){
_start:
{
lean_object* v___x_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; 
v___x_4276_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__12);
v___x_4277_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4278_ = lean_array_push(v___x_4277_, v___x_4276_);
return v___x_4278_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14(void){
_start:
{
lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; 
v___x_4279_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__13);
v___x_4280_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__7));
v___x_4281_ = lean_box(2);
v___x_4282_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4282_, 0, v___x_4281_);
lean_ctor_set(v___x_4282_, 1, v___x_4280_);
lean_ctor_set(v___x_4282_, 2, v___x_4279_);
return v___x_4282_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15(void){
_start:
{
lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; 
v___x_4283_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__14);
v___x_4284_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4285_ = lean_array_push(v___x_4284_, v___x_4283_);
return v___x_4285_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16(void){
_start:
{
lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v___x_4289_; 
v___x_4286_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__15);
v___x_4287_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__5));
v___x_4288_ = lean_box(2);
v___x_4289_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4289_, 0, v___x_4288_);
lean_ctor_set(v___x_4289_, 1, v___x_4287_);
lean_ctor_set(v___x_4289_, 2, v___x_4286_);
return v___x_4289_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17(void){
_start:
{
lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; 
v___x_4290_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__16);
v___x_4291_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__3));
v___x_4292_ = lean_array_push(v___x_4291_, v___x_4290_);
return v___x_4292_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18(void){
_start:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; 
v___x_4293_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__17);
v___x_4294_ = ((lean_object*)(l_Lean_Parser_mkInputContext___auto__1___closed__2));
v___x_4295_ = lean_box(2);
v___x_4296_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4296_, 0, v___x_4295_);
lean_ctor_set(v___x_4296_, 1, v___x_4294_);
lean_ctor_set(v___x_4296_, 2, v___x_4293_);
return v___x_4296_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1(void){
_start:
{
lean_object* v___x_4297_; 
v___x_4297_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18);
return v___x_4297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__0(lean_object* v_attrName_4298_, lean_object* v_decl_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_){
_start:
{
lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; 
v___x_4303_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_4304_ = l_Lean_MessageData_ofName(v_attrName_4298_);
v___x_4305_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4305_, 0, v___x_4303_);
lean_ctor_set(v___x_4305_, 1, v___x_4304_);
v___x_4306_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__2___closed__3_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_);
v___x_4307_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4307_, 0, v___x_4305_);
lean_ctor_set(v___x_4307_, 1, v___x_4306_);
v___x_4308_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_4307_, v___y_4300_, v___y_4301_);
return v___x_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed(lean_object* v_attrName_4309_, lean_object* v_decl_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_){
_start:
{
lean_object* v_res_4314_; 
v_res_4314_ = l_Lean_Parser_registerBuiltinParserAttribute___lam__0(v_attrName_4309_, v_decl_4310_, v___y_4311_, v___y_4312_);
lean_dec(v___y_4312_);
lean_dec_ref(v___y_4311_);
lean_dec(v_decl_4310_);
return v_res_4314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__2(lean_object* v_attrName_4315_, lean_object* v_catName_4316_, lean_object* v_declName_4317_, lean_object* v_stx_4318_, uint8_t v_kind_4319_, lean_object* v___y_4320_, lean_object* v___y_4321_){
_start:
{
lean_object* v___x_4323_; 
v___x_4323_ = l___private_Lean_Parser_Extension_0__Lean_Parser_BuiltinParserAttribute_add(v_attrName_4315_, v_catName_4316_, v_declName_4317_, v_stx_4318_, v_kind_4319_, v___y_4320_, v___y_4321_);
return v___x_4323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___lam__2___boxed(lean_object* v_attrName_4324_, lean_object* v_catName_4325_, lean_object* v_declName_4326_, lean_object* v_stx_4327_, lean_object* v_kind_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_){
_start:
{
uint8_t v_kind_boxed_4332_; lean_object* v_res_4333_; 
v_kind_boxed_4332_ = lean_unbox(v_kind_4328_);
v_res_4333_ = l_Lean_Parser_registerBuiltinParserAttribute___lam__2(v_attrName_4324_, v_catName_4325_, v_declName_4326_, v_stx_4327_, v_kind_boxed_4332_, v___y_4329_, v___y_4330_);
lean_dec(v___y_4330_);
lean_dec_ref(v___y_4329_);
return v_res_4333_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinParserAttribute___closed__1(void){
_start:
{
lean_object* v___x_4335_; lean_object* v___x_4336_; 
v___x_4335_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___closed__0));
v___x_4336_ = lean_mk_io_user_error(v___x_4335_);
return v___x_4336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute(lean_object* v_attrName_4339_, lean_object* v_declName_4340_, uint8_t v_behavior_4341_, lean_object* v_ref_4342_){
_start:
{
if (lean_obj_tag(v_declName_4340_) == 1)
{
lean_object* v_pre_4347_; 
v_pre_4347_ = lean_ctor_get(v_declName_4340_, 0);
if (lean_obj_tag(v_pre_4347_) == 1)
{
lean_object* v_pre_4348_; 
v_pre_4348_ = lean_ctor_get(v_pre_4347_, 0);
if (lean_obj_tag(v_pre_4348_) == 1)
{
lean_object* v_pre_4349_; 
v_pre_4349_ = lean_ctor_get(v_pre_4348_, 0);
if (lean_obj_tag(v_pre_4349_) == 1)
{
lean_object* v_pre_4350_; 
v_pre_4350_ = lean_ctor_get(v_pre_4349_, 0);
if (lean_obj_tag(v_pre_4350_) == 0)
{
lean_object* v_str_4351_; lean_object* v_str_4352_; lean_object* v_str_4353_; lean_object* v_str_4354_; lean_object* v___x_4355_; uint8_t v___x_4356_; 
v_str_4351_ = lean_ctor_get(v_declName_4340_, 1);
v_str_4352_ = lean_ctor_get(v_pre_4347_, 1);
v_str_4353_ = lean_ctor_get(v_pre_4348_, 1);
v_str_4354_ = lean_ctor_get(v_pre_4349_, 1);
v___x_4355_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_4356_ = lean_string_dec_eq(v_str_4354_, v___x_4355_);
if (v___x_4356_ == 0)
{
lean_dec_ref_known(v_declName_4340_, 2);
lean_dec(v_ref_4342_);
lean_dec(v_attrName_4339_);
goto v___jp_4344_;
}
else
{
lean_object* v___x_4357_; uint8_t v___x_4358_; 
v___x_4357_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__4));
v___x_4358_ = lean_string_dec_eq(v_str_4353_, v___x_4357_);
if (v___x_4358_ == 0)
{
lean_dec_ref_known(v_declName_4340_, 2);
lean_dec(v_ref_4342_);
lean_dec(v_attrName_4339_);
goto v___jp_4344_;
}
else
{
lean_object* v___x_4359_; uint8_t v___x_4360_; 
v___x_4359_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___closed__2));
v___x_4360_ = lean_string_dec_eq(v_str_4352_, v___x_4359_);
if (v___x_4360_ == 0)
{
lean_dec_ref_known(v_declName_4340_, 2);
lean_dec(v_ref_4342_);
lean_dec(v_attrName_4339_);
goto v___jp_4344_;
}
else
{
lean_object* v___f_4361_; lean_object* v___f_4362_; lean_object* v___x_4363_; lean_object* v_catName_4364_; lean_object* v___f_4365_; lean_object* v___x_4366_; 
lean_inc_n(v_attrName_4339_, 2);
v___f_4361_ = lean_alloc_closure((void*)(l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed), 5, 1);
lean_closure_set(v___f_4361_, 0, v_attrName_4339_);
v___f_4362_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4363_ = lean_box(0);
lean_inc_ref(v_str_4351_);
v_catName_4364_ = l_Lean_Name_str___override(v___x_4363_, v_str_4351_);
lean_inc(v_catName_4364_);
v___f_4365_ = lean_alloc_closure((void*)(l_Lean_Parser_registerBuiltinParserAttribute___lam__2___boxed), 8, 2);
lean_closure_set(v___f_4365_, 0, v_attrName_4339_);
lean_closure_set(v___f_4365_, 1, v_catName_4364_);
v___x_4366_ = l___private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory(v_catName_4364_, v_declName_4340_, v_behavior_4341_);
if (lean_ptr_tag(v___x_4366_) == 0)
{
lean_object* v___x_4367_; uint8_t v___x_4368_; lean_object* v___x_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; 
lean_dec_ref_known(v___x_4366_, 1);
v___x_4367_ = ((lean_object*)(l_Lean_Parser_registerBuiltinParserAttribute___closed__3));
v___x_4368_ = 1;
v___x_4369_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4369_, 0, v_ref_4342_);
lean_ctor_set(v___x_4369_, 1, v_attrName_4339_);
lean_ctor_set(v___x_4369_, 2, v___x_4367_);
lean_ctor_set_uint8(v___x_4369_, sizeof(void*)*3, v___x_4368_);
v___x_4370_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4370_, 0, v___x_4369_);
lean_ctor_set(v___x_4370_, 1, v___f_4365_);
lean_ctor_set(v___x_4370_, 2, v___f_4361_);
lean_ctor_set(v___x_4370_, 3, v___f_4362_);
v___x_4371_ = l_Lean_registerBuiltinAttribute(v___x_4370_);
return v___x_4371_;
}
else
{
lean_dec_ref(v___f_4365_);
lean_dec_ref(v___f_4361_);
lean_dec(v_ref_4342_);
lean_dec(v_attrName_4339_);
return v___x_4366_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_declName_4340_, 2);
lean_dec(v_ref_4342_);
lean_dec(v_attrName_4339_);
goto v___jp_4344_;
}
}
else
{
lean_dec_ref_known(v_declName_4340_, 2);
lean_dec(v_ref_4342_);
lean_dec(v_attrName_4339_);
goto v___jp_4344_;
}
}
else
{
lean_dec_ref_known(v_declName_4340_, 2);
lean_dec(v_ref_4342_);
lean_dec(v_attrName_4339_);
goto v___jp_4344_;
}
}
else
{
lean_dec_ref_known(v_declName_4340_, 2);
lean_dec(v_ref_4342_);
lean_dec(v_attrName_4339_);
goto v___jp_4344_;
}
}
else
{
lean_dec(v_ref_4342_);
lean_dec(v_declName_4340_);
lean_dec(v_attrName_4339_);
goto v___jp_4344_;
}
v___jp_4344_:
{
lean_object* v___x_4345_; lean_object* v___x_4346_; 
v___x_4345_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___closed__1, &l_Lean_Parser_registerBuiltinParserAttribute___closed__1_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___closed__1);
v___x_4346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4346_, 0, v___x_4345_);
return v___x_4346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinParserAttribute___boxed(lean_object* v_attrName_4372_, lean_object* v_declName_4373_, lean_object* v_behavior_4374_, lean_object* v_ref_4375_, lean_object* v_a_4376_){
_start:
{
uint8_t v_behavior_boxed_4377_; lean_object* v_res_4378_; 
v_behavior_boxed_4377_ = lean_unbox(v_behavior_4374_);
v_res_4378_ = l_Lean_Parser_registerBuiltinParserAttribute(v_attrName_4372_, v_declName_4373_, v_behavior_boxed_4377_, v_ref_4375_);
return v_res_4378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0(lean_object* v_kind_4379_, lean_object* v_x_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_){
_start:
{
lean_object* v___x_4384_; lean_object* v_env_4385_; lean_object* v_nextMacroScope_4386_; lean_object* v_ngen_4387_; lean_object* v_auxDeclNGen_4388_; lean_object* v_traceState_4389_; lean_object* v_recordedDeps_4390_; lean_object* v_messages_4391_; lean_object* v_infoState_4392_; lean_object* v_snapshotTasks_4393_; lean_object* v___x_4395_; uint8_t v_isShared_4396_; uint8_t v_isSharedCheck_4405_; 
v___x_4384_ = lean_st_ref_take(v___y_4382_);
v_env_4385_ = lean_ctor_get(v___x_4384_, 0);
v_nextMacroScope_4386_ = lean_ctor_get(v___x_4384_, 1);
v_ngen_4387_ = lean_ctor_get(v___x_4384_, 2);
v_auxDeclNGen_4388_ = lean_ctor_get(v___x_4384_, 3);
v_traceState_4389_ = lean_ctor_get(v___x_4384_, 4);
v_recordedDeps_4390_ = lean_ctor_get(v___x_4384_, 6);
v_messages_4391_ = lean_ctor_get(v___x_4384_, 7);
v_infoState_4392_ = lean_ctor_get(v___x_4384_, 8);
v_snapshotTasks_4393_ = lean_ctor_get(v___x_4384_, 9);
v_isSharedCheck_4405_ = !lean_is_exclusive(v___x_4384_);
if (v_isSharedCheck_4405_ == 0)
{
lean_object* v_unused_4406_; 
v_unused_4406_ = lean_ctor_get(v___x_4384_, 5);
lean_dec(v_unused_4406_);
v___x_4395_ = v___x_4384_;
v_isShared_4396_ = v_isSharedCheck_4405_;
goto v_resetjp_4394_;
}
else
{
lean_inc(v_snapshotTasks_4393_);
lean_inc(v_infoState_4392_);
lean_inc(v_messages_4391_);
lean_inc(v_recordedDeps_4390_);
lean_inc(v_traceState_4389_);
lean_inc(v_auxDeclNGen_4388_);
lean_inc(v_ngen_4387_);
lean_inc(v_nextMacroScope_4386_);
lean_inc(v_env_4385_);
lean_dec(v___x_4384_);
v___x_4395_ = lean_box(0);
v_isShared_4396_ = v_isSharedCheck_4405_;
goto v_resetjp_4394_;
}
v_resetjp_4394_:
{
lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4401_; 
v___x_4397_ = lean_box(0);
v___x_4398_ = l_Lean_Parser_addSyntaxNodeKind(v_env_4385_, v_kind_4379_);
v___x_4399_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg___closed__1);
if (v_isShared_4396_ == 0)
{
lean_ctor_set(v___x_4395_, 5, v___x_4399_);
lean_ctor_set(v___x_4395_, 0, v___x_4398_);
v___x_4401_ = v___x_4395_;
goto v_reusejp_4400_;
}
else
{
lean_object* v_reuseFailAlloc_4404_; 
v_reuseFailAlloc_4404_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4404_, 0, v___x_4398_);
lean_ctor_set(v_reuseFailAlloc_4404_, 1, v_nextMacroScope_4386_);
lean_ctor_set(v_reuseFailAlloc_4404_, 2, v_ngen_4387_);
lean_ctor_set(v_reuseFailAlloc_4404_, 3, v_auxDeclNGen_4388_);
lean_ctor_set(v_reuseFailAlloc_4404_, 4, v_traceState_4389_);
lean_ctor_set(v_reuseFailAlloc_4404_, 5, v___x_4399_);
lean_ctor_set(v_reuseFailAlloc_4404_, 6, v_recordedDeps_4390_);
lean_ctor_set(v_reuseFailAlloc_4404_, 7, v_messages_4391_);
lean_ctor_set(v_reuseFailAlloc_4404_, 8, v_infoState_4392_);
lean_ctor_set(v_reuseFailAlloc_4404_, 9, v_snapshotTasks_4393_);
v___x_4401_ = v_reuseFailAlloc_4404_;
goto v_reusejp_4400_;
}
v_reusejp_4400_:
{
lean_object* v___x_4402_; lean_object* v___x_4403_; 
v___x_4402_ = lean_st_ref_put(v___y_4382_, v___x_4401_);
v___x_4403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4403_, 0, v___x_4397_);
return v___x_4403_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0___boxed(lean_object* v_kind_4407_, lean_object* v_x_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_){
_start:
{
lean_object* v_res_4412_; 
v_res_4412_ = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___lam__0(v_kind_4407_, v_x_4408_, v___y_4409_, v___y_4410_);
lean_dec(v___y_4410_);
lean_dec_ref(v___y_4409_);
return v_res_4412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(lean_object* v_f_4413_, lean_object* v_keys_4414_, lean_object* v_vals_4415_, lean_object* v_i_4416_, lean_object* v_acc_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_){
_start:
{
lean_object* v___x_4421_; uint8_t v___x_4422_; 
v___x_4421_ = lean_array_get_size(v_keys_4414_);
v___x_4422_ = lean_nat_dec_lt(v_i_4416_, v___x_4421_);
if (v___x_4422_ == 0)
{
lean_object* v___x_4423_; 
lean_dec(v_i_4416_);
lean_dec_ref(v_f_4413_);
v___x_4423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4423_, 0, v_acc_4417_);
return v___x_4423_;
}
else
{
lean_object* v_k_4424_; lean_object* v_v_4425_; lean_object* v___x_4426_; 
v_k_4424_ = lean_array_fget_borrowed(v_keys_4414_, v_i_4416_);
v_v_4425_ = lean_array_fget_borrowed(v_vals_4415_, v_i_4416_);
lean_inc_ref(v_f_4413_);
lean_inc(v___y_4419_);
lean_inc_ref(v___y_4418_);
lean_inc(v_v_4425_);
lean_inc(v_k_4424_);
v___x_4426_ = lean_apply_6(v_f_4413_, v_acc_4417_, v_k_4424_, v_v_4425_, v___y_4418_, v___y_4419_, lean_box(0));
if (lean_ptr_tag(v___x_4426_) == 0)
{
lean_object* v_a_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; 
v_a_4427_ = lean_ctor_get(v___x_4426_, 0);
lean_inc(v_a_4427_);
lean_dec_ref_known(v___x_4426_, 1);
v___x_4428_ = lean_unsigned_to_nat(1u);
v___x_4429_ = lean_nat_add(v_i_4416_, v___x_4428_);
lean_dec(v_i_4416_);
v_i_4416_ = v___x_4429_;
v_acc_4417_ = v_a_4427_;
goto _start;
}
else
{
lean_dec(v_i_4416_);
lean_dec_ref(v_f_4413_);
return v___x_4426_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_f_4431_, lean_object* v_keys_4432_, lean_object* v_vals_4433_, lean_object* v_i_4434_, lean_object* v_acc_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_){
_start:
{
lean_object* v_res_4439_; 
v_res_4439_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(v_f_4431_, v_keys_4432_, v_vals_4433_, v_i_4434_, v_acc_4435_, v___y_4436_, v___y_4437_);
lean_dec(v___y_4437_);
lean_dec_ref(v___y_4436_);
lean_dec_ref(v_vals_4433_);
lean_dec_ref(v_keys_4432_);
return v_res_4439_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(lean_object* v_f_4440_, lean_object* v_as_4441_, size_t v_i_4442_, size_t v_stop_4443_, lean_object* v_b_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_){
_start:
{
lean_object* v_a_4449_; lean_object* v___y_4454_; uint8_t v___x_4456_; 
v___x_4456_ = lean_usize_dec_eq(v_i_4442_, v_stop_4443_);
if (v___x_4456_ == 0)
{
lean_object* v___x_4457_; 
v___x_4457_ = lean_array_uget_borrowed(v_as_4441_, v_i_4442_);
switch(lean_obj_tag(v___x_4457_))
{
case 0:
{
lean_object* v_key_4458_; lean_object* v_val_4459_; lean_object* v___x_4460_; 
v_key_4458_ = lean_ctor_get(v___x_4457_, 0);
v_val_4459_ = lean_ctor_get(v___x_4457_, 1);
lean_inc_ref(v_f_4440_);
lean_inc(v___y_4446_);
lean_inc_ref(v___y_4445_);
lean_inc(v_val_4459_);
lean_inc(v_key_4458_);
v___x_4460_ = lean_apply_6(v_f_4440_, v_b_4444_, v_key_4458_, v_val_4459_, v___y_4445_, v___y_4446_, lean_box(0));
v___y_4454_ = v___x_4460_;
goto v___jp_4453_;
}
case 1:
{
lean_object* v_node_4461_; lean_object* v___x_4462_; 
v_node_4461_ = lean_ctor_get(v___x_4457_, 0);
lean_inc(v_node_4461_);
lean_inc_ref(v_f_4440_);
v___x_4462_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4440_, v_node_4461_, v_b_4444_, v___y_4445_, v___y_4446_);
v___y_4454_ = v___x_4462_;
goto v___jp_4453_;
}
case 2:
{
v_a_4449_ = v_b_4444_;
goto v___jp_4448_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4463_; 
lean_dec_ref(v_f_4440_);
v___x_4463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4463_, 0, v_b_4444_);
return v___x_4463_;
}
v___jp_4448_:
{
size_t v___x_4450_; size_t v___x_4451_; 
v___x_4450_ = ((size_t)1ULL);
v___x_4451_ = lean_usize_add(v_i_4442_, v___x_4450_);
v_i_4442_ = v___x_4451_;
v_b_4444_ = v_a_4449_;
goto _start;
}
v___jp_4453_:
{
if (lean_ptr_tag(v___y_4454_) == 0)
{
lean_object* v_a_4455_; 
v_a_4455_ = lean_ctor_get(v___y_4454_, 0);
lean_inc(v_a_4455_);
lean_dec_ref_known(v___y_4454_, 1);
v_a_4449_ = v_a_4455_;
goto v___jp_4448_;
}
else
{
lean_dec_ref(v_f_4440_);
return v___y_4454_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(lean_object* v_f_4464_, lean_object* v_x_4465_, lean_object* v_x_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_){
_start:
{
if (lean_ptr_tag(v_x_4465_) == 0)
{
lean_object* v_es_4470_; lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4483_; 
v_es_4470_ = lean_ctor_get(v_x_4465_, 0);
v_isSharedCheck_4483_ = !lean_is_exclusive(v_x_4465_);
if (v_isSharedCheck_4483_ == 0)
{
v___x_4472_ = v_x_4465_;
v_isShared_4473_ = v_isSharedCheck_4483_;
goto v_resetjp_4471_;
}
else
{
lean_inc(v_es_4470_);
lean_dec(v_x_4465_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4483_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___x_4474_; lean_object* v___x_4475_; uint8_t v___x_4476_; 
v___x_4474_ = lean_unsigned_to_nat(0u);
v___x_4475_ = lean_array_get_size(v_es_4470_);
v___x_4476_ = lean_nat_dec_lt(v___x_4474_, v___x_4475_);
if (v___x_4476_ == 0)
{
lean_object* v___x_4478_; 
lean_dec_ref(v_es_4470_);
lean_dec_ref(v_f_4464_);
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 0, v_x_4466_);
v___x_4478_ = v___x_4472_;
goto v_reusejp_4477_;
}
else
{
lean_object* v_reuseFailAlloc_4479_; 
v_reuseFailAlloc_4479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4479_, 0, v_x_4466_);
v___x_4478_ = v_reuseFailAlloc_4479_;
goto v_reusejp_4477_;
}
v_reusejp_4477_:
{
return v___x_4478_;
}
}
else
{
size_t v___x_4480_; size_t v___x_4481_; lean_object* v___x_4482_; 
lean_del_object(v___x_4472_);
v___x_4480_ = ((size_t)0ULL);
v___x_4481_ = lean_usize_of_nat(v___x_4475_);
v___x_4482_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(v_f_4464_, v_es_4470_, v___x_4480_, v___x_4481_, v_x_4466_, v___y_4467_, v___y_4468_);
lean_dec_ref(v_es_4470_);
return v___x_4482_;
}
}
}
else
{
lean_object* v_ks_4484_; lean_object* v_vs_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; 
v_ks_4484_ = lean_ctor_get(v_x_4465_, 0);
lean_inc_ref(v_ks_4484_);
v_vs_4485_ = lean_ctor_get(v_x_4465_, 1);
lean_inc_ref(v_vs_4485_);
lean_dec_ref_known(v_x_4465_, 2);
v___x_4486_ = lean_unsigned_to_nat(0u);
v___x_4487_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(v_f_4464_, v_ks_4484_, v_vs_4485_, v___x_4486_, v_x_4466_, v___y_4467_, v___y_4468_);
lean_dec_ref(v_vs_4485_);
lean_dec_ref(v_ks_4484_);
return v___x_4487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_f_4488_, lean_object* v_x_4489_, lean_object* v_x_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_){
_start:
{
lean_object* v_res_4494_; 
v_res_4494_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4488_, v_x_4489_, v_x_4490_, v___y_4491_, v___y_4492_);
lean_dec(v___y_4492_);
lean_dec_ref(v___y_4491_);
return v_res_4494_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_f_4495_, lean_object* v_as_4496_, lean_object* v_i_4497_, lean_object* v_stop_4498_, lean_object* v_b_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_){
_start:
{
size_t v_i_boxed_4503_; size_t v_stop_boxed_4504_; lean_object* v_res_4505_; 
v_i_boxed_4503_ = lean_unbox_usize(v_i_4497_);
lean_dec(v_i_4497_);
v_stop_boxed_4504_ = lean_unbox_usize(v_stop_4498_);
lean_dec(v_stop_4498_);
v_res_4505_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(v_f_4495_, v_as_4496_, v_i_boxed_4503_, v_stop_boxed_4504_, v_b_4499_, v___y_4500_, v___y_4501_);
lean_dec(v___y_4501_);
lean_dec_ref(v___y_4500_);
lean_dec_ref(v_as_4496_);
return v_res_4505_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0(lean_object* v_f_4506_, lean_object* v_x_4507_, lean_object* v___y_4508_, lean_object* v___y_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_){
_start:
{
lean_object* v___x_4513_; 
lean_inc(v___y_4511_);
lean_inc_ref(v___y_4510_);
v___x_4513_ = lean_apply_5(v_f_4506_, v___y_4508_, v___y_4509_, v___y_4510_, v___y_4511_, lean_box(0));
return v___x_4513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0___boxed(lean_object* v_f_4514_, lean_object* v_x_4515_, lean_object* v___y_4516_, lean_object* v___y_4517_, lean_object* v___y_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_){
_start:
{
lean_object* v_res_4521_; 
v_res_4521_ = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0(v_f_4514_, v_x_4515_, v___y_4516_, v___y_4517_, v___y_4518_, v___y_4519_);
lean_dec(v___y_4519_);
lean_dec_ref(v___y_4518_);
return v_res_4521_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(lean_object* v_map_4522_, lean_object* v_f_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_){
_start:
{
lean_object* v___f_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; 
v___f_4527_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_4527_, 0, v_f_4523_);
v___x_4528_ = lean_box(0);
v___x_4529_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v___f_4527_, v_map_4522_, v___x_4528_, v___y_4524_, v___y_4525_);
return v___x_4529_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg___boxed(lean_object* v_map_4530_, lean_object* v_f_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_){
_start:
{
lean_object* v_res_4535_; 
v_res_4535_ = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(v_map_4530_, v_f_4531_, v___y_4532_, v___y_4533_);
lean_dec(v___y_4533_);
lean_dec_ref(v___y_4532_);
return v_res_4535_;
}
}
static lean_object* _init_l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1(void){
_start:
{
lean_object* v___x_4537_; lean_object* v___x_4538_; 
v___x_4537_ = ((lean_object*)(l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__0));
v___x_4538_ = l_Lean_stringToMessageData(v___x_4537_);
return v___x_4538_;
}
}
static lean_object* _init_l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2(void){
_start:
{
lean_object* v___x_4539_; lean_object* v___x_4540_; 
v___x_4539_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_updateBuiltinTokens___closed__1));
v___x_4540_ = l_Lean_stringToMessageData(v___x_4539_);
return v___x_4540_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0(uint8_t v_attrKind_4541_, lean_object* v_declName_4542_, lean_object* v_as_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_){
_start:
{
if (!lean_is_scalar(v_as_4543_))
{
lean_object* v_head_4549_; lean_object* v_tail_4550_; lean_object* v___x_4552_; uint8_t v_isShared_4553_; uint8_t v_isSharedCheck_4577_; 
v_head_4549_ = lean_ctor_get(v_as_4543_, 0);
v_tail_4550_ = lean_ctor_get(v_as_4543_, 1);
v_isSharedCheck_4577_ = !lean_is_exclusive(v_as_4543_);
if (v_isSharedCheck_4577_ == 0)
{
v___x_4552_ = v_as_4543_;
v_isShared_4553_ = v_isSharedCheck_4577_;
goto v_resetjp_4551_;
}
else
{
lean_inc(v_tail_4550_);
lean_inc(v_head_4549_);
lean_dec(v_as_4543_);
v___x_4552_ = lean_box(0);
v_isShared_4553_ = v_isSharedCheck_4577_;
goto v_resetjp_4551_;
}
v_resetjp_4551_:
{
uint8_t v___x_4554_; lean_object* v___x_4555_; 
v___x_4554_ = 0;
v___x_4555_ = l_Lean_Parser_addToken(v_head_4549_, v_attrKind_4541_, v___y_4544_, v___y_4545_);
if (lean_ptr_tag(v___x_4555_) == 0)
{
lean_dec_ref_known(v___x_4555_, 1);
lean_del_object(v___x_4552_);
v_as_4543_ = v_tail_4550_;
goto _start;
}
else
{
lean_object* v_a_4557_; uint8_t v___x_4558_; 
lean_dec(v_tail_4550_);
v_a_4557_ = lean_ctor_get(v___x_4555_, 0);
lean_inc(v_a_4557_);
v___x_4558_ = l_Lean_Exception_isInterrupt(v_a_4557_);
if (v___x_4558_ == 0)
{
uint8_t v___x_4559_; 
lean_inc(v_a_4557_);
v___x_4559_ = l_Lean_Exception_isRuntime(v_a_4557_);
if (v___x_4559_ == 0)
{
if (lean_obj_tag(v_a_4557_) == 0)
{
lean_object* v_msg_4560_; lean_object* v___x_4562_; uint8_t v_isShared_4563_; uint8_t v_isSharedCheck_4575_; 
lean_dec_ref_known(v___x_4555_, 1);
v_msg_4560_ = lean_ctor_get(v_a_4557_, 1);
v_isSharedCheck_4575_ = !lean_is_exclusive(v_a_4557_);
if (v_isSharedCheck_4575_ == 0)
{
lean_object* v_unused_4576_; 
v_unused_4576_ = lean_ctor_get(v_a_4557_, 0);
lean_dec(v_unused_4576_);
v___x_4562_ = v_a_4557_;
v_isShared_4563_ = v_isSharedCheck_4575_;
goto v_resetjp_4561_;
}
else
{
lean_inc(v_msg_4560_);
lean_dec(v_a_4557_);
v___x_4562_ = lean_box(0);
v_isShared_4563_ = v_isSharedCheck_4575_;
goto v_resetjp_4561_;
}
v_resetjp_4561_:
{
lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4567_; 
v___x_4564_ = lean_obj_once(&l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1, &l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1_once, _init_l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__1);
v___x_4565_ = l_Lean_MessageData_ofConstName(v_declName_4542_, v___x_4554_);
if (v_isShared_4563_ == 0)
{
lean_ctor_set_tag(v___x_4562_, 8);
lean_ctor_set(v___x_4562_, 1, v___x_4565_);
lean_ctor_set(v___x_4562_, 0, v___x_4564_);
v___x_4567_ = v___x_4562_;
goto v_reusejp_4566_;
}
else
{
lean_object* v_reuseFailAlloc_4574_; 
v_reuseFailAlloc_4574_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4574_, 0, v___x_4564_);
lean_ctor_set(v_reuseFailAlloc_4574_, 1, v___x_4565_);
v___x_4567_ = v_reuseFailAlloc_4574_;
goto v_reusejp_4566_;
}
v_reusejp_4566_:
{
lean_object* v___x_4568_; lean_object* v___x_4570_; 
v___x_4568_ = lean_obj_once(&l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2, &l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2_once, _init_l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___closed__2);
if (v_isShared_4553_ == 0)
{
lean_ctor_set_tag(v___x_4552_, 8);
lean_ctor_set(v___x_4552_, 1, v___x_4568_);
lean_ctor_set(v___x_4552_, 0, v___x_4567_);
v___x_4570_ = v___x_4552_;
goto v_reusejp_4569_;
}
else
{
lean_object* v_reuseFailAlloc_4573_; 
v_reuseFailAlloc_4573_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4573_, 0, v___x_4567_);
lean_ctor_set(v_reuseFailAlloc_4573_, 1, v___x_4568_);
v___x_4570_ = v_reuseFailAlloc_4573_;
goto v_reusejp_4569_;
}
v_reusejp_4569_:
{
lean_object* v___x_4571_; lean_object* v___x_4572_; 
v___x_4571_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4571_, 0, v___x_4570_);
lean_ctor_set(v___x_4571_, 1, v_msg_4560_);
v___x_4572_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_4571_, v___y_4544_, v___y_4545_);
return v___x_4572_;
}
}
}
}
else
{
lean_dec(v_a_4557_);
lean_del_object(v___x_4552_);
lean_dec(v_declName_4542_);
return v___x_4555_;
}
}
else
{
lean_dec(v_a_4557_);
lean_del_object(v___x_4552_);
lean_dec(v_declName_4542_);
return v___x_4555_;
}
}
else
{
lean_dec(v_a_4557_);
lean_del_object(v___x_4552_);
lean_dec(v_declName_4542_);
return v___x_4555_;
}
}
}
}
else
{
lean_object* v___x_4547_; lean_object* v___x_4548_; 
lean_dec(v_declName_4542_);
v___x_4547_ = lean_box(0);
v___x_4548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4548_, 0, v___x_4547_);
return v___x_4548_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0___boxed(lean_object* v_attrKind_4578_, lean_object* v_declName_4579_, lean_object* v_as_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_){
_start:
{
uint8_t v_attrKind_boxed_4584_; lean_object* v_res_4585_; 
v_attrKind_boxed_4584_ = lean_unbox(v_attrKind_4578_);
v_res_4585_ = l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0(v_attrKind_boxed_4584_, v_declName_4579_, v_as_4580_, v___y_4581_, v___y_4582_);
lean_dec(v___y_4582_);
lean_dec_ref(v___y_4581_);
return v_res_4585_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(lean_object* v_catName_4587_, lean_object* v_declName_4588_, lean_object* v_stx_4589_, uint8_t v_attrKind_4590_, lean_object* v_a_4591_, lean_object* v_a_4592_){
_start:
{
lean_object* v___f_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; 
v___f_4594_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___closed__0));
v___x_4595_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_4596_ = l_Lean_Attribute_Builtin_getPrio(v_stx_4589_, v_a_4591_, v_a_4592_);
if (lean_ptr_tag(v___x_4596_) == 0)
{
lean_object* v_a_4597_; lean_object* v___x_4598_; lean_object* v_env_4599_; lean_object* v___x_4600_; lean_object* v_ext_4601_; lean_object* v_toEnvExtension_4602_; lean_object* v_asyncMode_4603_; uint8_t v___x_4604_; lean_object* v___x_4605_; lean_object* v_categories_4606_; lean_object* v___x_4607_; lean_object* v_env_4608_; lean_object* v_ref_4609_; lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; 
v_a_4597_ = lean_ctor_get(v___x_4596_, 0);
lean_inc(v_a_4597_);
lean_dec_ref_known(v___x_4596_, 1);
v___x_4598_ = lean_st_ref_get(v_a_4592_);
v_env_4599_ = lean_ctor_get(v___x_4598_, 0);
lean_inc_ref(v_env_4599_);
lean_dec(v___x_4598_);
v___x_4600_ = l_Lean_Parser_parserExtension;
v_ext_4601_ = lean_ctor_get(v___x_4600_, 1);
v_toEnvExtension_4602_ = lean_ctor_get(v_ext_4601_, 0);
v_asyncMode_4603_ = lean_ctor_get(v_toEnvExtension_4602_, 2);
v___x_4604_ = 0;
v___x_4605_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_4595_, v___x_4600_, v_env_4599_, v_asyncMode_4603_, v___x_4604_);
lean_dec_ref(v_env_4599_);
v_categories_4606_ = lean_ctor_get(v___x_4605_, 2);
lean_inc_ref_n(v_categories_4606_, 2);
lean_dec(v___x_4605_);
v___x_4607_ = lean_st_ref_get(v_a_4592_);
v_env_4608_ = lean_ctor_get(v___x_4607_, 0);
lean_inc_ref(v_env_4608_);
lean_dec(v___x_4607_);
v_ref_4609_ = lean_ctor_get(v_a_4591_, 2);
v___x_4610_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4591_);
v___x_4611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4611_, 0, v_env_4608_);
lean_ctor_set(v___x_4611_, 1, v___x_4610_);
lean_inc(v_declName_4588_);
v___x_4612_ = l_Lean_Parser_mkParserOfConstant(v_categories_4606_, v_declName_4588_, v___x_4611_);
lean_dec_ref_known(v___x_4611_, 2);
if (lean_ptr_tag(v___x_4612_) == 0)
{
lean_object* v_a_4613_; lean_object* v_snd_4614_; lean_object* v_info_4615_; lean_object* v_fst_4616_; lean_object* v_collectTokens_4617_; lean_object* v_collectKinds_4618_; lean_object* v___x_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; 
v_a_4613_ = lean_ctor_get(v___x_4612_, 0);
lean_inc(v_a_4613_);
lean_dec_ref_known(v___x_4612_, 1);
v_snd_4614_ = lean_ctor_get(v_a_4613_, 1);
lean_inc(v_snd_4614_);
v_info_4615_ = lean_ctor_get(v_snd_4614_, 0);
v_fst_4616_ = lean_ctor_get(v_a_4613_, 0);
lean_inc(v_fst_4616_);
lean_dec(v_a_4613_);
v_collectTokens_4617_ = lean_ctor_get(v_info_4615_, 0);
v_collectKinds_4618_ = lean_ctor_get(v_info_4615_, 1);
v___x_4619_ = lean_box(0);
lean_inc_ref(v_collectTokens_4617_);
v___x_4620_ = lean_apply_1(v_collectTokens_4617_, v___x_4619_);
lean_inc(v_declName_4588_);
v___x_4621_ = l_List_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__0(v_attrKind_4590_, v_declName_4588_, v___x_4620_, v_a_4591_, v_a_4592_);
if (lean_ptr_tag(v___x_4621_) == 0)
{
lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; 
lean_dec_ref_known(v___x_4621_, 1);
v___x_4622_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_);
lean_inc_ref(v_collectKinds_4618_);
v___x_4623_ = lean_apply_1(v_collectKinds_4618_, v___x_4622_);
v___x_4624_ = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(v___x_4623_, v___f_4594_, v_a_4591_, v_a_4592_);
if (lean_ptr_tag(v___x_4624_) == 0)
{
lean_object* v___x_4626_; uint8_t v_isShared_4627_; uint8_t v_isSharedCheck_4646_; 
v_isSharedCheck_4646_ = !lean_is_exclusive(v___x_4624_);
if (v_isSharedCheck_4646_ == 0)
{
lean_object* v_unused_4647_; 
v_unused_4647_ = lean_ctor_get(v___x_4624_, 0);
lean_dec(v_unused_4647_);
v___x_4626_ = v___x_4624_;
v_isShared_4627_ = v_isSharedCheck_4646_;
goto v_resetjp_4625_;
}
else
{
lean_dec(v___x_4624_);
v___x_4626_ = lean_box(0);
v_isShared_4627_ = v_isSharedCheck_4646_;
goto v_resetjp_4625_;
}
v_resetjp_4625_:
{
lean_object* v___x_4628_; uint8_t v___x_4629_; uint8_t v___x_4630_; lean_object* v___x_4631_; 
lean_inc(v_a_4597_);
lean_inc(v_snd_4614_);
lean_inc_n(v_declName_4588_, 2);
lean_inc_n(v_catName_4587_, 2);
v___x_4628_ = lean_alloc_ctor(3, 4, 1);
lean_ctor_set(v___x_4628_, 0, v_catName_4587_);
lean_ctor_set(v___x_4628_, 1, v_declName_4588_);
lean_ctor_set(v___x_4628_, 2, v_snd_4614_);
lean_ctor_set(v___x_4628_, 3, v_a_4597_);
v___x_4629_ = lean_unbox(v_fst_4616_);
lean_ctor_set_uint8(v___x_4628_, sizeof(void*)*4, v___x_4629_);
v___x_4630_ = lean_unbox(v_fst_4616_);
lean_dec(v_fst_4616_);
v___x_4631_ = l_Lean_Parser_addParser(v_categories_4606_, v_catName_4587_, v_declName_4588_, v___x_4630_, v_snd_4614_, v_a_4597_);
if (lean_ptr_tag(v___x_4631_) == 0)
{
lean_object* v_a_4632_; lean_object* v___x_4634_; uint8_t v_isShared_4635_; uint8_t v_isSharedCheck_4643_; 
lean_dec_ref_known(v___x_4628_, 4);
lean_dec(v_declName_4588_);
lean_dec(v_catName_4587_);
v_a_4632_ = lean_ctor_get(v___x_4631_, 0);
v_isSharedCheck_4643_ = !lean_is_exclusive(v___x_4631_);
if (v_isSharedCheck_4643_ == 0)
{
v___x_4634_ = v___x_4631_;
v_isShared_4635_ = v_isSharedCheck_4643_;
goto v_resetjp_4633_;
}
else
{
lean_inc(v_a_4632_);
lean_dec(v___x_4631_);
v___x_4634_ = lean_box(0);
v_isShared_4635_ = v_isSharedCheck_4643_;
goto v_resetjp_4633_;
}
v_resetjp_4633_:
{
lean_object* v___x_4637_; 
if (v_isShared_4635_ == 0)
{
lean_ctor_set_tag(v___x_4634_, 3);
v___x_4637_ = v___x_4634_;
goto v_reusejp_4636_;
}
else
{
lean_object* v_reuseFailAlloc_4642_; 
v_reuseFailAlloc_4642_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4642_, 0, v_a_4632_);
v___x_4637_ = v_reuseFailAlloc_4642_;
goto v_reusejp_4636_;
}
v_reusejp_4636_:
{
lean_object* v___x_4639_; 
if (v_isShared_4627_ == 0)
{
lean_ctor_set(v___x_4626_, 0, v___x_4637_);
v___x_4639_ = v___x_4626_;
goto v_reusejp_4638_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v___x_4637_);
v___x_4639_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4638_;
}
v_reusejp_4638_:
{
lean_object* v___x_4640_; 
v___x_4640_ = l_Lean_throwError___at___00__private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2__spec__0___redArg(v___x_4639_, v_a_4591_, v_a_4592_);
return v___x_4640_;
}
}
}
}
else
{
lean_object* v___x_4644_; lean_object* v___x_4645_; 
lean_dec_ref_known(v___x_4631_, 1);
lean_del_object(v___x_4626_);
v___x_4644_ = l_Lean_ScopedEnvExtension_add___at___00Lean_Parser_addToken_spec__1___redArg(v___x_4600_, v___x_4628_, v_attrKind_4590_, v_a_4591_, v_a_4592_);
lean_dec_ref(v___x_4644_);
v___x_4645_ = l_Lean_Parser_runParserAttributeHooks(v_catName_4587_, v_declName_4588_, v___x_4604_, v_a_4591_, v_a_4592_);
return v___x_4645_;
}
}
}
else
{
lean_dec(v_fst_4616_);
lean_dec(v_snd_4614_);
lean_dec_ref(v_categories_4606_);
lean_dec(v_a_4597_);
lean_dec(v_declName_4588_);
lean_dec(v_catName_4587_);
return v___x_4624_;
}
}
else
{
lean_dec(v_fst_4616_);
lean_dec(v_snd_4614_);
lean_dec_ref(v_categories_4606_);
lean_dec(v_a_4597_);
lean_dec(v_declName_4588_);
lean_dec(v_catName_4587_);
return v___x_4621_;
}
}
else
{
lean_object* v_a_4648_; lean_object* v___x_4650_; uint8_t v_isShared_4651_; uint8_t v_isSharedCheck_4659_; 
lean_dec_ref(v_categories_4606_);
lean_dec(v_a_4597_);
lean_dec(v_declName_4588_);
lean_dec(v_catName_4587_);
v_a_4648_ = lean_ctor_get(v___x_4612_, 0);
v_isSharedCheck_4659_ = !lean_is_exclusive(v___x_4612_);
if (v_isSharedCheck_4659_ == 0)
{
v___x_4650_ = v___x_4612_;
v_isShared_4651_ = v_isSharedCheck_4659_;
goto v_resetjp_4649_;
}
else
{
lean_inc(v_a_4648_);
lean_dec(v___x_4612_);
v___x_4650_ = lean_box(0);
v_isShared_4651_ = v_isSharedCheck_4659_;
goto v_resetjp_4649_;
}
v_resetjp_4649_:
{
lean_object* v___x_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4657_; 
v___x_4652_ = lean_io_error_to_string(v_a_4648_);
v___x_4653_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4653_, 0, v___x_4652_);
v___x_4654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4654_, 0, v___x_4653_);
lean_inc(v_ref_4609_);
v___x_4655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4655_, 0, v_ref_4609_);
lean_ctor_set(v___x_4655_, 1, v___x_4654_);
if (v_isShared_4651_ == 0)
{
lean_ctor_set(v___x_4650_, 0, v___x_4655_);
v___x_4657_ = v___x_4650_;
goto v_reusejp_4656_;
}
else
{
lean_object* v_reuseFailAlloc_4658_; 
v_reuseFailAlloc_4658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4658_, 0, v___x_4655_);
v___x_4657_ = v_reuseFailAlloc_4658_;
goto v_reusejp_4656_;
}
v_reusejp_4656_:
{
return v___x_4657_;
}
}
}
}
else
{
lean_object* v_a_4660_; lean_object* v___x_4662_; uint8_t v_isShared_4663_; uint8_t v_isSharedCheck_4667_; 
lean_dec(v_declName_4588_);
lean_dec(v_catName_4587_);
v_a_4660_ = lean_ctor_get(v___x_4596_, 0);
v_isSharedCheck_4667_ = !lean_is_exclusive(v___x_4596_);
if (v_isSharedCheck_4667_ == 0)
{
v___x_4662_ = v___x_4596_;
v_isShared_4663_ = v_isSharedCheck_4667_;
goto v_resetjp_4661_;
}
else
{
lean_inc(v_a_4660_);
lean_dec(v___x_4596_);
v___x_4662_ = lean_box(0);
v_isShared_4663_ = v_isSharedCheck_4667_;
goto v_resetjp_4661_;
}
v_resetjp_4661_:
{
lean_object* v___x_4665_; 
if (v_isShared_4663_ == 0)
{
v___x_4665_ = v___x_4662_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4666_; 
v_reuseFailAlloc_4666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4666_, 0, v_a_4660_);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg___boxed(lean_object* v_catName_4668_, lean_object* v_declName_4669_, lean_object* v_stx_4670_, lean_object* v_attrKind_4671_, lean_object* v_a_4672_, lean_object* v_a_4673_, lean_object* v_a_4674_){
_start:
{
uint8_t v_attrKind_boxed_4675_; lean_object* v_res_4676_; 
v_attrKind_boxed_4675_ = lean_unbox(v_attrKind_4671_);
v_res_4676_ = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(v_catName_4668_, v_declName_4669_, v_stx_4670_, v_attrKind_boxed_4675_, v_a_4672_, v_a_4673_);
lean_dec(v_a_4673_);
lean_dec_ref(v_a_4672_);
return v_res_4676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add(lean_object* v___attrName_4677_, lean_object* v_catName_4678_, lean_object* v_declName_4679_, lean_object* v_stx_4680_, uint8_t v_attrKind_4681_, lean_object* v_a_4682_, lean_object* v_a_4683_){
_start:
{
lean_object* v___x_4685_; 
v___x_4685_ = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(v_catName_4678_, v_declName_4679_, v_stx_4680_, v_attrKind_4681_, v_a_4682_, v_a_4683_);
return v___x_4685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___boxed(lean_object* v___attrName_4686_, lean_object* v_catName_4687_, lean_object* v_declName_4688_, lean_object* v_stx_4689_, lean_object* v_attrKind_4690_, lean_object* v_a_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_){
_start:
{
uint8_t v_attrKind_boxed_4694_; lean_object* v_res_4695_; 
v_attrKind_boxed_4694_ = lean_unbox(v_attrKind_4690_);
v_res_4695_ = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add(v___attrName_4686_, v_catName_4687_, v_declName_4688_, v_stx_4689_, v_attrKind_boxed_4694_, v_a_4691_, v_a_4692_);
lean_dec(v_a_4692_);
lean_dec_ref(v_a_4691_);
lean_dec(v___attrName_4686_);
return v_res_4695_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1(lean_object* v_00_u03b2_4696_, lean_object* v_map_4697_, lean_object* v_f_4698_, lean_object* v___y_4699_, lean_object* v___y_4700_){
_start:
{
lean_object* v___x_4702_; 
v___x_4702_ = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___redArg(v_map_4697_, v_f_4698_, v___y_4699_, v___y_4700_);
return v___x_4702_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1___boxed(lean_object* v_00_u03b2_4703_, lean_object* v_map_4704_, lean_object* v_f_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_){
_start:
{
lean_object* v_res_4709_; 
v_res_4709_ = l_Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1(v_00_u03b2_4703_, v_map_4704_, v_f_4705_, v___y_4706_, v___y_4707_);
lean_dec(v___y_4707_);
lean_dec_ref(v___y_4706_);
return v_res_4709_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg(lean_object* v_map_4710_, lean_object* v_f_4711_, lean_object* v_init_4712_, lean_object* v___y_4713_, lean_object* v___y_4714_){
_start:
{
lean_object* v___x_4716_; 
v___x_4716_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4711_, v_map_4710_, v_init_4712_, v___y_4713_, v___y_4714_);
return v___x_4716_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg___boxed(lean_object* v_map_4717_, lean_object* v_f_4718_, lean_object* v_init_4719_, lean_object* v___y_4720_, lean_object* v___y_4721_, lean_object* v___y_4722_){
_start:
{
lean_object* v_res_4723_; 
v_res_4723_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___redArg(v_map_4717_, v_f_4718_, v_init_4719_, v___y_4720_, v___y_4721_);
lean_dec(v___y_4721_);
lean_dec_ref(v___y_4720_);
return v_res_4723_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1(lean_object* v_00_u03c3_4724_, lean_object* v_00_u03b2_4725_, lean_object* v_map_4726_, lean_object* v_f_4727_, lean_object* v_init_4728_, lean_object* v___y_4729_, lean_object* v___y_4730_){
_start:
{
lean_object* v___x_4732_; 
v___x_4732_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4727_, v_map_4726_, v_init_4728_, v___y_4729_, v___y_4730_);
return v___x_4732_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1___boxed(lean_object* v_00_u03c3_4733_, lean_object* v_00_u03b2_4734_, lean_object* v_map_4735_, lean_object* v_f_4736_, lean_object* v_init_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_){
_start:
{
lean_object* v_res_4741_; 
v_res_4741_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1(v_00_u03c3_4733_, v_00_u03b2_4734_, v_map_4735_, v_f_4736_, v_init_4737_, v___y_4738_, v___y_4739_);
lean_dec(v___y_4739_);
lean_dec_ref(v___y_4738_);
return v_res_4741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2(lean_object* v_00_u03c3_4742_, lean_object* v_00_u03b1_4743_, lean_object* v_00_u03b2_4744_, lean_object* v_f_4745_, lean_object* v_x_4746_, lean_object* v_x_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_){
_start:
{
lean_object* v___x_4751_; 
v___x_4751_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___redArg(v_f_4745_, v_x_4746_, v_x_4747_, v___y_4748_, v___y_4749_);
return v___x_4751_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03c3_4752_, lean_object* v_00_u03b1_4753_, lean_object* v_00_u03b2_4754_, lean_object* v_f_4755_, lean_object* v_x_4756_, lean_object* v_x_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_){
_start:
{
lean_object* v_res_4761_; 
v_res_4761_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2(v_00_u03c3_4752_, v_00_u03b1_4753_, v_00_u03b2_4754_, v_f_4755_, v_x_4756_, v_x_4757_, v___y_4758_, v___y_4759_);
lean_dec(v___y_4759_);
lean_dec_ref(v___y_4758_);
return v_res_4761_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_4762_, lean_object* v_00_u03b2_4763_, lean_object* v_00_u03c3_4764_, lean_object* v_f_4765_, lean_object* v_as_4766_, size_t v_i_4767_, size_t v_stop_4768_, lean_object* v_b_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_){
_start:
{
lean_object* v___x_4773_; 
v___x_4773_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___redArg(v_f_4765_, v_as_4766_, v_i_4767_, v_stop_4768_, v_b_4769_, v___y_4770_, v___y_4771_);
return v___x_4773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4774_, lean_object* v_00_u03b2_4775_, lean_object* v_00_u03c3_4776_, lean_object* v_f_4777_, lean_object* v_as_4778_, lean_object* v_i_4779_, lean_object* v_stop_4780_, lean_object* v_b_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_){
_start:
{
size_t v_i_boxed_4785_; size_t v_stop_boxed_4786_; lean_object* v_res_4787_; 
v_i_boxed_4785_ = lean_unbox_usize(v_i_4779_);
lean_dec(v_i_4779_);
v_stop_boxed_4786_ = lean_unbox_usize(v_stop_4780_);
lean_dec(v_stop_4780_);
v_res_4787_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__3(v_00_u03b1_4774_, v_00_u03b2_4775_, v_00_u03c3_4776_, v_f_4777_, v_as_4778_, v_i_boxed_4785_, v_stop_boxed_4786_, v_b_4781_, v___y_4782_, v___y_4783_);
lean_dec(v___y_4783_);
lean_dec_ref(v___y_4782_);
lean_dec_ref(v_as_4778_);
return v_res_4787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4(lean_object* v_00_u03c3_4788_, lean_object* v_00_u03b1_4789_, lean_object* v_00_u03b2_4790_, lean_object* v_f_4791_, lean_object* v_keys_4792_, lean_object* v_vals_4793_, lean_object* v_heq_4794_, lean_object* v_i_4795_, lean_object* v_acc_4796_, lean_object* v___y_4797_, lean_object* v___y_4798_){
_start:
{
lean_object* v___x_4800_; 
v___x_4800_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___redArg(v_f_4791_, v_keys_4792_, v_vals_4793_, v_i_4795_, v_acc_4796_, v___y_4797_, v___y_4798_);
return v___x_4800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03c3_4801_, lean_object* v_00_u03b1_4802_, lean_object* v_00_u03b2_4803_, lean_object* v_f_4804_, lean_object* v_keys_4805_, lean_object* v_vals_4806_, lean_object* v_heq_4807_, lean_object* v_i_4808_, lean_object* v_acc_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_){
_start:
{
lean_object* v_res_4813_; 
v_res_4813_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00__private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add_spec__1_spec__1_spec__2_spec__4(v_00_u03c3_4801_, v_00_u03b1_4802_, v_00_u03b2_4803_, v_f_4804_, v_keys_4805_, v_vals_4806_, v_heq_4807_, v_i_4808_, v_acc_4809_, v___y_4810_, v___y_4811_);
lean_dec(v___y_4811_);
lean_dec_ref(v___y_4810_);
lean_dec_ref(v_vals_4806_);
lean_dec_ref(v_keys_4805_);
return v_res_4813_;
}
}
static lean_object* _init_l_Lean_Parser_mkParserAttributeImpl___auto__1(void){
_start:
{
lean_object* v___x_4814_; 
v___x_4814_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18);
return v___x_4814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl___lam__1(lean_object* v_catName_4815_, lean_object* v_declName_4816_, lean_object* v_stx_4817_, uint8_t v_attrKind_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_){
_start:
{
lean_object* v___x_4822_; 
v___x_4822_ = l___private_Lean_Parser_Extension_0__Lean_Parser_ParserAttribute_add___redArg(v_catName_4815_, v_declName_4816_, v_stx_4817_, v_attrKind_4818_, v___y_4819_, v___y_4820_);
return v___x_4822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl___lam__1___boxed(lean_object* v_catName_4823_, lean_object* v_declName_4824_, lean_object* v_stx_4825_, lean_object* v_attrKind_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_){
_start:
{
uint8_t v_attrKind_boxed_4830_; lean_object* v_res_4831_; 
v_attrKind_boxed_4830_ = lean_unbox(v_attrKind_4826_);
v_res_4831_ = l_Lean_Parser_mkParserAttributeImpl___lam__1(v_catName_4823_, v_declName_4824_, v_stx_4825_, v_attrKind_boxed_4830_, v___y_4827_, v___y_4828_);
lean_dec(v___y_4828_);
lean_dec_ref(v___y_4827_);
return v_res_4831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkParserAttributeImpl(lean_object* v_attrName_4833_, lean_object* v_catName_4834_, lean_object* v_ref_4835_){
_start:
{
lean_object* v___f_4836_; lean_object* v___f_4837_; lean_object* v___f_4838_; lean_object* v___x_4839_; uint8_t v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; 
v___f_4836_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___f_4837_ = lean_alloc_closure((void*)(l_Lean_Parser_mkParserAttributeImpl___lam__1___boxed), 7, 1);
lean_closure_set(v___f_4837_, 0, v_catName_4834_);
lean_inc(v_attrName_4833_);
v___f_4838_ = lean_alloc_closure((void*)(l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed), 5, 1);
lean_closure_set(v___f_4838_, 0, v_attrName_4833_);
v___x_4839_ = ((lean_object*)(l_Lean_Parser_mkParserAttributeImpl___closed__0));
v___x_4840_ = 1;
v___x_4841_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4841_, 0, v_ref_4835_);
lean_ctor_set(v___x_4841_, 1, v_attrName_4833_);
lean_ctor_set(v___x_4841_, 2, v___x_4839_);
lean_ctor_set_uint8(v___x_4841_, sizeof(void*)*3, v___x_4840_);
v___x_4842_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4842_, 0, v___x_4841_);
lean_ctor_set(v___x_4842_, 1, v___f_4837_);
lean_ctor_set(v___x_4842_, 2, v___f_4838_);
lean_ctor_set(v___x_4842_, 3, v___f_4836_);
return v___x_4842_;
}
}
static lean_object* _init_l_Lean_Parser_registerBuiltinDynamicParserAttribute___auto__1(void){
_start:
{
lean_object* v___x_4843_; 
v___x_4843_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18);
return v___x_4843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinDynamicParserAttribute(lean_object* v_attrName_4844_, lean_object* v_catName_4845_, lean_object* v_ref_4846_){
_start:
{
lean_object* v___x_4848_; lean_object* v___x_4849_; 
v___x_4848_ = l_Lean_Parser_mkParserAttributeImpl(v_attrName_4844_, v_catName_4845_, v_ref_4846_);
v___x_4849_ = l_Lean_registerBuiltinAttribute(v___x_4848_);
return v___x_4849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerBuiltinDynamicParserAttribute___boxed(lean_object* v_attrName_4850_, lean_object* v_catName_4851_, lean_object* v_ref_4852_, lean_object* v_a_4853_){
_start:
{
lean_object* v_res_4854_; 
v_res_4854_ = l_Lean_Parser_registerBuiltinDynamicParserAttribute(v_attrName_4850_, v_catName_4851_, v_ref_4852_);
return v_res_4854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_(lean_object* v_ref_4858_, lean_object* v_args_4859_){
_start:
{
if (lean_obj_tag(v_args_4859_) == 1)
{
lean_object* v_head_4862_; 
v_head_4862_ = lean_ctor_get(v_args_4859_, 0);
lean_inc(v_head_4862_);
if (lean_obj_tag(v_head_4862_) == 2)
{
lean_object* v_tail_4863_; 
v_tail_4863_ = lean_ctor_get(v_args_4859_, 1);
lean_inc(v_tail_4863_);
lean_dec_ref_known(v_args_4859_, 2);
if (lean_obj_tag(v_tail_4863_) == 1)
{
lean_object* v_head_4864_; 
v_head_4864_ = lean_ctor_get(v_tail_4863_, 0);
lean_inc(v_head_4864_);
if (lean_obj_tag(v_head_4864_) == 2)
{
lean_object* v_tail_4865_; 
v_tail_4865_ = lean_ctor_get(v_tail_4863_, 1);
lean_inc(v_tail_4865_);
lean_dec_ref_known(v_tail_4863_, 2);
if (lean_obj_tag(v_tail_4865_) == 0)
{
lean_object* v_v_4866_; lean_object* v_v_4867_; lean_object* v___x_4869_; uint8_t v_isShared_4870_; uint8_t v_isSharedCheck_4875_; 
v_v_4866_ = lean_ctor_get(v_head_4862_, 0);
lean_inc(v_v_4866_);
lean_dec_ref_known(v_head_4862_, 1);
v_v_4867_ = lean_ctor_get(v_head_4864_, 0);
v_isSharedCheck_4875_ = !lean_is_exclusive(v_head_4864_);
if (v_isSharedCheck_4875_ == 0)
{
v___x_4869_ = v_head_4864_;
v_isShared_4870_ = v_isSharedCheck_4875_;
goto v_resetjp_4868_;
}
else
{
lean_inc(v_v_4867_);
lean_dec(v_head_4864_);
v___x_4869_ = lean_box(0);
v_isShared_4870_ = v_isSharedCheck_4875_;
goto v_resetjp_4868_;
}
v_resetjp_4868_:
{
lean_object* v___x_4871_; lean_object* v___x_4873_; 
v___x_4871_ = l_Lean_Parser_mkParserAttributeImpl(v_v_4866_, v_v_4867_, v_ref_4858_);
if (v_isShared_4870_ == 0)
{
lean_ctor_set_tag(v___x_4869_, 1);
lean_ctor_set(v___x_4869_, 0, v___x_4871_);
v___x_4873_ = v___x_4869_;
goto v_reusejp_4872_;
}
else
{
lean_object* v_reuseFailAlloc_4874_; 
v_reuseFailAlloc_4874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4874_, 0, v___x_4871_);
v___x_4873_ = v_reuseFailAlloc_4874_;
goto v_reusejp_4872_;
}
v_reusejp_4872_:
{
return v___x_4873_;
}
}
}
else
{
lean_dec_ref_known(v_head_4864_, 1);
lean_dec(v_tail_4865_);
lean_dec_ref_known(v_head_4862_, 1);
lean_dec(v_ref_4858_);
goto v___jp_4860_;
}
}
else
{
lean_dec_ref_known(v_tail_4863_, 2);
lean_dec(v_head_4864_);
lean_dec_ref_known(v_head_4862_, 1);
lean_dec(v_ref_4858_);
goto v___jp_4860_;
}
}
else
{
lean_dec(v_tail_4863_);
lean_dec_ref_known(v_head_4862_, 1);
lean_dec(v_ref_4858_);
goto v___jp_4860_;
}
}
else
{
lean_dec_ref_known(v_args_4859_, 2);
lean_dec(v_head_4862_);
lean_dec(v_ref_4858_);
goto v___jp_4860_;
}
}
else
{
lean_dec(v_args_4859_);
lean_dec(v_ref_4858_);
goto v___jp_4860_;
}
v___jp_4860_:
{
lean_object* v___x_4861_; 
v___x_4861_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0___closed__1_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_));
return v___x_4861_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; 
v___f_4881_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_));
v___x_4882_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_));
v___x_4883_ = l_Lean_registerAttributeImplBuilder(v___x_4882_, v___f_4881_);
return v___x_4883_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2____boxed(lean_object* v_a_4884_){
_start:
{
lean_object* v_res_4885_; 
v_res_4885_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_();
return v_res_4885_;
}
}
static lean_object* _init_l_Lean_Parser_registerParserCategory___auto__1(void){
_start:
{
lean_object* v___x_4886_; 
v___x_4886_ = lean_obj_once(&l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18, &l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18_once, _init_l_Lean_Parser_registerBuiltinParserAttribute___auto__1___closed__18);
return v___x_4886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserCategory(lean_object* v_env_4887_, lean_object* v_attrName_4888_, lean_object* v_catName_4889_, uint8_t v_behavior_4890_, lean_object* v_ref_4891_){
_start:
{
lean_object* v___x_4893_; lean_object* v___x_4894_; 
lean_inc(v_ref_4891_);
lean_inc(v_catName_4889_);
v___x_4893_ = l_Lean_Parser_addParserCategory(v_env_4887_, v_catName_4889_, v_ref_4891_, v_behavior_4890_);
v___x_4894_ = l_IO_ofExcept___at___00__private_Lean_Parser_Extension_0__Lean_Parser_addBuiltinParserCategory_spec__0___redArg(v___x_4893_);
if (lean_ptr_tag(v___x_4894_) == 0)
{
lean_object* v_a_4895_; lean_object* v___x_4897_; uint8_t v_isShared_4898_; uint8_t v_isSharedCheck_4908_; 
v_a_4895_ = lean_ctor_get(v___x_4894_, 0);
v_isSharedCheck_4908_ = !lean_is_exclusive(v___x_4894_);
if (v_isSharedCheck_4908_ == 0)
{
v___x_4897_ = v___x_4894_;
v_isShared_4898_ = v_isSharedCheck_4908_;
goto v_resetjp_4896_;
}
else
{
lean_inc(v_a_4895_);
lean_dec(v___x_4894_);
v___x_4897_ = lean_box(0);
v_isShared_4898_ = v_isSharedCheck_4908_;
goto v_resetjp_4896_;
}
v_resetjp_4896_:
{
lean_object* v___x_4899_; lean_object* v___x_4901_; 
v___x_4899_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_));
if (v_isShared_4898_ == 0)
{
lean_ctor_set_tag(v___x_4897_, 2);
lean_ctor_set(v___x_4897_, 0, v_attrName_4888_);
v___x_4901_ = v___x_4897_;
goto v_reusejp_4900_;
}
else
{
lean_object* v_reuseFailAlloc_4907_; 
v_reuseFailAlloc_4907_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4907_, 0, v_attrName_4888_);
v___x_4901_ = v_reuseFailAlloc_4907_;
goto v_reusejp_4900_;
}
v_reusejp_4900_:
{
lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; lean_object* v___x_4905_; lean_object* v___x_4906_; 
v___x_4902_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4902_, 0, v_catName_4889_);
v___x_4903_ = lean_box(0);
v___x_4904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4904_, 0, v___x_4902_);
lean_ctor_set(v___x_4904_, 1, v___x_4903_);
v___x_4905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4905_, 0, v___x_4901_);
lean_ctor_set(v___x_4905_, 1, v___x_4904_);
v___x_4906_ = l_Lean_registerAttributeOfBuilder(v_a_4895_, v___x_4899_, v_ref_4891_, v___x_4905_);
return v___x_4906_;
}
}
}
else
{
lean_dec(v_ref_4891_);
lean_dec(v_catName_4889_);
lean_dec(v_attrName_4888_);
return v___x_4894_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_registerParserCategory___boxed(lean_object* v_env_4909_, lean_object* v_attrName_4910_, lean_object* v_catName_4911_, lean_object* v_behavior_4912_, lean_object* v_ref_4913_, lean_object* v_a_4914_){
_start:
{
uint8_t v_behavior_boxed_4915_; lean_object* v_res_4916_; 
v_behavior_boxed_4915_ = lean_unbox(v_behavior_4912_);
v_res_4916_ = l_Lean_Parser_registerParserCategory(v_env_4909_, v_attrName_4910_, v_catName_4911_, v_behavior_boxed_4915_, v_ref_4913_);
return v_res_4916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4939_; lean_object* v___x_4940_; uint8_t v___x_4941_; lean_object* v___x_4942_; lean_object* v___x_4943_; 
v___x_4939_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_));
v___x_4940_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_));
v___x_4941_ = 0;
v___x_4942_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_));
v___x_4943_ = l_Lean_Parser_registerBuiltinParserAttribute(v___x_4939_, v___x_4940_, v___x_4941_, v___x_4942_);
return v___x_4943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2____boxed(lean_object* v_a_4944_){
_start:
{
lean_object* v_res_4945_; 
v_res_4945_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_();
return v_res_4945_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; 
v___x_4951_ = lean_unsigned_to_nat(3431364690u);
v___x_4952_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4953_ = l_Lean_Name_num___override(v___x_4952_, v___x_4951_);
return v___x_4953_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; 
v___x_4954_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4955_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_);
v___x_4956_ = l_Lean_Name_str___override(v___x_4955_, v___x_4954_);
return v___x_4956_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; 
v___x_4957_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4958_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_);
v___x_4959_ = l_Lean_Name_str___override(v___x_4958_, v___x_4957_);
return v___x_4959_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4960_; lean_object* v___x_4961_; lean_object* v___x_4962_; 
v___x_4960_ = lean_unsigned_to_nat(2u);
v___x_4961_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_);
v___x_4962_ = l_Lean_Name_num___override(v___x_4961_, v___x_4960_);
return v___x_4962_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4967_; 
v___x_4964_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_));
v___x_4965_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_));
v___x_4966_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_);
v___x_4967_ = l_Lean_Parser_registerBuiltinDynamicParserAttribute(v___x_4964_, v___x_4965_, v___x_4966_);
return v___x_4967_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2____boxed(lean_object* v_a_4968_){
_start:
{
lean_object* v_res_4969_; 
v_res_4969_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_();
return v_res_4969_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; 
v___x_4979_ = lean_unsigned_to_nat(2342493449u);
v___x_4980_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4981_ = l_Lean_Name_num___override(v___x_4980_, v___x_4979_);
return v___x_4981_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; 
v___x_4982_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4983_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_);
v___x_4984_ = l_Lean_Name_str___override(v___x_4983_, v___x_4982_);
return v___x_4984_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; 
v___x_4985_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_4986_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_);
v___x_4987_ = l_Lean_Name_str___override(v___x_4986_, v___x_4985_);
return v___x_4987_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; 
v___x_4988_ = lean_unsigned_to_nat(2u);
v___x_4989_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_);
v___x_4990_ = l_Lean_Name_num___override(v___x_4989_, v___x_4988_);
return v___x_4990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4992_; lean_object* v___x_4993_; uint8_t v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; 
v___x_4992_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_));
v___x_4993_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_));
v___x_4994_ = 0;
v___x_4995_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__7_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_);
v___x_4996_ = l_Lean_Parser_registerBuiltinParserAttribute(v___x_4992_, v___x_4993_, v___x_4994_, v___x_4995_);
return v___x_4996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2____boxed(lean_object* v_a_4997_){
_start:
{
lean_object* v_res_4998_; 
v_res_4998_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_();
return v_res_4998_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; 
v___x_5004_ = lean_unsigned_to_nat(3226070615u);
v___x_5005_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__17_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_5006_ = l_Lean_Name_num___override(v___x_5005_, v___x_5004_);
return v___x_5006_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; 
v___x_5007_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__19_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_5008_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__3_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_);
v___x_5009_ = l_Lean_Name_str___override(v___x_5008_, v___x_5007_);
return v___x_5009_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; 
v___x_5010_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__21_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_));
v___x_5011_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__4_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_);
v___x_5012_ = l_Lean_Name_str___override(v___x_5011_, v___x_5010_);
return v___x_5012_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; 
v___x_5013_ = lean_unsigned_to_nat(2u);
v___x_5014_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__5_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_);
v___x_5015_ = l_Lean_Name_num___override(v___x_5014_, v___x_5013_);
return v___x_5015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; 
v___x_5017_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_));
v___x_5018_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_));
v___x_5019_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__6_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_);
v___x_5020_ = l_Lean_Parser_registerBuiltinDynamicParserAttribute(v___x_5017_, v___x_5018_, v___x_5019_);
return v___x_5020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2____boxed(lean_object* v_a_5021_){
_start:
{
lean_object* v_res_5022_; 
v_res_5022_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_();
return v_res_5022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_commandParser(lean_object* v_rbp_5023_){
_start:
{
lean_object* v___x_5024_; lean_object* v___x_5025_; 
v___x_5024_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_));
v___x_5025_ = l_Lean_Parser_categoryParser(v___x_5024_, v_rbp_5023_);
return v___x_5025_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0(uint8_t v_addOpenSimple_5026_, lean_object* v_x_5027_, lean_object* v_x_5028_){
_start:
{
if (!lean_is_scalar(v_x_5028_))
{
lean_object* v_head_5029_; lean_object* v_tail_5030_; lean_object* v___x_5032_; uint8_t v_isShared_5033_; uint8_t v_isSharedCheck_5053_; 
v_head_5029_ = lean_ctor_get(v_x_5028_, 0);
v_tail_5030_ = lean_ctor_get(v_x_5028_, 1);
v_isSharedCheck_5053_ = !lean_is_exclusive(v_x_5028_);
if (v_isSharedCheck_5053_ == 0)
{
v___x_5032_ = v_x_5028_;
v_isShared_5033_ = v_isSharedCheck_5053_;
goto v_resetjp_5031_;
}
else
{
lean_inc(v_tail_5030_);
lean_inc(v_head_5029_);
lean_dec(v_x_5028_);
v___x_5032_ = lean_box(0);
v_isShared_5033_ = v_isSharedCheck_5053_;
goto v_resetjp_5031_;
}
v_resetjp_5031_:
{
lean_object* v_fst_5034_; lean_object* v_snd_5035_; lean_object* v___x_5037_; uint8_t v_isShared_5038_; uint8_t v_isSharedCheck_5052_; 
v_fst_5034_ = lean_ctor_get(v_x_5027_, 0);
v_snd_5035_ = lean_ctor_get(v_x_5027_, 1);
v_isSharedCheck_5052_ = !lean_is_exclusive(v_x_5027_);
if (v_isSharedCheck_5052_ == 0)
{
v___x_5037_ = v_x_5027_;
v_isShared_5038_ = v_isSharedCheck_5052_;
goto v_resetjp_5036_;
}
else
{
lean_inc(v_snd_5035_);
lean_inc(v_fst_5034_);
lean_dec(v_x_5027_);
v___x_5037_ = lean_box(0);
v_isShared_5038_ = v_isSharedCheck_5052_;
goto v_resetjp_5036_;
}
v_resetjp_5036_:
{
lean_object* v___y_5040_; 
if (v_addOpenSimple_5026_ == 0)
{
lean_del_object(v___x_5032_);
v___y_5040_ = v_snd_5035_;
goto v___jp_5039_;
}
else
{
lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5050_; 
v___x_5047_ = lean_box(0);
lean_inc(v_head_5029_);
v___x_5048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5048_, 0, v_head_5029_);
lean_ctor_set(v___x_5048_, 1, v___x_5047_);
if (v_isShared_5033_ == 0)
{
lean_ctor_set(v___x_5032_, 1, v_snd_5035_);
lean_ctor_set(v___x_5032_, 0, v___x_5048_);
v___x_5050_ = v___x_5032_;
goto v_reusejp_5049_;
}
else
{
lean_object* v_reuseFailAlloc_5051_; 
v_reuseFailAlloc_5051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5051_, 0, v___x_5048_);
lean_ctor_set(v_reuseFailAlloc_5051_, 1, v_snd_5035_);
v___x_5050_ = v_reuseFailAlloc_5051_;
goto v_reusejp_5049_;
}
v_reusejp_5049_:
{
v___y_5040_ = v___x_5050_;
goto v___jp_5039_;
}
}
v___jp_5039_:
{
lean_object* v___x_5041_; lean_object* v_env_5042_; lean_object* v___x_5044_; 
v___x_5041_ = l_Lean_Parser_parserExtension;
v_env_5042_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v___x_5041_, v_fst_5034_, v_head_5029_);
if (v_isShared_5038_ == 0)
{
lean_ctor_set(v___x_5037_, 1, v___y_5040_);
lean_ctor_set(v___x_5037_, 0, v_env_5042_);
v___x_5044_ = v___x_5037_;
goto v_reusejp_5043_;
}
else
{
lean_object* v_reuseFailAlloc_5046_; 
v_reuseFailAlloc_5046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5046_, 0, v_env_5042_);
lean_ctor_set(v_reuseFailAlloc_5046_, 1, v___y_5040_);
v___x_5044_ = v_reuseFailAlloc_5046_;
goto v_reusejp_5043_;
}
v_reusejp_5043_:
{
v_x_5027_ = v___x_5044_;
v_x_5028_ = v_tail_5030_;
goto _start;
}
}
}
}
}
else
{
return v_x_5027_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0___boxed(lean_object* v_addOpenSimple_5054_, lean_object* v_x_5055_, lean_object* v_x_5056_){
_start:
{
uint8_t v_addOpenSimple_boxed_5057_; lean_object* v_res_5058_; 
v_addOpenSimple_boxed_5057_ = lean_unbox(v_addOpenSimple_5054_);
v_res_5058_ = l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0(v_addOpenSimple_boxed_5057_, v_x_5055_, v_x_5056_);
return v_res_5058_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1(uint8_t v_addOpenSimple_5059_, lean_object* v_as_5060_, size_t v_i_5061_, size_t v_stop_5062_, lean_object* v_b_5063_){
_start:
{
uint8_t v___x_5064_; 
v___x_5064_ = lean_usize_dec_eq(v_i_5061_, v_stop_5062_);
if (v___x_5064_ == 0)
{
lean_object* v_toParserModuleContext_5065_; lean_object* v_toInputContext_5066_; lean_object* v_toCacheableParserContext_5067_; lean_object* v_tokens_5068_; lean_object* v___x_5070_; uint8_t v_isShared_5071_; uint8_t v_isSharedCheck_5095_; 
v_toParserModuleContext_5065_ = lean_ctor_get(v_b_5063_, 1);
v_toInputContext_5066_ = lean_ctor_get(v_b_5063_, 0);
v_toCacheableParserContext_5067_ = lean_ctor_get(v_b_5063_, 2);
v_tokens_5068_ = lean_ctor_get(v_b_5063_, 3);
v_isSharedCheck_5095_ = !lean_is_exclusive(v_b_5063_);
if (v_isSharedCheck_5095_ == 0)
{
v___x_5070_ = v_b_5063_;
v_isShared_5071_ = v_isSharedCheck_5095_;
goto v_resetjp_5069_;
}
else
{
lean_inc(v_tokens_5068_);
lean_inc(v_toCacheableParserContext_5067_);
lean_inc(v_toParserModuleContext_5065_);
lean_inc(v_toInputContext_5066_);
lean_dec(v_b_5063_);
v___x_5070_ = lean_box(0);
v_isShared_5071_ = v_isSharedCheck_5095_;
goto v_resetjp_5069_;
}
v_resetjp_5069_:
{
lean_object* v_env_5072_; lean_object* v_options_5073_; lean_object* v_currNamespace_5074_; lean_object* v_openDecls_5075_; lean_object* v___x_5077_; uint8_t v_isShared_5078_; uint8_t v_isSharedCheck_5094_; 
v_env_5072_ = lean_ctor_get(v_toParserModuleContext_5065_, 0);
v_options_5073_ = lean_ctor_get(v_toParserModuleContext_5065_, 1);
v_currNamespace_5074_ = lean_ctor_get(v_toParserModuleContext_5065_, 2);
v_openDecls_5075_ = lean_ctor_get(v_toParserModuleContext_5065_, 3);
v_isSharedCheck_5094_ = !lean_is_exclusive(v_toParserModuleContext_5065_);
if (v_isSharedCheck_5094_ == 0)
{
v___x_5077_ = v_toParserModuleContext_5065_;
v_isShared_5078_ = v_isSharedCheck_5094_;
goto v_resetjp_5076_;
}
else
{
lean_inc(v_openDecls_5075_);
lean_inc(v_currNamespace_5074_);
lean_inc(v_options_5073_);
lean_inc(v_env_5072_);
lean_dec(v_toParserModuleContext_5065_);
v___x_5077_ = lean_box(0);
v_isShared_5078_ = v_isSharedCheck_5094_;
goto v_resetjp_5076_;
}
v_resetjp_5076_:
{
lean_object* v___x_5079_; lean_object* v_nss_5080_; lean_object* v___x_5081_; lean_object* v___x_5082_; lean_object* v_fst_5083_; lean_object* v_snd_5084_; lean_object* v___x_5086_; 
v___x_5079_ = lean_array_uget_borrowed(v_as_5060_, v_i_5061_);
lean_inc(v___x_5079_);
lean_inc(v_openDecls_5075_);
lean_inc(v_currNamespace_5074_);
v_nss_5080_ = l_Lean_ResolveName_resolveNamespace(v_env_5072_, v_currNamespace_5074_, v_openDecls_5075_, v___x_5079_);
v___x_5081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5081_, 0, v_env_5072_);
lean_ctor_set(v___x_5081_, 1, v_openDecls_5075_);
v___x_5082_ = l_List_foldl___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__0(v_addOpenSimple_5059_, v___x_5081_, v_nss_5080_);
v_fst_5083_ = lean_ctor_get(v___x_5082_, 0);
lean_inc(v_fst_5083_);
v_snd_5084_ = lean_ctor_get(v___x_5082_, 1);
lean_inc(v_snd_5084_);
lean_dec_ref(v___x_5082_);
if (v_isShared_5078_ == 0)
{
lean_ctor_set(v___x_5077_, 3, v_snd_5084_);
lean_ctor_set(v___x_5077_, 0, v_fst_5083_);
v___x_5086_ = v___x_5077_;
goto v_reusejp_5085_;
}
else
{
lean_object* v_reuseFailAlloc_5093_; 
v_reuseFailAlloc_5093_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5093_, 0, v_fst_5083_);
lean_ctor_set(v_reuseFailAlloc_5093_, 1, v_options_5073_);
lean_ctor_set(v_reuseFailAlloc_5093_, 2, v_currNamespace_5074_);
lean_ctor_set(v_reuseFailAlloc_5093_, 3, v_snd_5084_);
v___x_5086_ = v_reuseFailAlloc_5093_;
goto v_reusejp_5085_;
}
v_reusejp_5085_:
{
lean_object* v___x_5088_; 
if (v_isShared_5071_ == 0)
{
lean_ctor_set(v___x_5070_, 1, v___x_5086_);
v___x_5088_ = v___x_5070_;
goto v_reusejp_5087_;
}
else
{
lean_object* v_reuseFailAlloc_5092_; 
v_reuseFailAlloc_5092_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5092_, 0, v_toInputContext_5066_);
lean_ctor_set(v_reuseFailAlloc_5092_, 1, v___x_5086_);
lean_ctor_set(v_reuseFailAlloc_5092_, 2, v_toCacheableParserContext_5067_);
lean_ctor_set(v_reuseFailAlloc_5092_, 3, v_tokens_5068_);
v___x_5088_ = v_reuseFailAlloc_5092_;
goto v_reusejp_5087_;
}
v_reusejp_5087_:
{
size_t v___x_5089_; size_t v___x_5090_; 
v___x_5089_ = ((size_t)1ULL);
v___x_5090_ = lean_usize_add(v_i_5061_, v___x_5089_);
v_i_5061_ = v___x_5090_;
v_b_5063_ = v___x_5088_;
goto _start;
}
}
}
}
}
else
{
return v_b_5063_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1___boxed(lean_object* v_addOpenSimple_5096_, lean_object* v_as_5097_, lean_object* v_i_5098_, lean_object* v_stop_5099_, lean_object* v_b_5100_){
_start:
{
uint8_t v_addOpenSimple_boxed_5101_; size_t v_i_boxed_5102_; size_t v_stop_boxed_5103_; lean_object* v_res_5104_; 
v_addOpenSimple_boxed_5101_ = lean_unbox(v_addOpenSimple_5096_);
v_i_boxed_5102_ = lean_unbox_usize(v_i_5098_);
lean_dec(v_i_5098_);
v_stop_boxed_5103_ = lean_unbox_usize(v_stop_5099_);
lean_dec(v_stop_5099_);
v_res_5104_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1(v_addOpenSimple_boxed_5101_, v_as_5097_, v_i_boxed_5102_, v_stop_boxed_5103_, v_b_5100_);
lean_dec_ref(v_as_5097_);
return v_res_5104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0(lean_object* v___x_5105_, lean_object* v_ids_5106_, uint8_t v_addOpenSimple_5107_, lean_object* v_c_5108_){
_start:
{
lean_object* v___y_5110_; lean_object* v___x_5130_; lean_object* v___x_5131_; uint8_t v___x_5132_; 
v___x_5130_ = lean_unsigned_to_nat(0u);
v___x_5131_ = lean_array_get_size(v_ids_5106_);
v___x_5132_ = lean_nat_dec_lt(v___x_5130_, v___x_5131_);
if (v___x_5132_ == 0)
{
v___y_5110_ = v_c_5108_;
goto v___jp_5109_;
}
else
{
size_t v___x_5133_; size_t v___x_5134_; lean_object* v___x_5135_; 
v___x_5133_ = ((size_t)0ULL);
v___x_5134_ = lean_usize_of_nat(v___x_5131_);
v___x_5135_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces_spec__1(v_addOpenSimple_5107_, v_ids_5106_, v___x_5133_, v___x_5134_, v_c_5108_);
v___y_5110_ = v___x_5135_;
goto v___jp_5109_;
}
v___jp_5109_:
{
lean_object* v_toParserModuleContext_5111_; lean_object* v_toInputContext_5112_; lean_object* v_toCacheableParserContext_5113_; lean_object* v___x_5115_; uint8_t v_isShared_5116_; uint8_t v_isSharedCheck_5128_; 
v_toParserModuleContext_5111_ = lean_ctor_get(v___y_5110_, 1);
v_toInputContext_5112_ = lean_ctor_get(v___y_5110_, 0);
v_toCacheableParserContext_5113_ = lean_ctor_get(v___y_5110_, 2);
v_isSharedCheck_5128_ = !lean_is_exclusive(v___y_5110_);
if (v_isSharedCheck_5128_ == 0)
{
lean_object* v_unused_5129_; 
v_unused_5129_ = lean_ctor_get(v___y_5110_, 3);
lean_dec(v_unused_5129_);
v___x_5115_ = v___y_5110_;
v_isShared_5116_ = v_isSharedCheck_5128_;
goto v_resetjp_5114_;
}
else
{
lean_inc(v_toCacheableParserContext_5113_);
lean_inc(v_toParserModuleContext_5111_);
lean_inc(v_toInputContext_5112_);
lean_dec(v___y_5110_);
v___x_5115_ = lean_box(0);
v_isShared_5116_ = v_isSharedCheck_5128_;
goto v_resetjp_5114_;
}
v_resetjp_5114_:
{
lean_object* v_env_5117_; lean_object* v___x_5118_; lean_object* v_ext_5119_; lean_object* v_toEnvExtension_5120_; lean_object* v_asyncMode_5121_; uint8_t v___x_5122_; lean_object* v___x_5123_; lean_object* v_tokens_5124_; lean_object* v___x_5126_; 
v_env_5117_ = lean_ctor_get(v_toParserModuleContext_5111_, 0);
v___x_5118_ = l_Lean_Parser_parserExtension;
v_ext_5119_ = lean_ctor_get(v___x_5118_, 1);
v_toEnvExtension_5120_ = lean_ctor_get(v_ext_5119_, 0);
v_asyncMode_5121_ = lean_ctor_get(v_toEnvExtension_5120_, 2);
v___x_5122_ = 0;
v___x_5123_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_5105_, v___x_5118_, v_env_5117_, v_asyncMode_5121_, v___x_5122_);
v_tokens_5124_ = lean_ctor_get(v___x_5123_, 0);
lean_inc_ref(v_tokens_5124_);
lean_dec(v___x_5123_);
if (v_isShared_5116_ == 0)
{
lean_ctor_set(v___x_5115_, 3, v_tokens_5124_);
v___x_5126_ = v___x_5115_;
goto v_reusejp_5125_;
}
else
{
lean_object* v_reuseFailAlloc_5127_; 
v_reuseFailAlloc_5127_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5127_, 0, v_toInputContext_5112_);
lean_ctor_set(v_reuseFailAlloc_5127_, 1, v_toParserModuleContext_5111_);
lean_ctor_set(v_reuseFailAlloc_5127_, 2, v_toCacheableParserContext_5113_);
lean_ctor_set(v_reuseFailAlloc_5127_, 3, v_tokens_5124_);
v___x_5126_ = v_reuseFailAlloc_5127_;
goto v_reusejp_5125_;
}
v_reusejp_5125_:
{
return v___x_5126_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0___boxed(lean_object* v___x_5136_, lean_object* v_ids_5137_, lean_object* v_addOpenSimple_5138_, lean_object* v_c_5139_){
_start:
{
uint8_t v_addOpenSimple_boxed_5140_; lean_object* v_res_5141_; 
v_addOpenSimple_boxed_5140_ = lean_unbox(v_addOpenSimple_5138_);
v_res_5141_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0(v___x_5136_, v_ids_5137_, v_addOpenSimple_boxed_5140_, v_c_5139_);
lean_dec_ref(v_ids_5137_);
lean_dec_ref(v___x_5136_);
return v_res_5141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(lean_object* v_ids_5142_, uint8_t v_addOpenSimple_5143_, lean_object* v_p_5144_, lean_object* v_a_5145_, lean_object* v_a_5146_){
_start:
{
lean_object* v___x_5147_; lean_object* v___x_5148_; lean_object* v___f_5149_; lean_object* v___x_5150_; 
v___x_5147_ = l_Lean_Parser_ParserExtension_instInhabitedState_default;
v___x_5148_ = lean_box(v_addOpenSimple_5143_);
v___f_5149_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___lam__0___boxed), 4, 3);
lean_closure_set(v___f_5149_, 0, v___x_5147_);
lean_closure_set(v___f_5149_, 1, v_ids_5142_);
lean_closure_set(v___f_5149_, 2, v___x_5148_);
v___x_5150_ = l_Lean_Parser_adaptUncacheableContextFn(v___f_5149_, v_p_5144_, v_a_5145_, v_a_5146_);
return v___x_5150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces___boxed(lean_object* v_ids_5151_, lean_object* v_addOpenSimple_5152_, lean_object* v_p_5153_, lean_object* v_a_5154_, lean_object* v_a_5155_){
_start:
{
uint8_t v_addOpenSimple_boxed_5156_; lean_object* v_res_5157_; 
v_addOpenSimple_boxed_5156_ = lean_unbox(v_addOpenSimple_5152_);
v_res_5157_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(v_ids_5151_, v_addOpenSimple_boxed_5156_, v_p_5153_, v_a_5154_, v_a_5155_);
return v_res_5157_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(size_t v_sz_5158_, size_t v_i_5159_, lean_object* v_bs_5160_){
_start:
{
uint8_t v___x_5161_; 
v___x_5161_ = lean_usize_dec_lt(v_i_5159_, v_sz_5158_);
if (v___x_5161_ == 0)
{
return v_bs_5160_;
}
else
{
lean_object* v_v_5162_; lean_object* v___x_5163_; lean_object* v_bs_x27_5164_; lean_object* v___x_5165_; size_t v___x_5166_; size_t v___x_5167_; lean_object* v___x_5168_; 
v_v_5162_ = lean_array_uget(v_bs_5160_, v_i_5159_);
v___x_5163_ = lean_unsigned_to_nat(0u);
v_bs_x27_5164_ = lean_array_uset(v_bs_5160_, v_i_5159_, v___x_5163_);
v___x_5165_ = l_Lean_Syntax_getId(v_v_5162_);
lean_dec(v_v_5162_);
v___x_5166_ = ((size_t)1ULL);
v___x_5167_ = lean_usize_add(v_i_5159_, v___x_5166_);
v___x_5168_ = lean_array_uset(v_bs_x27_5164_, v_i_5159_, v___x_5165_);
v_i_5159_ = v___x_5167_;
v_bs_5160_ = v___x_5168_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0___boxed(lean_object* v_sz_5170_, lean_object* v_i_5171_, lean_object* v_bs_5172_){
_start:
{
size_t v_sz_boxed_5173_; size_t v_i_boxed_5174_; lean_object* v_res_5175_; 
v_sz_boxed_5173_ = lean_unbox_usize(v_sz_5170_);
lean_dec(v_sz_5170_);
v_i_boxed_5174_ = lean_unbox_usize(v_i_5171_);
lean_dec(v_i_5171_);
v_res_5175_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(v_sz_boxed_5173_, v_i_boxed_5174_, v_bs_5172_);
return v_res_5175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDeclFnCore(lean_object* v_openDeclStx_5189_, lean_object* v_p_5190_, lean_object* v_c_5191_, lean_object* v_s_5192_){
_start:
{
lean_object* v___x_5193_; lean_object* v___x_5194_; uint8_t v___x_5195_; 
lean_inc(v_openDeclStx_5189_);
v___x_5193_ = l_Lean_Syntax_getKind(v_openDeclStx_5189_);
v___x_5194_ = ((lean_object*)(l_Lean_Parser_withOpenDeclFnCore___closed__2));
v___x_5195_ = lean_name_eq(v___x_5193_, v___x_5194_);
if (v___x_5195_ == 0)
{
lean_object* v___x_5196_; uint8_t v___x_5197_; 
v___x_5196_ = ((lean_object*)(l_Lean_Parser_withOpenDeclFnCore___closed__4));
v___x_5197_ = lean_name_eq(v___x_5193_, v___x_5196_);
lean_dec(v___x_5193_);
if (v___x_5197_ == 0)
{
lean_object* v___x_5198_; 
lean_dec(v_openDeclStx_5189_);
v___x_5198_ = lean_apply_2(v_p_5190_, v_c_5191_, v_s_5192_);
return v___x_5198_;
}
else
{
lean_object* v___x_5199_; lean_object* v___x_5200_; lean_object* v___x_5201_; size_t v_sz_5202_; size_t v___x_5203_; lean_object* v___x_5204_; lean_object* v___x_5205_; 
v___x_5199_ = lean_unsigned_to_nat(1u);
v___x_5200_ = l_Lean_Syntax_getArg(v_openDeclStx_5189_, v___x_5199_);
lean_dec(v_openDeclStx_5189_);
v___x_5201_ = l_Lean_Syntax_getArgs(v___x_5200_);
lean_dec(v___x_5200_);
v_sz_5202_ = lean_array_size(v___x_5201_);
v___x_5203_ = ((size_t)0ULL);
v___x_5204_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(v_sz_5202_, v___x_5203_, v___x_5201_);
v___x_5205_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(v___x_5204_, v___x_5195_, v_p_5190_, v_c_5191_, v_s_5192_);
return v___x_5205_;
}
}
else
{
lean_object* v___x_5206_; lean_object* v___x_5207_; lean_object* v___x_5208_; size_t v_sz_5209_; size_t v___x_5210_; lean_object* v___x_5211_; lean_object* v___x_5212_; 
lean_dec(v___x_5193_);
v___x_5206_ = lean_unsigned_to_nat(0u);
v___x_5207_ = l_Lean_Syntax_getArg(v_openDeclStx_5189_, v___x_5206_);
lean_dec(v_openDeclStx_5189_);
v___x_5208_ = l_Lean_Syntax_getArgs(v___x_5207_);
lean_dec(v___x_5207_);
v_sz_5209_ = lean_array_size(v___x_5208_);
v___x_5210_ = ((size_t)0ULL);
v___x_5211_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Parser_withOpenDeclFnCore_spec__0(v_sz_5209_, v___x_5210_, v___x_5208_);
v___x_5212_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withNamespaces(v___x_5211_, v___x_5195_, v_p_5190_, v_c_5191_, v_s_5192_);
return v___x_5212_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenFn(lean_object* v_p_5219_, lean_object* v_c_5220_, lean_object* v_s_5221_){
_start:
{
lean_object* v_stxStack_5222_; lean_object* v___x_5223_; lean_object* v___x_5224_; uint8_t v___x_5225_; 
v_stxStack_5222_ = lean_ctor_get(v_s_5221_, 0);
v___x_5223_ = lean_unsigned_to_nat(0u);
v___x_5224_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5222_);
v___x_5225_ = lean_nat_dec_lt(v___x_5223_, v___x_5224_);
lean_dec(v___x_5224_);
if (v___x_5225_ == 0)
{
lean_object* v___x_5226_; 
v___x_5226_ = lean_apply_2(v_p_5219_, v_c_5220_, v_s_5221_);
return v___x_5226_;
}
else
{
lean_object* v_stx_5227_; lean_object* v___x_5228_; lean_object* v___x_5229_; uint8_t v___x_5230_; 
v_stx_5227_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5222_);
lean_inc(v_stx_5227_);
v___x_5228_ = l_Lean_Syntax_getKind(v_stx_5227_);
v___x_5229_ = ((lean_object*)(l_Lean_Parser_withOpenFn___closed__1));
v___x_5230_ = lean_name_eq(v___x_5228_, v___x_5229_);
lean_dec(v___x_5228_);
if (v___x_5230_ == 0)
{
lean_object* v___x_5231_; 
lean_dec(v_stx_5227_);
v___x_5231_ = lean_apply_2(v_p_5219_, v_c_5220_, v_s_5221_);
return v___x_5231_;
}
else
{
lean_object* v___x_5232_; lean_object* v___x_5233_; lean_object* v___x_5234_; 
v___x_5232_ = lean_unsigned_to_nat(1u);
v___x_5233_ = l_Lean_Syntax_getArg(v_stx_5227_, v___x_5232_);
lean_dec(v_stx_5227_);
v___x_5234_ = l_Lean_Parser_withOpenDeclFnCore(v___x_5233_, v_p_5219_, v_c_5220_, v_s_5221_);
return v___x_5234_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpen(lean_object* v_p_5235_){
_start:
{
lean_object* v_info_5236_; lean_object* v_fn_5237_; lean_object* v___x_5239_; uint8_t v_isShared_5240_; uint8_t v_isSharedCheck_5245_; 
v_info_5236_ = lean_ctor_get(v_p_5235_, 0);
v_fn_5237_ = lean_ctor_get(v_p_5235_, 1);
v_isSharedCheck_5245_ = !lean_is_exclusive(v_p_5235_);
if (v_isSharedCheck_5245_ == 0)
{
v___x_5239_ = v_p_5235_;
v_isShared_5240_ = v_isSharedCheck_5245_;
goto v_resetjp_5238_;
}
else
{
lean_inc(v_fn_5237_);
lean_inc(v_info_5236_);
lean_dec(v_p_5235_);
v___x_5239_ = lean_box(0);
v_isShared_5240_ = v_isSharedCheck_5245_;
goto v_resetjp_5238_;
}
v_resetjp_5238_:
{
lean_object* v___x_5241_; lean_object* v___x_5243_; 
v___x_5241_ = lean_alloc_closure((void*)(l_Lean_Parser_withOpenFn), 3, 1);
lean_closure_set(v___x_5241_, 0, v_fn_5237_);
if (v_isShared_5240_ == 0)
{
lean_ctor_set(v___x_5239_, 1, v___x_5241_);
v___x_5243_ = v___x_5239_;
goto v_reusejp_5242_;
}
else
{
lean_object* v_reuseFailAlloc_5244_; 
v_reuseFailAlloc_5244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5244_, 0, v_info_5236_);
lean_ctor_set(v_reuseFailAlloc_5244_, 1, v___x_5241_);
v___x_5243_ = v_reuseFailAlloc_5244_;
goto v_reusejp_5242_;
}
v_reusejp_5242_:
{
return v___x_5243_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDeclFn(lean_object* v_p_5246_, lean_object* v_c_5247_, lean_object* v_s_5248_){
_start:
{
lean_object* v_stxStack_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; uint8_t v___x_5252_; 
v_stxStack_5249_ = lean_ctor_get(v_s_5248_, 0);
v___x_5250_ = lean_unsigned_to_nat(0u);
v___x_5251_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5249_);
v___x_5252_ = lean_nat_dec_lt(v___x_5250_, v___x_5251_);
lean_dec(v___x_5251_);
if (v___x_5252_ == 0)
{
lean_object* v___x_5253_; 
v___x_5253_ = lean_apply_2(v_p_5246_, v_c_5247_, v_s_5248_);
return v___x_5253_;
}
else
{
lean_object* v_stx_5254_; lean_object* v___x_5255_; 
v_stx_5254_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5249_);
v___x_5255_ = l_Lean_Parser_withOpenDeclFnCore(v_stx_5254_, v_p_5246_, v_c_5247_, v_s_5248_);
return v___x_5255_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withOpenDecl(lean_object* v_p_5256_){
_start:
{
lean_object* v_info_5257_; lean_object* v_fn_5258_; lean_object* v___x_5260_; uint8_t v_isShared_5261_; uint8_t v_isSharedCheck_5266_; 
v_info_5257_ = lean_ctor_get(v_p_5256_, 0);
v_fn_5258_ = lean_ctor_get(v_p_5256_, 1);
v_isSharedCheck_5266_ = !lean_is_exclusive(v_p_5256_);
if (v_isSharedCheck_5266_ == 0)
{
v___x_5260_ = v_p_5256_;
v_isShared_5261_ = v_isSharedCheck_5266_;
goto v_resetjp_5259_;
}
else
{
lean_inc(v_fn_5258_);
lean_inc(v_info_5257_);
lean_dec(v_p_5256_);
v___x_5260_ = lean_box(0);
v_isShared_5261_ = v_isSharedCheck_5266_;
goto v_resetjp_5259_;
}
v_resetjp_5259_:
{
lean_object* v___x_5262_; lean_object* v___x_5264_; 
v___x_5262_ = lean_alloc_closure((void*)(l_Lean_Parser_withOpenDeclFn), 3, 1);
lean_closure_set(v___x_5262_, 0, v_fn_5258_);
if (v_isShared_5261_ == 0)
{
lean_ctor_set(v___x_5260_, 1, v___x_5262_);
v___x_5264_ = v___x_5260_;
goto v_reusejp_5263_;
}
else
{
lean_object* v_reuseFailAlloc_5265_; 
v_reuseFailAlloc_5265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5265_, 0, v_info_5257_);
lean_ctor_set(v_reuseFailAlloc_5265_, 1, v___x_5262_);
v___x_5264_ = v_reuseFailAlloc_5265_;
goto v_reusejp_5263_;
}
v_reusejp_5263_:
{
return v___x_5264_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f(lean_object* v_val_5273_){
_start:
{
lean_object* v___x_5281_; 
v___x_5281_ = l_Lean_Syntax_isStrLit_x3f(v_val_5273_);
if (lean_obj_tag(v___x_5281_) == 1)
{
lean_object* v_val_5282_; lean_object* v___x_5284_; uint8_t v_isShared_5285_; uint8_t v_isSharedCheck_5290_; 
v_val_5282_ = lean_ctor_get(v___x_5281_, 0);
v_isSharedCheck_5290_ = !lean_is_exclusive(v___x_5281_);
if (v_isSharedCheck_5290_ == 0)
{
v___x_5284_ = v___x_5281_;
v_isShared_5285_ = v_isSharedCheck_5290_;
goto v_resetjp_5283_;
}
else
{
lean_inc(v_val_5282_);
lean_dec(v___x_5281_);
v___x_5284_ = lean_box(0);
v_isShared_5285_ = v_isSharedCheck_5290_;
goto v_resetjp_5283_;
}
v_resetjp_5283_:
{
lean_object* v___x_5286_; lean_object* v___x_5288_; 
v___x_5286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5286_, 0, v_val_5282_);
if (v_isShared_5285_ == 0)
{
lean_ctor_set(v___x_5284_, 0, v___x_5286_);
v___x_5288_ = v___x_5284_;
goto v_reusejp_5287_;
}
else
{
lean_object* v_reuseFailAlloc_5289_; 
v_reuseFailAlloc_5289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5289_, 0, v___x_5286_);
v___x_5288_ = v_reuseFailAlloc_5289_;
goto v_reusejp_5287_;
}
v_reusejp_5287_:
{
return v___x_5288_;
}
}
}
else
{
lean_object* v___x_5291_; 
lean_dec(v___x_5281_);
v___x_5291_ = l_Lean_Syntax_isNatLit_x3f(v_val_5273_);
if (lean_obj_tag(v___x_5291_) == 1)
{
lean_object* v_val_5292_; lean_object* v___x_5294_; uint8_t v_isShared_5295_; uint8_t v_isSharedCheck_5300_; 
v_val_5292_ = lean_ctor_get(v___x_5291_, 0);
v_isSharedCheck_5300_ = !lean_is_exclusive(v___x_5291_);
if (v_isSharedCheck_5300_ == 0)
{
v___x_5294_ = v___x_5291_;
v_isShared_5295_ = v_isSharedCheck_5300_;
goto v_resetjp_5293_;
}
else
{
lean_inc(v_val_5292_);
lean_dec(v___x_5291_);
v___x_5294_ = lean_box(0);
v_isShared_5295_ = v_isSharedCheck_5300_;
goto v_resetjp_5293_;
}
v_resetjp_5293_:
{
lean_object* v___x_5296_; lean_object* v___x_5298_; 
v___x_5296_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5296_, 0, v_val_5292_);
if (v_isShared_5295_ == 0)
{
lean_ctor_set(v___x_5294_, 0, v___x_5296_);
v___x_5298_ = v___x_5294_;
goto v_reusejp_5297_;
}
else
{
lean_object* v_reuseFailAlloc_5299_; 
v_reuseFailAlloc_5299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5299_, 0, v___x_5296_);
v___x_5298_ = v_reuseFailAlloc_5299_;
goto v_reusejp_5297_;
}
v_reusejp_5297_:
{
return v___x_5298_;
}
}
}
else
{
lean_dec(v___x_5291_);
if (lean_obj_tag(v_val_5273_) == 2)
{
lean_object* v_val_5301_; lean_object* v___x_5302_; uint8_t v___x_5303_; 
v_val_5301_ = lean_ctor_get(v_val_5273_, 1);
v___x_5302_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__3));
v___x_5303_ = lean_string_dec_eq(v_val_5301_, v___x_5302_);
if (v___x_5303_ == 0)
{
goto v___jp_5274_;
}
else
{
lean_object* v___x_5304_; lean_object* v___x_5305_; 
v___x_5304_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_5304_, 0, v___x_5303_);
v___x_5305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5305_, 0, v___x_5304_);
return v___x_5305_;
}
}
else
{
goto v___jp_5274_;
}
}
}
v___jp_5274_:
{
if (lean_obj_tag(v_val_5273_) == 2)
{
lean_object* v_val_5275_; lean_object* v___x_5276_; uint8_t v___x_5277_; 
v_val_5275_ = lean_ctor_get(v_val_5273_, 1);
v___x_5276_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__0));
v___x_5277_ = lean_string_dec_eq(v_val_5275_, v___x_5276_);
if (v___x_5277_ == 0)
{
lean_object* v___x_5278_; 
v___x_5278_ = lean_box(0);
return v___x_5278_;
}
else
{
lean_object* v___x_5279_; 
v___x_5279_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___closed__2));
return v___x_5279_;
}
}
else
{
lean_object* v___x_5280_; 
v___x_5280_ = lean_box(0);
return v___x_5280_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f___boxed(lean_object* v_val_5306_){
_start:
{
lean_object* v_res_5307_; 
v_res_5307_ = l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f(v_val_5306_);
lean_dec(v_val_5306_);
return v_res_5307_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption(lean_object* v_nameStx_5308_, lean_object* v_v_5309_, lean_object* v_c_5310_){
_start:
{
lean_object* v_toParserModuleContext_5311_; lean_object* v_toInputContext_5312_; lean_object* v_toCacheableParserContext_5313_; lean_object* v_tokens_5314_; lean_object* v___x_5316_; uint8_t v_isShared_5317_; uint8_t v_isSharedCheck_5351_; 
v_toParserModuleContext_5311_ = lean_ctor_get(v_c_5310_, 1);
v_toInputContext_5312_ = lean_ctor_get(v_c_5310_, 0);
v_toCacheableParserContext_5313_ = lean_ctor_get(v_c_5310_, 2);
v_tokens_5314_ = lean_ctor_get(v_c_5310_, 3);
v_isSharedCheck_5351_ = !lean_is_exclusive(v_c_5310_);
if (v_isSharedCheck_5351_ == 0)
{
v___x_5316_ = v_c_5310_;
v_isShared_5317_ = v_isSharedCheck_5351_;
goto v_resetjp_5315_;
}
else
{
lean_inc(v_tokens_5314_);
lean_inc(v_toCacheableParserContext_5313_);
lean_inc(v_toParserModuleContext_5311_);
lean_inc(v_toInputContext_5312_);
lean_dec(v_c_5310_);
v___x_5316_ = lean_box(0);
v_isShared_5317_ = v_isSharedCheck_5351_;
goto v_resetjp_5315_;
}
v_resetjp_5315_:
{
lean_object* v_env_5318_; lean_object* v_options_5319_; lean_object* v_currNamespace_5320_; lean_object* v_openDecls_5321_; lean_object* v___x_5323_; uint8_t v_isShared_5324_; uint8_t v_isSharedCheck_5350_; 
v_env_5318_ = lean_ctor_get(v_toParserModuleContext_5311_, 0);
v_options_5319_ = lean_ctor_get(v_toParserModuleContext_5311_, 1);
v_currNamespace_5320_ = lean_ctor_get(v_toParserModuleContext_5311_, 2);
v_openDecls_5321_ = lean_ctor_get(v_toParserModuleContext_5311_, 3);
v_isSharedCheck_5350_ = !lean_is_exclusive(v_toParserModuleContext_5311_);
if (v_isSharedCheck_5350_ == 0)
{
v___x_5323_ = v_toParserModuleContext_5311_;
v_isShared_5324_ = v_isSharedCheck_5350_;
goto v_resetjp_5322_;
}
else
{
lean_inc(v_openDecls_5321_);
lean_inc(v_currNamespace_5320_);
lean_inc(v_options_5319_);
lean_inc(v_env_5318_);
lean_dec(v_toParserModuleContext_5311_);
v___x_5323_ = lean_box(0);
v_isShared_5324_ = v_isSharedCheck_5350_;
goto v_resetjp_5322_;
}
v_resetjp_5322_:
{
lean_object* v___y_5326_; lean_object* v_map_5333_; uint8_t v_hasTrace_5334_; lean_object* v___x_5336_; uint8_t v_isShared_5337_; uint8_t v_isSharedCheck_5349_; 
v_map_5333_ = lean_ctor_get(v_options_5319_, 0);
v_hasTrace_5334_ = lean_ctor_get_uint8(v_options_5319_, sizeof(void*)*1);
v_isSharedCheck_5349_ = !lean_is_exclusive(v_options_5319_);
if (v_isSharedCheck_5349_ == 0)
{
v___x_5336_ = v_options_5319_;
v_isShared_5337_ = v_isSharedCheck_5349_;
goto v_resetjp_5335_;
}
else
{
lean_inc(v_map_5333_);
lean_dec(v_options_5319_);
v___x_5336_ = lean_box(0);
v_isShared_5337_ = v_isSharedCheck_5349_;
goto v_resetjp_5335_;
}
v___jp_5325_:
{
lean_object* v___x_5328_; 
if (v_isShared_5324_ == 0)
{
lean_ctor_set(v___x_5323_, 1, v___y_5326_);
v___x_5328_ = v___x_5323_;
goto v_reusejp_5327_;
}
else
{
lean_object* v_reuseFailAlloc_5332_; 
v_reuseFailAlloc_5332_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5332_, 0, v_env_5318_);
lean_ctor_set(v_reuseFailAlloc_5332_, 1, v___y_5326_);
lean_ctor_set(v_reuseFailAlloc_5332_, 2, v_currNamespace_5320_);
lean_ctor_set(v_reuseFailAlloc_5332_, 3, v_openDecls_5321_);
v___x_5328_ = v_reuseFailAlloc_5332_;
goto v_reusejp_5327_;
}
v_reusejp_5327_:
{
lean_object* v___x_5330_; 
if (v_isShared_5317_ == 0)
{
lean_ctor_set(v___x_5316_, 1, v___x_5328_);
v___x_5330_ = v___x_5316_;
goto v_reusejp_5329_;
}
else
{
lean_object* v_reuseFailAlloc_5331_; 
v_reuseFailAlloc_5331_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5331_, 0, v_toInputContext_5312_);
lean_ctor_set(v_reuseFailAlloc_5331_, 1, v___x_5328_);
lean_ctor_set(v_reuseFailAlloc_5331_, 2, v_toCacheableParserContext_5313_);
lean_ctor_set(v_reuseFailAlloc_5331_, 3, v_tokens_5314_);
v___x_5330_ = v_reuseFailAlloc_5331_;
goto v_reusejp_5329_;
}
v_reusejp_5329_:
{
return v___x_5330_;
}
}
}
v_resetjp_5335_:
{
lean_object* v___x_5338_; lean_object* v___x_5339_; lean_object* v___x_5340_; 
v___x_5338_ = l_Lean_Syntax_getId(v_nameStx_5308_);
v___x_5339_ = l_Lean_Name_eraseMacroScopes(v___x_5338_);
lean_dec(v___x_5338_);
lean_inc(v___x_5339_);
v___x_5340_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_5339_, v_v_5309_, v_map_5333_);
if (v_hasTrace_5334_ == 0)
{
lean_object* v___x_5341_; uint8_t v___x_5342_; lean_object* v___x_5344_; 
v___x_5341_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0___closed__1));
v___x_5342_ = l_Lean_Name_isPrefixOf(v___x_5341_, v___x_5339_);
lean_dec(v___x_5339_);
if (v_isShared_5337_ == 0)
{
lean_ctor_set(v___x_5336_, 0, v___x_5340_);
v___x_5344_ = v___x_5336_;
goto v_reusejp_5343_;
}
else
{
lean_object* v_reuseFailAlloc_5345_; 
v_reuseFailAlloc_5345_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_5345_, 0, v___x_5340_);
v___x_5344_ = v_reuseFailAlloc_5345_;
goto v_reusejp_5343_;
}
v_reusejp_5343_:
{
lean_ctor_set_uint8(v___x_5344_, sizeof(void*)*1, v___x_5342_);
v___y_5326_ = v___x_5344_;
goto v___jp_5325_;
}
}
else
{
lean_object* v___x_5347_; 
lean_dec(v___x_5339_);
if (v_isShared_5337_ == 0)
{
lean_ctor_set(v___x_5336_, 0, v___x_5340_);
v___x_5347_ = v___x_5336_;
goto v_reusejp_5346_;
}
else
{
lean_object* v_reuseFailAlloc_5348_; 
v_reuseFailAlloc_5348_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_5348_, 0, v___x_5340_);
lean_ctor_set_uint8(v_reuseFailAlloc_5348_, sizeof(void*)*1, v_hasTrace_5334_);
v___x_5347_ = v_reuseFailAlloc_5348_;
goto v_reusejp_5346_;
}
v_reusejp_5346_:
{
v___y_5326_ = v___x_5347_;
goto v___jp_5325_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption___boxed(lean_object* v_nameStx_5352_, lean_object* v_v_5353_, lean_object* v_c_5354_){
_start:
{
lean_object* v_res_5355_; 
v_res_5355_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption(v_nameStx_5352_, v_v_5353_, v_c_5354_);
lean_dec(v_nameStx_5352_);
return v_res_5355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(lean_object* v_nameStx_5356_, lean_object* v_valStx_5357_, lean_object* v_p_5358_, lean_object* v_a_5359_, lean_object* v_a_5360_){
_start:
{
lean_object* v___x_5361_; 
v___x_5361_ = l___private_Lean_Parser_Extension_0__Lean_Parser_optionValueToDataValue_x3f(v_valStx_5357_);
if (!lean_is_scalar(v___x_5361_))
{
lean_object* v_val_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; 
v_val_5363_ = lean_ctor_get(v___x_5361_, 0);
lean_inc(v_val_5363_);
lean_dec_ref_known(v___x_5361_, 1);
v___x_5364_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore_insertOption___boxed), 3, 2);
lean_closure_set(v___x_5364_, 0, v_nameStx_5356_);
lean_closure_set(v___x_5364_, 1, v_val_5363_);
v___x_5365_ = l_Lean_Parser_adaptUncacheableContextFn(v___x_5364_, v_p_5358_, v_a_5359_, v_a_5360_);
return v___x_5365_;
}
else
{
lean_object* v___x_5362_; 
lean_dec(v_nameStx_5356_);
v___x_5362_ = lean_apply_2(v_p_5358_, v_a_5359_, v_a_5360_);
return v___x_5362_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore___boxed(lean_object* v_nameStx_5366_, lean_object* v_valStx_5367_, lean_object* v_p_5368_, lean_object* v_a_5369_, lean_object* v_a_5370_){
_start:
{
lean_object* v_res_5371_; 
v_res_5371_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(v_nameStx_5366_, v_valStx_5367_, v_p_5368_, v_a_5369_, v_a_5370_);
lean_dec(v_valStx_5367_);
return v_res_5371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionFn(lean_object* v_p_5378_, lean_object* v_c_5379_, lean_object* v_s_5380_){
_start:
{
lean_object* v_stxStack_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; uint8_t v___x_5384_; 
v_stxStack_5381_ = lean_ctor_get(v_s_5380_, 0);
v___x_5382_ = lean_unsigned_to_nat(0u);
v___x_5383_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5381_);
v___x_5384_ = lean_nat_dec_lt(v___x_5382_, v___x_5383_);
lean_dec(v___x_5383_);
if (v___x_5384_ == 0)
{
lean_object* v___x_5385_; 
v___x_5385_ = lean_apply_2(v_p_5378_, v_c_5379_, v_s_5380_);
return v___x_5385_;
}
else
{
lean_object* v_stx_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; uint8_t v___x_5389_; 
v_stx_5386_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5381_);
lean_inc(v_stx_5386_);
v___x_5387_ = l_Lean_Syntax_getKind(v_stx_5386_);
v___x_5388_ = ((lean_object*)(l_Lean_Parser_withSetOptionFn___closed__1));
v___x_5389_ = lean_name_eq(v___x_5387_, v___x_5388_);
lean_dec(v___x_5387_);
if (v___x_5389_ == 0)
{
lean_object* v___x_5390_; 
lean_dec(v_stx_5386_);
v___x_5390_ = lean_apply_2(v_p_5378_, v_c_5379_, v_s_5380_);
return v___x_5390_;
}
else
{
lean_object* v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5395_; 
v___x_5391_ = lean_unsigned_to_nat(1u);
v___x_5392_ = l_Lean_Syntax_getArg(v_stx_5386_, v___x_5391_);
v___x_5393_ = lean_unsigned_to_nat(3u);
v___x_5394_ = l_Lean_Syntax_getArg(v_stx_5386_, v___x_5393_);
lean_dec(v_stx_5386_);
v___x_5395_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(v___x_5392_, v___x_5394_, v_p_5378_, v_c_5379_, v_s_5380_);
lean_dec(v___x_5394_);
return v___x_5395_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOption(lean_object* v_p_5396_){
_start:
{
lean_object* v_info_5397_; lean_object* v_fn_5398_; lean_object* v___x_5400_; uint8_t v_isShared_5401_; uint8_t v_isSharedCheck_5406_; 
v_info_5397_ = lean_ctor_get(v_p_5396_, 0);
v_fn_5398_ = lean_ctor_get(v_p_5396_, 1);
v_isSharedCheck_5406_ = !lean_is_exclusive(v_p_5396_);
if (v_isSharedCheck_5406_ == 0)
{
v___x_5400_ = v_p_5396_;
v_isShared_5401_ = v_isSharedCheck_5406_;
goto v_resetjp_5399_;
}
else
{
lean_inc(v_fn_5398_);
lean_inc(v_info_5397_);
lean_dec(v_p_5396_);
v___x_5400_ = lean_box(0);
v_isShared_5401_ = v_isSharedCheck_5406_;
goto v_resetjp_5399_;
}
v_resetjp_5399_:
{
lean_object* v___x_5402_; lean_object* v___x_5404_; 
v___x_5402_ = lean_alloc_closure((void*)(l_Lean_Parser_withSetOptionFn), 3, 1);
lean_closure_set(v___x_5402_, 0, v_fn_5398_);
if (v_isShared_5401_ == 0)
{
lean_ctor_set(v___x_5400_, 1, v___x_5402_);
v___x_5404_ = v___x_5400_;
goto v_reusejp_5403_;
}
else
{
lean_object* v_reuseFailAlloc_5405_; 
v_reuseFailAlloc_5405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5405_, 0, v_info_5397_);
lean_ctor_set(v_reuseFailAlloc_5405_, 1, v___x_5402_);
v___x_5404_ = v_reuseFailAlloc_5405_;
goto v_reusejp_5403_;
}
v_reusejp_5403_:
{
return v___x_5404_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionValueFn(lean_object* v_p_5407_, lean_object* v_c_5408_, lean_object* v_s_5409_){
_start:
{
lean_object* v_stxStack_5410_; lean_object* v_sz_5411_; lean_object* v___x_5412_; uint8_t v___x_5413_; 
v_stxStack_5410_ = lean_ctor_get(v_s_5409_, 0);
v_sz_5411_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5410_);
v___x_5412_ = lean_unsigned_to_nat(3u);
v___x_5413_ = lean_nat_dec_le(v___x_5412_, v_sz_5411_);
if (v___x_5413_ == 0)
{
lean_object* v___x_5414_; 
lean_dec(v_sz_5411_);
v___x_5414_ = lean_apply_2(v_p_5407_, v_c_5408_, v_s_5409_);
return v___x_5414_;
}
else
{
lean_object* v___x_5415_; lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; 
v___x_5415_ = lean_nat_sub(v_sz_5411_, v___x_5412_);
lean_dec(v_sz_5411_);
v___x_5416_ = l_Lean_Parser_SyntaxStack_get_x21(v_stxStack_5410_, v___x_5415_);
lean_dec(v___x_5415_);
v___x_5417_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5410_);
v___x_5418_ = l___private_Lean_Parser_Extension_0__Lean_Parser_withSetOptionValueFnCore(v___x_5416_, v___x_5417_, v_p_5407_, v_c_5408_, v_s_5409_);
lean_dec(v___x_5417_);
return v___x_5418_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withSetOptionValue(lean_object* v_p_5419_){
_start:
{
lean_object* v_info_5420_; lean_object* v_fn_5421_; lean_object* v___x_5423_; uint8_t v_isShared_5424_; uint8_t v_isSharedCheck_5429_; 
v_info_5420_ = lean_ctor_get(v_p_5419_, 0);
v_fn_5421_ = lean_ctor_get(v_p_5419_, 1);
v_isSharedCheck_5429_ = !lean_is_exclusive(v_p_5419_);
if (v_isSharedCheck_5429_ == 0)
{
v___x_5423_ = v_p_5419_;
v_isShared_5424_ = v_isSharedCheck_5429_;
goto v_resetjp_5422_;
}
else
{
lean_inc(v_fn_5421_);
lean_inc(v_info_5420_);
lean_dec(v_p_5419_);
v___x_5423_ = lean_box(0);
v_isShared_5424_ = v_isSharedCheck_5429_;
goto v_resetjp_5422_;
}
v_resetjp_5422_:
{
lean_object* v___x_5425_; lean_object* v___x_5427_; 
v___x_5425_ = lean_alloc_closure((void*)(l_Lean_Parser_withSetOptionValueFn), 3, 1);
lean_closure_set(v___x_5425_, 0, v_fn_5421_);
if (v_isShared_5424_ == 0)
{
lean_ctor_set(v___x_5423_, 1, v___x_5425_);
v___x_5427_ = v___x_5423_;
goto v_reusejp_5426_;
}
else
{
lean_object* v_reuseFailAlloc_5428_; 
v_reuseFailAlloc_5428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5428_, 0, v_info_5420_);
lean_ctor_set(v_reuseFailAlloc_5428_, 1, v___x_5425_);
v___x_5427_ = v_reuseFailAlloc_5428_;
goto v_reusejp_5426_;
}
v_reusejp_5426_:
{
return v___x_5427_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(lean_object* v___x_5430_){
_start:
{
lean_object* v___x_5432_; lean_object* v___x_5433_; 
v___x_5432_ = lean_st_ref_get(v___x_5430_);
v___x_5433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5433_, 0, v___x_5432_);
return v___x_5433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed(lean_object* v___x_5434_, lean_object* v___y_5435_){
_start:
{
lean_object* v_res_5436_; 
v_res_5436_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(v___x_5434_);
lean_dec(v___x_5434_);
return v_res_5436_;
}
}
static lean_object* _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5437_; lean_object* v___f_5438_; 
v___x_5437_ = l_Lean_Parser_parserAliasesRef;
v___f_5438_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_5438_, 0, v___x_5437_);
return v___f_5438_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5445_; lean_object* v___x_5446_; lean_object* v___x_5447_; lean_object* v___x_5448_; uint8_t v___x_5449_; lean_object* v___x_5450_; 
v___f_5445_ = lean_obj_once(&l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_, &l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_);
v___x_5446_ = lean_box(0);
v___x_5447_ = lean_box(2);
v___x_5448_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_));
v___x_5449_ = 0;
v___x_5450_ = l_Lean_registerEnvExtension___redArg(v___f_5445_, v___x_5446_, v___x_5447_, v___x_5448_, v___x_5449_, v___x_5449_);
return v___x_5450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed(lean_object* v_a_5451_){
_start:
{
lean_object* v_res_5452_; 
v_res_5452_ = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_();
return v_res_5452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorIdx___impl(lean_object* v_x_5453_){
_start:
{
lean_object* v___x_5454_; 
v___x_5454_ = lean_obj_tag_nat(v_x_5453_);
return v___x_5454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorIdx___impl___boxed(lean_object* v_x_5455_){
_start:
{
lean_object* v_res_5456_; 
v_res_5456_ = l_Lean_Parser_ParserResolution_ctorIdx___impl(v_x_5455_);
lean_dec_ref(v_x_5455_);
return v_res_5456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim___redArg(lean_object* v_t_5457_, lean_object* v_k_5458_){
_start:
{
switch(lean_ptr_tag(v_t_5457_))
{
case 0:
{
lean_object* v_cat_5459_; lean_object* v___x_5460_; 
v_cat_5459_ = lean_ctor_get(v_t_5457_, 0);
lean_inc(v_cat_5459_);
lean_dec_ref_known(v_t_5457_, 1);
v___x_5460_ = lean_apply_1(v_k_5458_, v_cat_5459_);
return v___x_5460_;
}
case 1:
{
lean_object* v_decl_5461_; uint8_t v_isDescr_5462_; lean_object* v___x_5463_; lean_object* v___x_5464_; 
v_decl_5461_ = lean_ctor_get(v_t_5457_, 0);
lean_inc(v_decl_5461_);
v_isDescr_5462_ = lean_ctor_get_uint8(v_t_5457_, sizeof(void*)*1);
lean_dec_ref_known(v_t_5457_, 1);
v___x_5463_ = lean_box(v_isDescr_5462_);
v___x_5464_ = lean_apply_2(v_k_5458_, v_decl_5461_, v___x_5463_);
return v___x_5464_;
}
case 2:
{
lean_object* v_p_5465_; lean_object* v___x_5466_; 
v_p_5465_ = lean_ctor_get(v_t_5457_, 0);
lean_inc_ref(v_p_5465_);
lean_dec_ref_known(v_t_5457_, 1);
v___x_5466_ = lean_apply_1(v_k_5458_, v_p_5465_);
return v___x_5466_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim(lean_object* v_motive_5467_, lean_object* v_ctorIdx_5468_, lean_object* v_t_5469_, lean_object* v_h_5470_, lean_object* v_k_5471_){
_start:
{
lean_object* v___x_5472_; 
v___x_5472_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5469_, v_k_5471_);
return v___x_5472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_ctorElim___boxed(lean_object* v_motive_5473_, lean_object* v_ctorIdx_5474_, lean_object* v_t_5475_, lean_object* v_h_5476_, lean_object* v_k_5477_){
_start:
{
lean_object* v_res_5478_; 
v_res_5478_ = l_Lean_Parser_ParserResolution_ctorElim(v_motive_5473_, v_ctorIdx_5474_, v_t_5475_, v_h_5476_, v_k_5477_);
lean_dec(v_ctorIdx_5474_);
return v_res_5478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_category_elim___redArg(lean_object* v_t_5479_, lean_object* v_category_5480_){
_start:
{
lean_object* v___x_5481_; 
v___x_5481_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5479_, v_category_5480_);
return v___x_5481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_category_elim(lean_object* v_motive_5482_, lean_object* v_t_5483_, lean_object* v_h_5484_, lean_object* v_category_5485_){
_start:
{
lean_object* v___x_5486_; 
v___x_5486_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5483_, v_category_5485_);
return v___x_5486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_parser_elim___redArg(lean_object* v_t_5487_, lean_object* v_parser_5488_){
_start:
{
lean_object* v___x_5489_; 
v___x_5489_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5487_, v_parser_5488_);
return v___x_5489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_parser_elim(lean_object* v_motive_5490_, lean_object* v_t_5491_, lean_object* v_h_5492_, lean_object* v_parser_5493_){
_start:
{
lean_object* v___x_5494_; 
v___x_5494_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5491_, v_parser_5493_);
return v___x_5494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_alias_elim___redArg(lean_object* v_t_5495_, lean_object* v_alias_5496_){
_start:
{
lean_object* v___x_5497_; 
v___x_5497_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5495_, v_alias_5496_);
return v___x_5497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserResolution_alias_elim(lean_object* v_motive_5498_, lean_object* v_t_5499_, lean_object* v_h_5500_, lean_object* v_alias_5501_){
_start:
{
lean_object* v___x_5502_; 
v___x_5502_ = l_Lean_Parser_ParserResolution_ctorElim___redArg(v_t_5499_, v_alias_5501_);
return v___x_5502_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(lean_object* v_env_5506_, lean_object* v_name_5507_){
_start:
{
uint8_t v___x_5508_; lean_object* v___x_5509_; 
v___x_5508_ = 0;
v___x_5509_ = l_Lean_Environment_find_x3f(v_env_5506_, v_name_5507_, v___x_5508_);
if (!lean_is_scalar(v___x_5509_))
{
lean_object* v_val_5511_; lean_object* v___x_5513_; uint8_t v_isShared_5514_; uint8_t v_isSharedCheck_5558_; 
v_val_5511_ = lean_ctor_get(v___x_5509_, 0);
v_isSharedCheck_5558_ = !lean_is_exclusive(v___x_5509_);
if (v_isSharedCheck_5558_ == 0)
{
v___x_5513_ = v___x_5509_;
v_isShared_5514_ = v_isSharedCheck_5558_;
goto v_resetjp_5512_;
}
else
{
lean_inc(v_val_5511_);
lean_dec(v___x_5509_);
v___x_5513_ = lean_box(0);
v_isShared_5514_ = v_isSharedCheck_5558_;
goto v_resetjp_5512_;
}
v_resetjp_5512_:
{
lean_object* v___x_5515_; 
v___x_5515_ = l_Lean_ConstantInfo_type(v_val_5511_);
lean_dec(v_val_5511_);
if (lean_ptr_tag(v___x_5515_) == 4)
{
lean_object* v_declName_5516_; 
v_declName_5516_ = lean_ctor_get(v___x_5515_, 0);
lean_inc(v_declName_5516_);
lean_dec_ref_known(v___x_5515_, 2);
if (lean_obj_tag(v_declName_5516_) == 1)
{
lean_object* v_pre_5517_; 
v_pre_5517_ = lean_ctor_get(v_declName_5516_, 0);
lean_inc(v_pre_5517_);
if (lean_obj_tag(v_pre_5517_) == 1)
{
lean_object* v_pre_5518_; 
v_pre_5518_ = lean_ctor_get(v_pre_5517_, 0);
switch(lean_obj_tag(v_pre_5518_))
{
case 1:
{
lean_object* v_pre_5519_; 
lean_inc_ref(v_pre_5518_);
lean_del_object(v___x_5513_);
v_pre_5519_ = lean_ctor_get(v_pre_5518_, 0);
if (lean_obj_tag(v_pre_5519_) == 0)
{
lean_object* v_str_5520_; lean_object* v_str_5521_; lean_object* v_str_5522_; lean_object* v___x_5523_; uint8_t v___x_5524_; 
v_str_5520_ = lean_ctor_get(v_declName_5516_, 1);
lean_inc_ref(v_str_5520_);
lean_dec_ref_known(v_declName_5516_, 2);
v_str_5521_ = lean_ctor_get(v_pre_5517_, 1);
lean_inc_ref(v_str_5521_);
lean_dec_ref_known(v_pre_5517_, 2);
v_str_5522_ = lean_ctor_get(v_pre_5518_, 1);
lean_inc_ref(v_str_5522_);
lean_dec_ref_known(v_pre_5518_, 2);
v___x_5523_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_5524_ = lean_string_dec_eq(v_str_5522_, v___x_5523_);
lean_dec_ref(v_str_5522_);
if (v___x_5524_ == 0)
{
lean_object* v___x_5525_; 
lean_dec_ref(v_str_5521_);
lean_dec_ref(v_str_5520_);
v___x_5525_ = lean_box(0);
return v___x_5525_;
}
else
{
lean_object* v___x_5526_; uint8_t v___x_5527_; 
v___x_5526_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__4));
v___x_5527_ = lean_string_dec_eq(v_str_5521_, v___x_5526_);
lean_dec_ref(v_str_5521_);
if (v___x_5527_ == 0)
{
lean_object* v___x_5528_; 
lean_dec_ref(v_str_5520_);
v___x_5528_ = lean_box(0);
return v___x_5528_;
}
else
{
uint8_t v___x_5529_; 
v___x_5529_ = lean_string_dec_eq(v_str_5520_, v___x_5526_);
if (v___x_5529_ == 0)
{
lean_object* v___x_5530_; uint8_t v___x_5531_; 
v___x_5530_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__5));
v___x_5531_ = lean_string_dec_eq(v_str_5520_, v___x_5530_);
lean_dec_ref(v_str_5520_);
if (v___x_5531_ == 0)
{
lean_object* v___x_5532_; 
v___x_5532_ = lean_box(0);
return v___x_5532_;
}
else
{
lean_object* v___x_5533_; 
v___x_5533_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___closed__0));
return v___x_5533_;
}
}
else
{
lean_object* v___x_5534_; 
lean_dec_ref(v_str_5520_);
v___x_5534_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___closed__0));
return v___x_5534_;
}
}
}
}
else
{
lean_object* v___x_5535_; 
lean_dec_ref_known(v_pre_5518_, 2);
lean_dec_ref_known(v_pre_5517_, 2);
lean_dec_ref_known(v_declName_5516_, 2);
v___x_5535_ = lean_box(0);
return v___x_5535_;
}
}
case 0:
{
lean_object* v_str_5536_; lean_object* v_str_5537_; lean_object* v___x_5538_; uint8_t v___x_5539_; 
v_str_5536_ = lean_ctor_get(v_declName_5516_, 1);
lean_inc_ref(v_str_5536_);
lean_dec_ref_known(v_declName_5516_, 2);
v_str_5537_ = lean_ctor_get(v_pre_5517_, 1);
lean_inc_ref(v_str_5537_);
lean_dec_ref_known(v_pre_5517_, 2);
v___x_5538_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__3));
v___x_5539_ = lean_string_dec_eq(v_str_5537_, v___x_5538_);
lean_dec_ref(v_str_5537_);
if (v___x_5539_ == 0)
{
lean_object* v___x_5540_; 
lean_dec_ref(v_str_5536_);
lean_del_object(v___x_5513_);
v___x_5540_ = lean_box(0);
return v___x_5540_;
}
else
{
lean_object* v___x_5541_; uint8_t v___x_5542_; 
v___x_5541_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__6));
v___x_5542_ = lean_string_dec_eq(v_str_5536_, v___x_5541_);
if (v___x_5542_ == 0)
{
lean_object* v___x_5543_; uint8_t v___x_5544_; 
v___x_5543_ = ((lean_object*)(l_Lean_Parser_mkParserOfConstantUnsafe___closed__7));
v___x_5544_ = lean_string_dec_eq(v_str_5536_, v___x_5543_);
lean_dec_ref(v_str_5536_);
if (v___x_5544_ == 0)
{
lean_object* v___x_5545_; 
lean_del_object(v___x_5513_);
v___x_5545_ = lean_box(0);
return v___x_5545_;
}
else
{
lean_object* v___x_5546_; lean_object* v___x_5548_; 
v___x_5546_ = lean_box(v___x_5539_);
if (v_isShared_5514_ == 0)
{
lean_ctor_set(v___x_5513_, 0, v___x_5546_);
v___x_5548_ = v___x_5513_;
goto v_reusejp_5547_;
}
else
{
lean_object* v_reuseFailAlloc_5549_; 
v_reuseFailAlloc_5549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5549_, 0, v___x_5546_);
v___x_5548_ = v_reuseFailAlloc_5549_;
goto v_reusejp_5547_;
}
v_reusejp_5547_:
{
return v___x_5548_;
}
}
}
else
{
lean_object* v___x_5550_; lean_object* v___x_5552_; 
lean_dec_ref(v_str_5536_);
v___x_5550_ = lean_box(v___x_5539_);
if (v_isShared_5514_ == 0)
{
lean_ctor_set(v___x_5513_, 0, v___x_5550_);
v___x_5552_ = v___x_5513_;
goto v_reusejp_5551_;
}
else
{
lean_object* v_reuseFailAlloc_5553_; 
v_reuseFailAlloc_5553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5553_, 0, v___x_5550_);
v___x_5552_ = v_reuseFailAlloc_5553_;
goto v_reusejp_5551_;
}
v_reusejp_5551_:
{
return v___x_5552_;
}
}
}
}
default: 
{
lean_object* v___x_5554_; 
lean_dec_ref_known(v_pre_5517_, 2);
lean_dec_ref_known(v_declName_5516_, 2);
lean_del_object(v___x_5513_);
v___x_5554_ = lean_box(0);
return v___x_5554_;
}
}
}
else
{
lean_object* v___x_5555_; 
lean_dec(v_pre_5517_);
lean_dec_ref_known(v_declName_5516_, 2);
lean_del_object(v___x_5513_);
v___x_5555_ = lean_box(0);
return v___x_5555_;
}
}
else
{
lean_object* v___x_5556_; 
lean_dec(v_declName_5516_);
lean_del_object(v___x_5513_);
v___x_5556_ = lean_box(0);
return v___x_5556_;
}
}
else
{
lean_object* v___x_5557_; 
lean_dec_ref(v___x_5515_);
lean_del_object(v___x_5513_);
v___x_5557_ = lean_box(0);
return v___x_5557_;
}
}
}
else
{
lean_object* v___x_5510_; 
v___x_5510_ = lean_box(0);
return v___x_5510_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser___boxed(lean_object* v_env_5559_, lean_object* v_name_5560_){
_start:
{
lean_object* v_res_5561_; 
v_res_5561_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(v_env_5559_, v_name_5560_);
lean_dec(v_name_5560_);
lean_dec_ref(v_env_5559_);
return v_res_5561_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1(lean_object* v_env_5562_, lean_object* v_a_5563_, lean_object* v_a_5564_){
_start:
{
if (!lean_is_scalar(v_a_5563_))
{
lean_object* v_head_5566_; lean_object* v_snd_5567_; 
v_head_5566_ = lean_ctor_get(v_a_5563_, 0);
v_snd_5567_ = lean_ctor_get(v_head_5566_, 1);
if (lean_obj_tag(v_snd_5567_) == 0)
{
lean_object* v_tail_5568_; lean_object* v_fst_5569_; lean_object* v___x_5570_; 
v_tail_5568_ = lean_ctor_get(v_a_5563_, 1);
v_fst_5569_ = lean_ctor_get(v_head_5566_, 0);
v___x_5570_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(v_env_5562_, v_fst_5569_);
if (!lean_is_scalar(v___x_5570_))
{
lean_object* v_val_5572_; lean_object* v___x_5573_; uint8_t v___x_5574_; lean_object* v___x_5575_; 
v_val_5572_ = lean_ctor_get(v___x_5570_, 0);
lean_inc(v_val_5572_);
lean_dec_ref_known(v___x_5570_, 1);
lean_inc(v_fst_5569_);
v___x_5573_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_5573_, 0, v_fst_5569_);
v___x_5574_ = lean_unbox(v_val_5572_);
lean_dec(v_val_5572_);
lean_ctor_set_uint8(v___x_5573_, sizeof(void*)*1, v___x_5574_);
v___x_5575_ = lean_array_push(v_a_5564_, v___x_5573_);
v_a_5563_ = v_tail_5568_;
v_a_5564_ = v___x_5575_;
goto _start;
}
else
{
v_a_5563_ = v_tail_5568_;
goto _start;
}
}
else
{
lean_object* v_tail_5577_; 
v_tail_5577_ = lean_ctor_get(v_a_5563_, 1);
v_a_5563_ = v_tail_5577_;
goto _start;
}
}
else
{
lean_object* v___x_5565_; 
v___x_5565_ = lean_array_to_list(v_a_5564_);
return v___x_5565_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1___boxed(lean_object* v_env_5579_, lean_object* v_a_5580_, lean_object* v_a_5581_){
_start:
{
lean_object* v_res_5582_; 
v_res_5582_ = l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1(v_env_5579_, v_a_5580_, v_a_5581_);
lean_dec(v_a_5580_);
lean_dec_ref(v_env_5579_);
return v_res_5582_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(lean_object* v_env_5586_, lean_object* v_as_x27_5587_, lean_object* v_b_5588_){
_start:
{
if (!lean_is_scalar(v_as_x27_5587_))
{
lean_object* v_head_5589_; lean_object* v_tail_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; 
v_head_5589_ = lean_ctor_get(v_as_x27_5587_, 0);
v_tail_5590_ = lean_ctor_get(v_as_x27_5587_, 1);
v___x_5591_ = lean_box(0);
v___x_5592_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___closed__0));
if (lean_obj_tag(v_head_5589_) == 1)
{
lean_object* v_fields_5593_; 
v_fields_5593_ = lean_ctor_get(v_head_5589_, 1);
if (lean_obj_tag(v_fields_5593_) == 0)
{
lean_object* v_n_5594_; lean_object* v___x_5595_; 
v_n_5594_ = lean_ctor_get(v_head_5589_, 0);
v___x_5595_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_isParser(v_env_5586_, v_n_5594_);
if (lean_obj_tag(v___x_5595_) == 1)
{
lean_object* v_val_5596_; lean_object* v___x_5598_; uint8_t v_isShared_5599_; uint8_t v_isSharedCheck_5608_; 
v_val_5596_ = lean_ctor_get(v___x_5595_, 0);
v_isSharedCheck_5608_ = !lean_is_exclusive(v___x_5595_);
if (v_isSharedCheck_5608_ == 0)
{
v___x_5598_ = v___x_5595_;
v_isShared_5599_ = v_isSharedCheck_5608_;
goto v_resetjp_5597_;
}
else
{
lean_inc(v_val_5596_);
lean_dec(v___x_5595_);
v___x_5598_ = lean_box(0);
v_isShared_5599_ = v_isSharedCheck_5608_;
goto v_resetjp_5597_;
}
v_resetjp_5597_:
{
lean_object* v___x_5600_; uint8_t v___x_5601_; lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5605_; 
lean_inc(v_n_5594_);
v___x_5600_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_5600_, 0, v_n_5594_);
v___x_5601_ = lean_unbox(v_val_5596_);
lean_dec(v_val_5596_);
lean_ctor_set_uint8(v___x_5600_, sizeof(void*)*1, v___x_5601_);
v___x_5602_ = lean_box(0);
v___x_5603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5603_, 0, v___x_5600_);
lean_ctor_set(v___x_5603_, 1, v___x_5602_);
if (v_isShared_5599_ == 0)
{
lean_ctor_set(v___x_5598_, 0, v___x_5603_);
v___x_5605_ = v___x_5598_;
goto v_reusejp_5604_;
}
else
{
lean_object* v_reuseFailAlloc_5607_; 
v_reuseFailAlloc_5607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5607_, 0, v___x_5603_);
v___x_5605_ = v_reuseFailAlloc_5607_;
goto v_reusejp_5604_;
}
v_reusejp_5604_:
{
lean_object* v___x_5606_; 
v___x_5606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5606_, 0, v___x_5605_);
lean_ctor_set(v___x_5606_, 1, v___x_5591_);
return v___x_5606_;
}
}
}
else
{
lean_dec(v___x_5595_);
v_as_x27_5587_ = v_tail_5590_;
v_b_5588_ = v___x_5592_;
goto _start;
}
}
else
{
v_as_x27_5587_ = v_tail_5590_;
v_b_5588_ = v___x_5592_;
goto _start;
}
}
else
{
v_as_x27_5587_ = v_tail_5590_;
v_b_5588_ = v___x_5592_;
goto _start;
}
}
else
{
lean_inc_ref(v_b_5588_);
return v_b_5588_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___boxed(lean_object* v_env_5612_, lean_object* v_as_x27_5613_, lean_object* v_b_5614_){
_start:
{
lean_object* v_res_5615_; 
v_res_5615_ = l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(v_env_5612_, v_as_x27_5613_, v_b_5614_);
lean_dec_ref(v_b_5614_);
lean_dec(v_as_x27_5613_);
lean_dec_ref(v_env_5612_);
return v_res_5615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(lean_object* v_env_5618_, lean_object* v_opts_5619_, lean_object* v_currNamespace_5620_, lean_object* v_openDecls_5621_, lean_object* v_ident_5622_){
_start:
{
if (lean_obj_tag(v_ident_5622_) == 3)
{
lean_object* v_val_5623_; lean_object* v_preresolved_5624_; lean_object* v___x_5625_; lean_object* v___x_5626_; lean_object* v_fst_5627_; lean_object* v___x_5629_; uint8_t v_isShared_5630_; uint8_t v_isSharedCheck_5662_; 
v_val_5623_ = lean_ctor_get(v_ident_5622_, 2);
lean_inc(v_val_5623_);
v_preresolved_5624_ = lean_ctor_get(v_ident_5622_, 3);
lean_inc(v_preresolved_5624_);
lean_dec_ref_known(v_ident_5622_, 4);
v___x_5625_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg___closed__0));
v___x_5626_ = l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(v_env_5618_, v_preresolved_5624_, v___x_5625_);
lean_dec(v_preresolved_5624_);
v_fst_5627_ = lean_ctor_get(v___x_5626_, 0);
v_isSharedCheck_5662_ = !lean_is_exclusive(v___x_5626_);
if (v_isSharedCheck_5662_ == 0)
{
lean_object* v_unused_5663_; 
v_unused_5663_ = lean_ctor_get(v___x_5626_, 1);
lean_dec(v_unused_5663_);
v___x_5629_ = v___x_5626_;
v_isShared_5630_ = v_isSharedCheck_5662_;
goto v_resetjp_5628_;
}
else
{
lean_inc(v_fst_5627_);
lean_dec(v___x_5626_);
v___x_5629_ = lean_box(0);
v_isShared_5630_ = v_isSharedCheck_5662_;
goto v_resetjp_5628_;
}
v_resetjp_5628_:
{
if (!lean_is_scalar(v_fst_5627_))
{
lean_object* v_val_5661_; 
lean_del_object(v___x_5629_);
lean_dec(v_val_5623_);
lean_dec(v_openDecls_5621_);
lean_dec(v_currNamespace_5620_);
v_val_5661_ = lean_ctor_get(v_fst_5627_, 0);
lean_inc(v_val_5661_);
lean_dec_ref_known(v_fst_5627_, 1);
return v_val_5661_;
}
else
{
lean_object* v___x_5631_; uint8_t v___x_5632_; 
v___x_5631_ = l_Lean_Name_eraseMacroScopes(v_val_5623_);
v___x_5632_ = l_Lean_Parser_isParserCategory(v_env_5618_, v___x_5631_);
if (v___x_5632_ == 0)
{
lean_object* v___x_5633_; lean_object* v___x_5634_; lean_object* v___x_5635_; uint8_t v___x_5636_; 
v___x_5633_ = l_Lean_ResolveName_resolveGlobalName(v_env_5618_, v_opts_5619_, v_currNamespace_5620_, v_openDecls_5621_, v_val_5623_);
v___x_5634_ = ((lean_object*)(l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore___closed__0));
v___x_5635_ = l_List_filterMapTR_go___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__1(v_env_5618_, v___x_5633_, v___x_5634_);
lean_dec(v___x_5633_);
v___x_5636_ = l_List_isEmpty___redArg(v___x_5635_);
if (v___x_5636_ == 0)
{
lean_dec(v___x_5631_);
lean_del_object(v___x_5629_);
return v___x_5635_;
}
else
{
lean_object* v___x_5637_; lean_object* v_asyncMode_5638_; lean_object* v___x_5639_; lean_object* v___x_5640_; lean_object* v___x_5641_; lean_object* v___x_5642_; 
lean_dec(v___x_5635_);
v___x_5637_ = l_Lean_Parser_aliasExtension;
v_asyncMode_5638_ = lean_ctor_get(v___x_5637_, 2);
v___x_5639_ = lean_box(1);
v___x_5640_ = lean_box(0);
v___x_5641_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5639_, v___x_5637_, v_env_5618_, v_asyncMode_5638_, v___x_5640_, v___x_5632_);
v___x_5642_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_5641_, v___x_5631_);
lean_dec(v___x_5631_);
lean_dec(v___x_5641_);
if (lean_obj_tag(v___x_5642_) == 1)
{
lean_object* v_val_5643_; lean_object* v___x_5645_; uint8_t v_isShared_5646_; uint8_t v_isSharedCheck_5654_; 
v_val_5643_ = lean_ctor_get(v___x_5642_, 0);
v_isSharedCheck_5654_ = !lean_is_exclusive(v___x_5642_);
if (v_isSharedCheck_5654_ == 0)
{
v___x_5645_ = v___x_5642_;
v_isShared_5646_ = v_isSharedCheck_5654_;
goto v_resetjp_5644_;
}
else
{
lean_inc(v_val_5643_);
lean_dec(v___x_5642_);
v___x_5645_ = lean_box(0);
v_isShared_5646_ = v_isSharedCheck_5654_;
goto v_resetjp_5644_;
}
v_resetjp_5644_:
{
lean_object* v___x_5648_; 
if (v_isShared_5646_ == 0)
{
lean_ctor_set_tag(v___x_5645_, 2);
v___x_5648_ = v___x_5645_;
goto v_reusejp_5647_;
}
else
{
lean_object* v_reuseFailAlloc_5653_; 
v_reuseFailAlloc_5653_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5653_, 0, v_val_5643_);
v___x_5648_ = v_reuseFailAlloc_5653_;
goto v_reusejp_5647_;
}
v_reusejp_5647_:
{
lean_object* v___x_5649_; lean_object* v___x_5651_; 
v___x_5649_ = lean_box(0);
if (v_isShared_5630_ == 0)
{
lean_ctor_set_tag(v___x_5629_, 1);
lean_ctor_set(v___x_5629_, 1, v___x_5649_);
lean_ctor_set(v___x_5629_, 0, v___x_5648_);
v___x_5651_ = v___x_5629_;
goto v_reusejp_5650_;
}
else
{
lean_object* v_reuseFailAlloc_5652_; 
v_reuseFailAlloc_5652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5652_, 0, v___x_5648_);
lean_ctor_set(v_reuseFailAlloc_5652_, 1, v___x_5649_);
v___x_5651_ = v_reuseFailAlloc_5652_;
goto v_reusejp_5650_;
}
v_reusejp_5650_:
{
return v___x_5651_;
}
}
}
}
else
{
lean_object* v___x_5655_; 
lean_dec(v___x_5642_);
lean_del_object(v___x_5629_);
v___x_5655_ = lean_box(0);
return v___x_5655_;
}
}
}
else
{
lean_object* v___x_5656_; lean_object* v___x_5657_; lean_object* v___x_5659_; 
lean_dec(v_val_5623_);
lean_dec(v_openDecls_5621_);
lean_dec(v_currNamespace_5620_);
v___x_5656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5656_, 0, v___x_5631_);
v___x_5657_ = lean_box(0);
if (v_isShared_5630_ == 0)
{
lean_ctor_set_tag(v___x_5629_, 1);
lean_ctor_set(v___x_5629_, 1, v___x_5657_);
lean_ctor_set(v___x_5629_, 0, v___x_5656_);
v___x_5659_ = v___x_5629_;
goto v_reusejp_5658_;
}
else
{
lean_object* v_reuseFailAlloc_5660_; 
v_reuseFailAlloc_5660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5660_, 0, v___x_5656_);
lean_ctor_set(v_reuseFailAlloc_5660_, 1, v___x_5657_);
v___x_5659_ = v_reuseFailAlloc_5660_;
goto v_reusejp_5658_;
}
v_reusejp_5658_:
{
return v___x_5659_;
}
}
}
}
}
else
{
lean_object* v___x_5664_; 
lean_dec(v_ident_5622_);
lean_dec(v_openDecls_5621_);
lean_dec(v_currNamespace_5620_);
v___x_5664_ = lean_box(0);
return v___x_5664_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore___boxed(lean_object* v_env_5665_, lean_object* v_opts_5666_, lean_object* v_currNamespace_5667_, lean_object* v_openDecls_5668_, lean_object* v_ident_5669_){
_start:
{
lean_object* v_res_5670_; 
v_res_5670_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(v_env_5665_, v_opts_5666_, v_currNamespace_5667_, v_openDecls_5668_, v_ident_5669_);
lean_dec_ref(v_opts_5666_);
lean_dec_ref(v_env_5665_);
return v_res_5670_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0(lean_object* v_env_5671_, lean_object* v_as_5672_, lean_object* v_as_x27_5673_, lean_object* v_b_5674_, lean_object* v_a_5675_){
_start:
{
lean_object* v___x_5676_; 
v___x_5676_ = l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___redArg(v_env_5671_, v_as_x27_5673_, v_b_5674_);
return v___x_5676_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0___boxed(lean_object* v_env_5677_, lean_object* v_as_5678_, lean_object* v_as_x27_5679_, lean_object* v_b_5680_, lean_object* v_a_5681_){
_start:
{
lean_object* v_res_5682_; 
v_res_5682_ = l_List_forIn_x27_loop___at___00__private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore_spec__0(v_env_5677_, v_as_5678_, v_as_x27_5679_, v_b_5680_, v_a_5681_);
lean_dec_ref(v_b_5680_);
lean_dec(v_as_x27_5679_);
lean_dec(v_as_5678_);
lean_dec_ref(v_env_5677_);
return v_res_5682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_resolveParserName(lean_object* v_ctx_5683_, lean_object* v_id_5684_, uint8_t v_unsetExporting_5685_){
_start:
{
lean_object* v___y_5687_; 
if (v_unsetExporting_5685_ == 0)
{
lean_object* v_toParserModuleContext_5693_; lean_object* v_env_5694_; 
v_toParserModuleContext_5693_ = lean_ctor_get(v_ctx_5683_, 1);
v_env_5694_ = lean_ctor_get(v_toParserModuleContext_5693_, 0);
lean_inc_ref(v_env_5694_);
v___y_5687_ = v_env_5694_;
goto v___jp_5686_;
}
else
{
lean_object* v_toParserModuleContext_5695_; lean_object* v_env_5696_; uint8_t v___x_5697_; lean_object* v___x_5698_; 
v_toParserModuleContext_5695_ = lean_ctor_get(v_ctx_5683_, 1);
v_env_5696_ = lean_ctor_get(v_toParserModuleContext_5695_, 0);
v___x_5697_ = 0;
lean_inc_ref(v_env_5696_);
v___x_5698_ = l_Lean_Environment_setExporting(v_env_5696_, v___x_5697_);
v___y_5687_ = v___x_5698_;
goto v___jp_5686_;
}
v___jp_5686_:
{
lean_object* v_toParserModuleContext_5688_; lean_object* v_options_5689_; lean_object* v_currNamespace_5690_; lean_object* v_openDecls_5691_; lean_object* v___x_5692_; 
v_toParserModuleContext_5688_ = lean_ctor_get(v_ctx_5683_, 1);
lean_inc_ref(v_toParserModuleContext_5688_);
lean_dec_ref(v_ctx_5683_);
v_options_5689_ = lean_ctor_get(v_toParserModuleContext_5688_, 1);
lean_inc_ref(v_options_5689_);
v_currNamespace_5690_ = lean_ctor_get(v_toParserModuleContext_5688_, 2);
lean_inc(v_currNamespace_5690_);
v_openDecls_5691_ = lean_ctor_get(v_toParserModuleContext_5688_, 3);
lean_inc(v_openDecls_5691_);
lean_dec_ref(v_toParserModuleContext_5688_);
v___x_5692_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(v___y_5687_, v_options_5689_, v_currNamespace_5690_, v_openDecls_5691_, v_id_5684_);
lean_dec_ref(v_options_5689_);
lean_dec_ref(v___y_5687_);
return v___x_5692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_resolveParserName___boxed(lean_object* v_ctx_5699_, lean_object* v_id_5700_, lean_object* v_unsetExporting_5701_){
_start:
{
uint8_t v_unsetExporting_boxed_5702_; lean_object* v_res_5703_; 
v_unsetExporting_boxed_5702_ = lean_unbox(v_unsetExporting_5701_);
v_res_5703_ = l_Lean_Parser_ParserContext_resolveParserName(v_ctx_5699_, v_id_5700_, v_unsetExporting_boxed_5702_);
return v_res_5703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_resolveParserName(lean_object* v_id_5704_, lean_object* v_a_5705_, lean_object* v_a_5706_){
_start:
{
lean_object* v___x_5708_; lean_object* v_toCold_5709_; lean_object* v_env_5710_; lean_object* v_currNamespace_5711_; lean_object* v_openDecls_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; 
v___x_5708_ = lean_st_ref_get(v_a_5706_);
v_toCold_5709_ = lean_ctor_get(v_a_5705_, 0);
v_env_5710_ = lean_ctor_get(v___x_5708_, 0);
lean_inc_ref(v_env_5710_);
lean_dec(v___x_5708_);
v_currNamespace_5711_ = lean_ctor_get(v_toCold_5709_, 4);
v_openDecls_5712_ = lean_ctor_get(v_toCold_5709_, 5);
v___x_5713_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_5705_);
lean_inc(v_openDecls_5712_);
lean_inc(v_currNamespace_5711_);
v___x_5714_ = l___private_Lean_Parser_Extension_0__Lean_Parser_resolveParserNameCore(v_env_5710_, v___x_5713_, v_currNamespace_5711_, v_openDecls_5712_, v_id_5704_);
lean_dec_ref(v___x_5713_);
lean_dec_ref(v_env_5710_);
v___x_5715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5715_, 0, v___x_5714_);
return v___x_5715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_resolveParserName___boxed(lean_object* v_id_5716_, lean_object* v_a_5717_, lean_object* v_a_5718_, lean_object* v_a_5719_){
_start:
{
lean_object* v_res_5720_; 
v_res_5720_ = l_Lean_Parser_resolveParserName(v_id_5716_, v_a_5717_, v_a_5718_);
lean_dec(v_a_5718_);
lean_dec_ref(v_a_5717_);
return v_res_5720_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0(lean_object* v_x_5721_, lean_object* v_x_5722_){
_start:
{
if (!lean_is_scalar(v_x_5721_))
{
if (!lean_is_scalar(v_x_5722_))
{
lean_object* v_val_5726_; lean_object* v_val_5727_; uint8_t v___x_5728_; 
v_val_5726_ = lean_ctor_get(v_x_5721_, 0);
v_val_5727_ = lean_ctor_get(v_x_5722_, 0);
v___x_5728_ = l_Lean_Parser_instBEqError_beq(v_val_5726_, v_val_5727_);
return v___x_5728_;
}
else
{
uint8_t v___x_5725_; 
v___x_5725_ = 0;
return v___x_5725_;
}
}
else
{
if (!lean_is_scalar(v_x_5722_))
{
uint8_t v___x_5724_; 
v___x_5724_ = 0;
return v___x_5724_;
}
else
{
uint8_t v___x_5723_; 
v___x_5723_ = 1;
return v___x_5723_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0___boxed(lean_object* v_x_5729_, lean_object* v_x_5730_){
_start:
{
uint8_t v_res_5731_; lean_object* v_r_5732_; 
v_res_5731_ = l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0(v_x_5729_, v_x_5730_);
lean_dec(v_x_5730_);
lean_dec(v_x_5729_);
v_r_5732_ = lean_box(v_res_5731_);
return v_r_5732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___lam__0(uint8_t v___x_5733_, lean_object* v_ctx_5734_){
_start:
{
lean_object* v_toParserModuleContext_5735_; lean_object* v_toInputContext_5736_; lean_object* v_toCacheableParserContext_5737_; lean_object* v_tokens_5738_; lean_object* v___x_5740_; uint8_t v_isShared_5741_; uint8_t v_isSharedCheck_5763_; 
v_toParserModuleContext_5735_ = lean_ctor_get(v_ctx_5734_, 1);
v_toInputContext_5736_ = lean_ctor_get(v_ctx_5734_, 0);
v_toCacheableParserContext_5737_ = lean_ctor_get(v_ctx_5734_, 2);
v_tokens_5738_ = lean_ctor_get(v_ctx_5734_, 3);
v_isSharedCheck_5763_ = !lean_is_exclusive(v_ctx_5734_);
if (v_isSharedCheck_5763_ == 0)
{
v___x_5740_ = v_ctx_5734_;
v_isShared_5741_ = v_isSharedCheck_5763_;
goto v_resetjp_5739_;
}
else
{
lean_inc(v_tokens_5738_);
lean_inc(v_toCacheableParserContext_5737_);
lean_inc(v_toParserModuleContext_5735_);
lean_inc(v_toInputContext_5736_);
lean_dec(v_ctx_5734_);
v___x_5740_ = lean_box(0);
v_isShared_5741_ = v_isSharedCheck_5763_;
goto v_resetjp_5739_;
}
v_resetjp_5739_:
{
lean_object* v_env_5742_; lean_object* v_options_5743_; lean_object* v_currNamespace_5744_; lean_object* v_openDecls_5745_; lean_object* v___x_5747_; uint8_t v_isShared_5748_; uint8_t v_isSharedCheck_5762_; 
v_env_5742_ = lean_ctor_get(v_toParserModuleContext_5735_, 0);
v_options_5743_ = lean_ctor_get(v_toParserModuleContext_5735_, 1);
v_currNamespace_5744_ = lean_ctor_get(v_toParserModuleContext_5735_, 2);
v_openDecls_5745_ = lean_ctor_get(v_toParserModuleContext_5735_, 3);
v_isSharedCheck_5762_ = !lean_is_exclusive(v_toParserModuleContext_5735_);
if (v_isSharedCheck_5762_ == 0)
{
v___x_5747_ = v_toParserModuleContext_5735_;
v_isShared_5748_ = v_isSharedCheck_5762_;
goto v_resetjp_5746_;
}
else
{
lean_inc(v_openDecls_5745_);
lean_inc(v_currNamespace_5744_);
lean_inc(v_options_5743_);
lean_inc(v_env_5742_);
lean_dec(v_toParserModuleContext_5735_);
v___x_5747_ = lean_box(0);
v_isShared_5748_ = v_isSharedCheck_5762_;
goto v_resetjp_5746_;
}
v_resetjp_5746_:
{
lean_object* v___x_5749_; uint8_t v___y_5751_; lean_object* v___x_5759_; uint8_t v___x_5760_; 
v___x_5749_ = ((lean_object*)(l_Lean_Parser_evalInsideQuot___lam__0___closed__2));
v___x_5759_ = l_Lean_Parser_internal_parseQuotWithCurrentStage;
v___x_5760_ = l_Lean_Option_get___at___00Lean_Parser_evalInsideQuot_spec__1(v_options_5743_, v___x_5759_);
if (v___x_5760_ == 0)
{
uint8_t v___x_5761_; 
v___x_5761_ = 1;
v___y_5751_ = v___x_5761_;
goto v___jp_5750_;
}
else
{
v___y_5751_ = v___x_5733_;
goto v___jp_5750_;
}
v___jp_5750_:
{
lean_object* v___x_5752_; lean_object* v___x_5754_; 
v___x_5752_ = l_Lean_Options_set___at___00Lean_Parser_evalInsideQuot_spec__0(v_options_5743_, v___x_5749_, v___y_5751_);
if (v_isShared_5748_ == 0)
{
lean_ctor_set(v___x_5747_, 1, v___x_5752_);
v___x_5754_ = v___x_5747_;
goto v_reusejp_5753_;
}
else
{
lean_object* v_reuseFailAlloc_5758_; 
v_reuseFailAlloc_5758_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5758_, 0, v_env_5742_);
lean_ctor_set(v_reuseFailAlloc_5758_, 1, v___x_5752_);
lean_ctor_set(v_reuseFailAlloc_5758_, 2, v_currNamespace_5744_);
lean_ctor_set(v_reuseFailAlloc_5758_, 3, v_openDecls_5745_);
v___x_5754_ = v_reuseFailAlloc_5758_;
goto v_reusejp_5753_;
}
v_reusejp_5753_:
{
lean_object* v___x_5756_; 
if (v_isShared_5741_ == 0)
{
lean_ctor_set(v___x_5740_, 1, v___x_5754_);
v___x_5756_ = v___x_5740_;
goto v_reusejp_5755_;
}
else
{
lean_object* v_reuseFailAlloc_5757_; 
v_reuseFailAlloc_5757_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5757_, 0, v_toInputContext_5736_);
lean_ctor_set(v_reuseFailAlloc_5757_, 1, v___x_5754_);
lean_ctor_set(v_reuseFailAlloc_5757_, 2, v_toCacheableParserContext_5737_);
lean_ctor_set(v_reuseFailAlloc_5757_, 3, v_tokens_5738_);
v___x_5756_ = v_reuseFailAlloc_5757_;
goto v_reusejp_5755_;
}
v_reusejp_5755_:
{
return v___x_5756_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___lam__0___boxed(lean_object* v___x_5764_, lean_object* v_ctx_5765_){
_start:
{
uint8_t v___x_815__boxed_5766_; lean_object* v_res_5767_; 
v___x_815__boxed_5766_ = lean_unbox(v___x_5764_);
v_res_5767_ = l_Lean_Parser_parserOfStackFn___lam__0(v___x_815__boxed_5766_, v_ctx_5765_);
return v_res_5767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn(lean_object* v_offset_5775_, lean_object* v_ctx_5776_, lean_object* v_s_5777_){
_start:
{
lean_object* v_stxStack_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; uint8_t v___x_5782_; 
v_stxStack_5778_ = lean_ctor_get(v_s_5777_, 0);
v___x_5779_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5778_);
v___x_5780_ = lean_unsigned_to_nat(1u);
v___x_5781_ = lean_nat_add(v_offset_5775_, v___x_5780_);
v___x_5782_ = lean_nat_dec_lt(v___x_5779_, v___x_5781_);
lean_dec(v___x_5781_);
if (v___x_5782_ == 0)
{
lean_object* v___x_5783_; lean_object* v___x_5784_; lean_object* v___x_5785_; 
v___x_5783_ = lean_nat_sub(v___x_5779_, v_offset_5775_);
lean_dec(v___x_5779_);
v___x_5784_ = lean_nat_sub(v___x_5783_, v___x_5780_);
lean_dec(v___x_5783_);
v___x_5785_ = l_Lean_Parser_SyntaxStack_get_x21(v_stxStack_5778_, v___x_5784_);
lean_dec(v___x_5784_);
if (lean_obj_tag(v___x_5785_) == 3)
{
uint8_t v___x_5797_; lean_object* v___x_5798_; 
v___x_5797_ = 1;
lean_inc_ref(v___x_5785_);
lean_inc_ref(v_ctx_5776_);
v___x_5798_ = l_Lean_Parser_ParserContext_resolveParserName(v_ctx_5776_, v___x_5785_, v___x_5797_);
if (!lean_is_scalar(v___x_5798_))
{
lean_object* v_head_5808_; lean_object* v_tail_5809_; lean_object* v_iniSz_5810_; lean_object* v_s_5812_; 
v_head_5808_ = lean_ctor_get(v___x_5798_, 0);
lean_inc(v_head_5808_);
v_tail_5809_ = lean_ctor_get(v___x_5798_, 1);
lean_inc(v_tail_5809_);
lean_dec_ref_known(v___x_5798_, 2);
v_iniSz_5810_ = l_Lean_Parser_ParserState_stackSize(v_s_5777_);
switch(lean_obj_tag(v_head_5808_))
{
case 0:
{
if (!lean_is_scalar(v_tail_5809_))
{
lean_dec_ref_known(v_tail_5809_, 2);
lean_dec_ref_known(v_head_5808_, 1);
lean_dec(v_iniSz_5810_);
lean_dec_ref(v_ctx_5776_);
goto v___jp_5786_;
}
else
{
lean_object* v_cat_5822_; lean_object* v___x_5823_; 
lean_dec_ref_known(v___x_5785_, 4);
v_cat_5822_ = lean_ctor_get(v_head_5808_, 0);
lean_inc(v_cat_5822_);
lean_dec_ref_known(v_head_5808_, 1);
v___x_5823_ = l_Lean_Parser_categoryParserFn(v_cat_5822_, v_ctx_5776_, v_s_5777_);
v_s_5812_ = v___x_5823_;
goto v___jp_5811_;
}
}
case 1:
{
if (!lean_is_scalar(v_tail_5809_))
{
lean_dec_ref_known(v_tail_5809_, 2);
lean_dec_ref_known(v_head_5808_, 1);
lean_dec(v_iniSz_5810_);
lean_dec_ref(v_ctx_5776_);
goto v___jp_5786_;
}
else
{
lean_object* v_decl_5824_; lean_object* v___x_5825_; lean_object* v___f_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; 
lean_dec_ref_known(v___x_5785_, 4);
v_decl_5824_ = lean_ctor_get(v_head_5808_, 0);
lean_inc(v_decl_5824_);
lean_dec_ref_known(v_head_5808_, 1);
v___x_5825_ = lean_box(v___x_5782_);
v___f_5826_ = lean_alloc_closure((void*)(l_Lean_Parser_parserOfStackFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5826_, 0, v___x_5825_);
v___x_5827_ = lean_box(0);
v___x_5828_ = lean_alloc_closure((void*)(l_Lean_Parser_evalParserConst), 4, 2);
lean_closure_set(v___x_5828_, 0, v_decl_5824_);
lean_closure_set(v___x_5828_, 1, v___x_5827_);
v___x_5829_ = l_Lean_Parser_adaptUncacheableContextFn(v___f_5826_, v___x_5828_, v_ctx_5776_, v_s_5777_);
v_s_5812_ = v___x_5829_;
goto v___jp_5811_;
}
}
case 2:
{
if (!lean_is_scalar(v_tail_5809_))
{
lean_dec_ref_known(v_tail_5809_, 2);
lean_dec_ref_known(v_head_5808_, 1);
lean_dec(v_iniSz_5810_);
lean_dec_ref(v_ctx_5776_);
goto v___jp_5786_;
}
else
{
lean_object* v_p_5830_; 
v_p_5830_ = lean_ctor_get(v_head_5808_, 0);
lean_inc_ref(v_p_5830_);
lean_dec_ref_known(v_head_5808_, 1);
if (lean_ptr_tag(v_p_5830_) == 0)
{
lean_object* v_p_5831_; lean_object* v_fn_5832_; lean_object* v___x_5833_; 
lean_dec_ref_known(v___x_5785_, 4);
v_p_5831_ = lean_ctor_get(v_p_5830_, 0);
lean_inc(v_p_5831_);
lean_dec_ref_known(v_p_5830_, 1);
v_fn_5832_ = lean_ctor_get(v_p_5831_, 1);
lean_inc_ref(v_fn_5832_);
lean_dec(v_p_5831_);
v___x_5833_ = lean_apply_2(v_fn_5832_, v_ctx_5776_, v_s_5777_);
v_s_5812_ = v___x_5833_;
goto v___jp_5811_;
}
else
{
lean_object* v___x_5834_; lean_object* v___x_5835_; lean_object* v___x_5836_; lean_object* v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5839_; lean_object* v___x_5840_; lean_object* v___x_5841_; lean_object* v___x_5842_; lean_object* v___x_5843_; lean_object* v___x_5844_; 
lean_dec_ref(v_p_5830_);
lean_dec(v_iniSz_5810_);
lean_dec_ref(v_ctx_5776_);
v___x_5834_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__3));
v___x_5835_ = lean_box(0);
v___x_5836_ = l_Lean_Syntax_formatStx(v___x_5785_, v___x_5835_, v___x_5782_);
v___x_5837_ = l_Std_Format_defWidth;
v___x_5838_ = lean_unsigned_to_nat(0u);
v___x_5839_ = l_Std_Format_pretty(v___x_5836_, v___x_5837_, v___x_5838_, v___x_5838_);
v___x_5840_ = lean_string_append(v___x_5834_, v___x_5839_);
lean_dec_ref(v___x_5839_);
v___x_5841_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__4));
v___x_5842_ = lean_string_append(v___x_5840_, v___x_5841_);
v___x_5843_ = lean_box(0);
v___x_5844_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5777_, v___x_5842_, v___x_5843_, v___x_5797_);
return v___x_5844_;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_5811_:
{
lean_object* v_errorMsg_5813_; lean_object* v___x_5814_; uint8_t v___x_5815_; 
v_errorMsg_5813_ = lean_ctor_get(v_s_5812_, 4);
v___x_5814_ = lean_box(0);
v___x_5815_ = l_instBEqOption_beq___at___00Lean_Parser_parserOfStackFn_spec__0(v_errorMsg_5813_, v___x_5814_);
if (v___x_5815_ == 0)
{
lean_dec(v_iniSz_5810_);
return v_s_5812_;
}
else
{
lean_object* v___x_5816_; lean_object* v___x_5817_; uint8_t v___x_5818_; 
v___x_5816_ = l_Lean_Parser_ParserState_stackSize(v_s_5812_);
v___x_5817_ = lean_nat_add(v_iniSz_5810_, v___x_5780_);
lean_dec(v_iniSz_5810_);
v___x_5818_ = lean_nat_dec_eq(v___x_5816_, v___x_5817_);
lean_dec(v___x_5817_);
lean_dec(v___x_5816_);
if (v___x_5818_ == 0)
{
lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; 
v___x_5819_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__2));
v___x_5820_ = lean_box(0);
v___x_5821_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5812_, v___x_5819_, v___x_5820_, v___x_5815_);
return v___x_5821_;
}
else
{
return v_s_5812_;
}
}
}
}
else
{
lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; lean_object* v___x_5807_; 
lean_dec_ref(v_ctx_5776_);
v___x_5799_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__1));
v___x_5800_ = lean_box(0);
v___x_5801_ = l_Lean_Syntax_formatStx(v___x_5785_, v___x_5800_, v___x_5782_);
v___x_5802_ = l_Std_Format_defWidth;
v___x_5803_ = lean_unsigned_to_nat(0u);
v___x_5804_ = l_Std_Format_pretty(v___x_5801_, v___x_5802_, v___x_5803_, v___x_5803_);
v___x_5805_ = lean_string_append(v___x_5799_, v___x_5804_);
lean_dec_ref(v___x_5804_);
v___x_5806_ = lean_box(0);
v___x_5807_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5777_, v___x_5805_, v___x_5806_, v___x_5797_);
return v___x_5807_;
}
}
else
{
lean_object* v___x_5845_; lean_object* v___x_5846_; uint8_t v___x_5847_; lean_object* v___x_5848_; 
lean_dec(v___x_5785_);
lean_dec_ref(v_ctx_5776_);
v___x_5845_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__5));
v___x_5846_ = lean_box(0);
v___x_5847_ = 1;
v___x_5848_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5777_, v___x_5845_, v___x_5846_, v___x_5847_);
return v___x_5848_;
}
v___jp_5786_:
{
lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5794_; uint8_t v___x_5795_; lean_object* v___x_5796_; 
v___x_5787_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__0));
v___x_5788_ = lean_box(0);
v___x_5789_ = l_Lean_Syntax_formatStx(v___x_5785_, v___x_5788_, v___x_5782_);
v___x_5790_ = l_Std_Format_defWidth;
v___x_5791_ = lean_unsigned_to_nat(0u);
v___x_5792_ = l_Std_Format_pretty(v___x_5789_, v___x_5790_, v___x_5791_, v___x_5791_);
v___x_5793_ = lean_string_append(v___x_5787_, v___x_5792_);
lean_dec_ref(v___x_5792_);
v___x_5794_ = lean_box(0);
v___x_5795_ = 1;
v___x_5796_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5777_, v___x_5793_, v___x_5794_, v___x_5795_);
return v___x_5796_;
}
}
else
{
lean_object* v___x_5849_; lean_object* v___x_5850_; lean_object* v___x_5851_; 
lean_dec(v___x_5779_);
lean_dec_ref(v_ctx_5776_);
v___x_5849_ = ((lean_object*)(l_Lean_Parser_parserOfStackFn___closed__6));
v___x_5850_ = lean_box(0);
v___x_5851_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5777_, v___x_5849_, v___x_5850_, v___x_5782_);
return v___x_5851_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStackFn___boxed(lean_object* v_offset_5852_, lean_object* v_ctx_5853_, lean_object* v_s_5854_){
_start:
{
lean_object* v_res_5855_; 
v_res_5855_ = l_Lean_Parser_parserOfStackFn(v_offset_5852_, v_ctx_5853_, v_s_5854_);
lean_dec(v_offset_5852_);
return v_res_5855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__0(lean_object* v_prec_5856_, lean_object* v_x_5857_){
_start:
{
lean_object* v_quotDepth_5858_; uint8_t v_suppressInsideQuot_5859_; lean_object* v_savedPos_x3f_5860_; lean_object* v_forbiddenTks_5861_; lean_object* v___x_5863_; uint8_t v_isShared_5864_; uint8_t v_isSharedCheck_5868_; 
v_quotDepth_5858_ = lean_ctor_get(v_x_5857_, 1);
v_suppressInsideQuot_5859_ = lean_ctor_get_uint8(v_x_5857_, sizeof(void*)*4);
v_savedPos_x3f_5860_ = lean_ctor_get(v_x_5857_, 2);
v_forbiddenTks_5861_ = lean_ctor_get(v_x_5857_, 3);
v_isSharedCheck_5868_ = !lean_is_exclusive(v_x_5857_);
if (v_isSharedCheck_5868_ == 0)
{
lean_object* v_unused_5869_; 
v_unused_5869_ = lean_ctor_get(v_x_5857_, 0);
lean_dec(v_unused_5869_);
v___x_5863_ = v_x_5857_;
v_isShared_5864_ = v_isSharedCheck_5868_;
goto v_resetjp_5862_;
}
else
{
lean_inc(v_forbiddenTks_5861_);
lean_inc(v_savedPos_x3f_5860_);
lean_inc(v_quotDepth_5858_);
lean_dec(v_x_5857_);
v___x_5863_ = lean_box(0);
v_isShared_5864_ = v_isSharedCheck_5868_;
goto v_resetjp_5862_;
}
v_resetjp_5862_:
{
lean_object* v___x_5866_; 
if (v_isShared_5864_ == 0)
{
lean_ctor_set(v___x_5863_, 0, v_prec_5856_);
v___x_5866_ = v___x_5863_;
goto v_reusejp_5865_;
}
else
{
lean_object* v_reuseFailAlloc_5867_; 
v_reuseFailAlloc_5867_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_5867_, 0, v_prec_5856_);
lean_ctor_set(v_reuseFailAlloc_5867_, 1, v_quotDepth_5858_);
lean_ctor_set(v_reuseFailAlloc_5867_, 2, v_savedPos_x3f_5860_);
lean_ctor_set(v_reuseFailAlloc_5867_, 3, v_forbiddenTks_5861_);
lean_ctor_set_uint8(v_reuseFailAlloc_5867_, sizeof(void*)*4, v_suppressInsideQuot_5859_);
v___x_5866_ = v_reuseFailAlloc_5867_;
goto v_reusejp_5865_;
}
v_reusejp_5865_:
{
return v___x_5866_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__1(lean_object* v___y_5870_){
_start:
{
lean_inc(v___y_5870_);
return v___y_5870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__1___boxed(lean_object* v___y_5871_){
_start:
{
lean_object* v_res_5872_; 
v_res_5872_ = l_Lean_Parser_parserOfStack___lam__1(v___y_5871_);
lean_dec(v___y_5871_);
return v_res_5872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__2(lean_object* v___y_5873_){
_start:
{
lean_inc_ref(v___y_5873_);
return v___y_5873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack___lam__2___boxed(lean_object* v___y_5874_){
_start:
{
lean_object* v_res_5875_; 
v_res_5875_ = l_Lean_Parser_parserOfStack___lam__2(v___y_5874_);
lean_dec_ref(v___y_5874_);
return v_res_5875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parserOfStack(lean_object* v_offset_5882_, lean_object* v_prec_5883_){
_start:
{
lean_object* v___f_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; 
v___f_5884_ = lean_alloc_closure((void*)(l_Lean_Parser_parserOfStack___lam__0), 2, 1);
lean_closure_set(v___f_5884_, 0, v_prec_5883_);
v___x_5885_ = ((lean_object*)(l_Lean_Parser_parserOfStack___closed__2));
v___x_5886_ = lean_alloc_closure((void*)(l_Lean_Parser_parserOfStackFn___boxed), 3, 1);
lean_closure_set(v___x_5886_, 0, v_offset_5882_);
v___x_5887_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptCacheableContextFn), 4, 2);
lean_closure_set(v___x_5887_, 0, v___f_5884_);
lean_closure_set(v___x_5887_, 1, v___x_5886_);
v___x_5888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5888_, 0, v___x_5885_);
lean_ctor_set(v___x_5888_, 1, v___x_5887_);
return v___x_5888_;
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
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3332318574____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_builtinTokenTable = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_builtinTokenTable);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_848551512____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_builtinSyntaxNodeKindSetRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_builtinSyntaxNodeKindSetRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4234069478____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3941088830____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_builtinParserCategoriesRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_builtinParserCategoriesRef);
lean_dec_ref(res);
l_Lean_Parser_ParserExtension_instInhabitedState_default = _init_l_Lean_Parser_ParserExtension_instInhabitedState_default();
lean_mark_persistent(l_Lean_Parser_ParserExtension_instInhabitedState_default);
l_Lean_Parser_ParserExtension_instInhabitedState = _init_l_Lean_Parser_ParserExtension_instInhabitedState();
lean_mark_persistent(l_Lean_Parser_ParserExtension_instInhabitedState);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1840072248____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserAliasesRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserAliasesRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1409780179____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserAlias2kindRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserAlias2kindRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1856488369____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserAliases2infoRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserAliases2infoRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_917526378____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserAttributeHooks = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserAttributeHooks);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_parserExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_parserExtension);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_4243742150____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_internal_parseQuotWithCurrentStage = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_internal_parseQuotWithCurrentStage);
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_767730617____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_346849000____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3431364690____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_2342493449____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_3226070615____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Extension_0__Lean_Parser_initFn_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2_();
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
