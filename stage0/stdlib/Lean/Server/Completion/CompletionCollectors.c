// Lean compiler output
// Module: Lean.Server.Completion.CompletionCollectors
// Imports: public import Lean.Data.FuzzyMatching public import Lean.Elab.Tactic.Doc public import Lean.Server.Completion.CompletionResolution public import Lean.Server.Completion.EligibleHeaderDecls public import Lean.Server.RequestCancellation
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
uint8_t l_Lean_String_charactersIn(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t l_Lean_Name_hasSingleComponent(lean_object*);
uint8_t l_Lean_Name_isSuffixOf(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Server_Completion_allowCompletion(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_getString_x21(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Server_Completion_getCompletionKindForDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_getCompletionTagsForDecl___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_Server_Completion_unfoldDefinitionGuarded_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
lean_object* l_Lean_getStructureFieldsFlattened(lean_object*, lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Server_RequestCancellation_requestCancelled;
uint8_t l_Lean_Name_isInternal(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Subarray_drop___redArg(lean_object*, lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_Zipper_prependNode___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
extern lean_object* l_Lean_errorExplanationExt;
lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_utf8PosToLspPos(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object*, uint8_t, uint8_t);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Lean_getOptionDecls();
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_DataValue_str(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Server_Completion_getDotCompletionTypeNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofArray___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfCoreUnfoldingAnnotations(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_getAliasState(lean_object*);
uint8_t l_Lean_Server_RequestCancellationToken_wasCancelledByCancelRequest(lean_object*);
uint8_t l_Lean_Meta_allowCompletion(lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_getCompletionKindForDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_getCompletionTagsForDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_getEligibleHeaderDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_constants(lean_object*);
lean_object* l_Lean_Parser_getTokenTable(lean_object*);
lean_object* l_Lean_Data_Trie_findPrefix___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getNamespaces(lean_object*);
uint8_t l_Lean_Name_isAtomic(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_ErrorExplanation_summaryWithSeverity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Server_Completion_getDotIdCompletionTypeNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Array_takeWhile___redArg(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Name_iter(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_lift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadEnvOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_forEligibleDeclsM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Doc_allTacticDocs(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_LocalContext_empty;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "keyword"};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__0_value)}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(13) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "namespace"};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__0_value)}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0_value;
static lean_once_cell_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__2(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Lean.Server.Completion.CompletionCollectors"};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__0_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 90, .m_capacity = 90, .m_length = 89, .m_data = "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.truncate.go"};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__1_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_idCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_idCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "field"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Completion_fieldIdCompletion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Server_Completion_fieldIdCompletion___closed__0 = (const lean_object*)&l_Lean_Server_Completion_fieldIdCompletion___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Completion_optionCompletion___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Server_Completion_optionCompletion___lam__0___closed__0 = (const lean_object*)&l_Lean_Server_Completion_optionCompletion___lam__0___closed__0_value;
static const lean_string_object l_Lean_Server_Completion_optionCompletion___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "), "};
static const lean_object* l_Lean_Server_Completion_optionCompletion___lam__0___closed__1 = (const lean_object*)&l_Lean_Server_Completion_optionCompletion___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Server_Completion_optionCompletion___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(9) << 1) | 1))}};
static const lean_object* l_Lean_Server_Completion_optionCompletion___lam__0___closed__2 = (const lean_object*)&l_Lean_Server_Completion_optionCompletion___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_Completion_optionCompletion___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Completion_optionCompletion___closed__0;
static lean_once_cell_t l_Lean_Server_Completion_optionCompletion___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Completion_optionCompletion___closed__1;
static lean_once_cell_t l_Lean_Server_Completion_optionCompletion___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Completion_optionCompletion___closed__2;
static lean_once_cell_t l_Lean_Server_Completion_optionCompletion___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Completion_optionCompletion___closed__3;
static lean_once_cell_t l_Lean_Server_Completion_optionCompletion___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Completion_optionCompletion___closed__4;
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "error name"};
static const lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__0 = (const lean_object*)&l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__1 = (const lean_object*)&l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__1_value;
static const lean_array_object l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__2 = (const lean_object*)&l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__2_value)}};
static const lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__3 = (const lean_object*)&l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0___redArg(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_Completion_endSectionCompletion___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Completion_endSectionCompletion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Completion_endSectionCompletion___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Completion_endSectionCompletion___closed__0 = (const lean_object*)&l_Lean_Server_Completion_endSectionCompletion___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(lean_object* v_item_3_, lean_object* v_id_x3f_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v_uri_8_; lean_object* v_pos_9_; lean_object* v_completionInfoPos_10_; lean_object* v_label_11_; lean_object* v_detail_x3f_12_; lean_object* v_documentation_x3f_13_; lean_object* v_kind_x3f_14_; lean_object* v_textEdit_x3f_15_; lean_object* v_sortText_x3f_16_; lean_object* v_tags_x3f_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_32_; 
v_uri_8_ = lean_ctor_get(v_a_5_, 0);
v_pos_9_ = lean_ctor_get(v_a_5_, 1);
v_completionInfoPos_10_ = lean_ctor_get(v_a_5_, 2);
v_label_11_ = lean_ctor_get(v_item_3_, 0);
v_detail_x3f_12_ = lean_ctor_get(v_item_3_, 1);
v_documentation_x3f_13_ = lean_ctor_get(v_item_3_, 2);
v_kind_x3f_14_ = lean_ctor_get(v_item_3_, 3);
v_textEdit_x3f_15_ = lean_ctor_get(v_item_3_, 4);
v_sortText_x3f_16_ = lean_ctor_get(v_item_3_, 5);
v_tags_x3f_17_ = lean_ctor_get(v_item_3_, 7);
v_isSharedCheck_32_ = !lean_is_exclusive(v_item_3_);
if (v_isSharedCheck_32_ == 0)
{
lean_object* v_unused_33_; 
v_unused_33_ = lean_ctor_get(v_item_3_, 6);
lean_dec(v_unused_33_);
v___x_19_ = v_item_3_;
v_isShared_20_ = v_isSharedCheck_32_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_tags_x3f_17_);
lean_inc(v_sortText_x3f_16_);
lean_inc(v_textEdit_x3f_15_);
lean_inc(v_kind_x3f_14_);
lean_inc(v_documentation_x3f_13_);
lean_inc(v_detail_x3f_12_);
lean_inc(v_label_11_);
lean_dec(v_item_3_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_32_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_25_; 
lean_inc(v_completionInfoPos_10_);
v___x_21_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_21_, 0, v_completionInfoPos_10_);
lean_inc_ref(v_pos_9_);
lean_inc_ref(v_uri_8_);
v___x_22_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_22_, 0, v_uri_8_);
lean_ctor_set(v___x_22_, 1, v_pos_9_);
lean_ctor_set(v___x_22_, 2, v___x_21_);
lean_ctor_set(v___x_22_, 3, v_id_x3f_4_);
v___x_23_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_23_, 0, v___x_22_);
if (v_isShared_20_ == 0)
{
lean_ctor_set(v___x_19_, 6, v___x_23_);
v___x_25_ = v___x_19_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_31_; 
v_reuseFailAlloc_31_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_31_, 0, v_label_11_);
lean_ctor_set(v_reuseFailAlloc_31_, 1, v_detail_x3f_12_);
lean_ctor_set(v_reuseFailAlloc_31_, 2, v_documentation_x3f_13_);
lean_ctor_set(v_reuseFailAlloc_31_, 3, v_kind_x3f_14_);
lean_ctor_set(v_reuseFailAlloc_31_, 4, v_textEdit_x3f_15_);
lean_ctor_set(v_reuseFailAlloc_31_, 5, v_sortText_x3f_16_);
lean_ctor_set(v_reuseFailAlloc_31_, 6, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_31_, 7, v_tags_x3f_17_);
v___x_25_ = v_reuseFailAlloc_31_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_26_ = lean_st_ref_take(v_a_6_);
v___x_27_ = lean_array_push(v___x_26_, v___x_25_);
v___x_28_ = lean_st_ref_put(v_a_6_, v___x_27_);
v___x_29_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_30_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___boxed(lean_object* v_item_34_, lean_object* v_id_x3f_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_34_, v_id_x3f_35_, v_a_36_, v_a_37_);
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem(lean_object* v_item_40_, lean_object* v_id_x3f_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_40_, v_id_x3f_41_, v_a_42_, v_a_43_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___boxed(lean_object* v_item_51_, lean_object* v_id_x3f_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem(v_item_51_, v_id_x3f_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(lean_object* v_label_62_, lean_object* v_id_63_, uint8_t v_kind_64_, lean_object* v_tags_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
uint8_t v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v_item_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_69_ = 1;
v___x_70_ = l_Lean_Name_toString(v_label_62_, v___x_69_);
v___x_71_ = lean_box(0);
v___x_72_ = lean_box(v_kind_64_);
v___x_73_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
v___x_74_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_74_, 0, v_tags_65_);
v_item_75_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_item_75_, 0, v___x_70_);
lean_ctor_set(v_item_75_, 1, v___x_71_);
lean_ctor_set(v_item_75_, 2, v___x_71_);
lean_ctor_set(v_item_75_, 3, v___x_73_);
lean_ctor_set(v_item_75_, 4, v___x_71_);
lean_ctor_set(v_item_75_, 5, v___x_71_);
lean_ctor_set(v_item_75_, 6, v___x_71_);
lean_ctor_set(v_item_75_, 7, v___x_74_);
v___x_76_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_76_, 0, v_id_63_);
v___x_77_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_75_, v___x_76_, v_a_66_, v_a_67_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg___boxed(lean_object* v_label_78_, lean_object* v_id_79_, lean_object* v_kind_80_, lean_object* v_tags_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
uint8_t v_kind_boxed_85_; lean_object* v_res_86_; 
v_kind_boxed_85_ = lean_unbox(v_kind_80_);
v_res_86_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_label_78_, v_id_79_, v_kind_boxed_85_, v_tags_81_, v_a_82_, v_a_83_);
lean_dec(v_a_83_);
lean_dec_ref(v_a_82_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem(lean_object* v_label_87_, lean_object* v_id_88_, uint8_t v_kind_89_, lean_object* v_tags_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v___x_99_; 
v___x_99_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_label_87_, v_id_88_, v_kind_89_, v_tags_90_, v_a_91_, v_a_92_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___boxed(lean_object* v_label_100_, lean_object* v_id_101_, lean_object* v_kind_102_, lean_object* v_tags_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_){
_start:
{
uint8_t v_kind_boxed_112_; lean_object* v_res_113_; 
v_kind_boxed_112_ = lean_unbox(v_kind_102_);
v_res_113_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem(v_label_100_, v_id_101_, v_kind_boxed_112_, v_tags_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_);
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec_ref(v_a_106_);
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(lean_object* v_label_114_, lean_object* v_declName_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v___x_123_; lean_object* v_env_124_; uint8_t v___x_125_; lean_object* v___x_126_; 
v___x_123_ = lean_st_ref_get(v_a_121_);
v_env_124_ = lean_ctor_get(v___x_123_, 0);
lean_inc_ref(v_env_124_);
lean_dec(v___x_123_);
v___x_125_ = 0;
lean_inc(v_declName_115_);
v___x_126_ = l_Lean_Environment_find_x3f(v_env_124_, v_declName_115_, v___x_125_);
if (lean_obj_tag(v___x_126_) == 0)
{
lean_object* v___x_127_; lean_object* v___x_128_; 
lean_dec(v_declName_115_);
lean_dec(v_label_114_);
v___x_127_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
return v___x_128_;
}
else
{
lean_object* v_val_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_158_; 
v_val_129_ = lean_ctor_get(v___x_126_, 0);
v_isSharedCheck_158_ = !lean_is_exclusive(v___x_126_);
if (v_isSharedCheck_158_ == 0)
{
v___x_131_ = v___x_126_;
v_isShared_132_ = v_isSharedCheck_158_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_val_129_);
lean_dec(v___x_126_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_158_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_133_; 
v___x_133_ = l_Lean_Server_Completion_getCompletionKindForDecl(v_val_129_, v_a_118_, v_a_119_, v_a_120_, v_a_121_);
lean_dec(v_val_129_);
if (lean_obj_tag(v___x_133_) == 0)
{
lean_object* v_a_134_; lean_object* v___x_135_; 
v_a_134_ = lean_ctor_get(v___x_133_, 0);
lean_inc(v_a_134_);
lean_dec_ref_known(v___x_133_, 1);
lean_inc(v_declName_115_);
v___x_135_ = l_Lean_Server_Completion_getCompletionTagsForDecl___redArg(v_declName_115_, v_a_121_);
if (lean_obj_tag(v___x_135_) == 0)
{
lean_object* v_a_136_; lean_object* v___x_138_; 
v_a_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_136_);
lean_dec_ref_known(v___x_135_, 1);
if (v_isShared_132_ == 0)
{
lean_ctor_set_tag(v___x_131_, 0);
lean_ctor_set(v___x_131_, 0, v_declName_115_);
v___x_138_ = v___x_131_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v_declName_115_);
v___x_138_ = v_reuseFailAlloc_141_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
uint8_t v___x_139_; lean_object* v___x_140_; 
v___x_139_ = lean_unbox(v_a_134_);
lean_dec(v_a_134_);
v___x_140_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_label_114_, v___x_138_, v___x_139_, v_a_136_, v_a_116_, v_a_117_);
return v___x_140_;
}
}
else
{
lean_object* v_a_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_149_; 
lean_dec(v_a_134_);
lean_del_object(v___x_131_);
lean_dec(v_declName_115_);
lean_dec(v_label_114_);
v_a_142_ = lean_ctor_get(v___x_135_, 0);
v_isSharedCheck_149_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_149_ == 0)
{
v___x_144_ = v___x_135_;
v_isShared_145_ = v_isSharedCheck_149_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_a_142_);
lean_dec(v___x_135_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_149_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_147_; 
if (v_isShared_145_ == 0)
{
v___x_147_ = v___x_144_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v_a_142_);
v___x_147_ = v_reuseFailAlloc_148_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
return v___x_147_;
}
}
}
}
else
{
lean_object* v_a_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_157_; 
lean_del_object(v___x_131_);
lean_dec(v_declName_115_);
lean_dec(v_label_114_);
v_a_150_ = lean_ctor_get(v___x_133_, 0);
v_isSharedCheck_157_ = !lean_is_exclusive(v___x_133_);
if (v_isSharedCheck_157_ == 0)
{
v___x_152_ = v___x_133_;
v_isShared_153_ = v_isSharedCheck_157_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_a_150_);
lean_dec(v___x_133_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_157_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___x_155_; 
if (v_isShared_153_ == 0)
{
v___x_155_ = v___x_152_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_a_150_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg___boxed(lean_object* v_label_159_, lean_object* v_declName_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v_label_159_, v_declName_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl(lean_object* v_label_169_, lean_object* v_declName_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v_label_169_, v_declName_170_, v_a_171_, v_a_172_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___boxed(lean_object* v_label_180_, lean_object* v_declName_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl(v_label_180_, v_declName_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
lean_dec(v_a_188_);
lean_dec_ref(v_a_187_);
lean_dec(v_a_186_);
lean_dec_ref(v_a_185_);
lean_dec_ref(v_a_184_);
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(lean_object* v_keyword_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v_item_204_; lean_object* v___x_205_; 
v___x_201_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__1));
v___x_202_ = lean_box(0);
v___x_203_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2));
v_item_204_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_item_204_, 0, v_keyword_197_);
lean_ctor_set(v_item_204_, 1, v___x_201_);
lean_ctor_set(v_item_204_, 2, v___x_202_);
lean_ctor_set(v_item_204_, 3, v___x_203_);
lean_ctor_set(v_item_204_, 4, v___x_202_);
lean_ctor_set(v_item_204_, 5, v___x_202_);
lean_ctor_set(v_item_204_, 6, v___x_202_);
lean_ctor_set(v_item_204_, 7, v___x_202_);
v___x_205_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_204_, v___x_202_, v_a_198_, v_a_199_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___boxed(lean_object* v_keyword_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(v_keyword_206_, v_a_207_, v_a_208_);
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem(lean_object* v_keyword_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(v_keyword_211_, v_a_212_, v_a_213_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___boxed(lean_object* v_keyword_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem(v_keyword_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_);
lean_dec(v_a_228_);
lean_dec_ref(v_a_227_);
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec_ref(v_a_224_);
lean_dec(v_a_223_);
lean_dec_ref(v_a_222_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(lean_object* v_ns_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
uint8_t v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v_item_246_; lean_object* v___x_247_; 
v___x_241_ = 1;
v___x_242_ = l_Lean_Name_toString(v_ns_237_, v___x_241_);
v___x_243_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__1));
v___x_244_ = lean_box(0);
v___x_245_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2));
v_item_246_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_item_246_, 0, v___x_242_);
lean_ctor_set(v_item_246_, 1, v___x_243_);
lean_ctor_set(v_item_246_, 2, v___x_244_);
lean_ctor_set(v_item_246_, 3, v___x_245_);
lean_ctor_set(v_item_246_, 4, v___x_244_);
lean_ctor_set(v_item_246_, 5, v___x_244_);
lean_ctor_set(v_item_246_, 6, v___x_244_);
lean_ctor_set(v_item_246_, 7, v___x_244_);
v___x_247_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_246_, v___x_244_, v_a_238_, v_a_239_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___boxed(lean_object* v_ns_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(v_ns_248_, v_a_249_, v_a_250_);
lean_dec(v_a_250_);
lean_dec_ref(v_a_249_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem(lean_object* v_ns_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(v_ns_253_, v_a_254_, v_a_255_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___boxed(lean_object* v_ns_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem(v_ns_263_, v_a_264_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_);
lean_dec(v_a_270_);
lean_dec_ref(v_a_269_);
lean_dec(v_a_268_);
lean_dec_ref(v_a_267_);
lean_dec_ref(v_a_266_);
lean_dec(v_a_265_);
lean_dec_ref(v_a_264_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0(lean_object* v___x_273_, lean_object* v_x_274_, lean_object* v___x_275_, lean_object* v_a_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_st_mk_ref(v___x_273_);
lean_inc_ref(v_a_276_);
lean_inc(v___x_282_);
v___x_283_ = lean_apply_8(v_x_274_, v___x_275_, v___x_282_, v_a_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, lean_box(0));
if (lean_obj_tag(v___x_283_) == 0)
{
lean_object* v_a_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_312_; 
v_a_284_ = lean_ctor_get(v___x_283_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v___x_283_);
if (v_isSharedCheck_312_ == 0)
{
v___x_286_ = v___x_283_;
v_isShared_287_ = v_isSharedCheck_312_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_a_284_);
lean_dec(v___x_283_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_312_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
if (lean_obj_tag(v_a_284_) == 0)
{
lean_object* v_a_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_298_; 
lean_dec(v___x_282_);
v_a_288_ = lean_ctor_get(v_a_284_, 0);
v_isSharedCheck_298_ = !lean_is_exclusive(v_a_284_);
if (v_isSharedCheck_298_ == 0)
{
v___x_290_ = v_a_284_;
v_isShared_291_ = v_isSharedCheck_298_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_a_288_);
lean_dec(v_a_284_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_298_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_293_; 
if (v_isShared_291_ == 0)
{
v___x_293_ = v___x_290_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_a_288_);
v___x_293_ = v_reuseFailAlloc_297_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
lean_object* v___x_295_; 
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 0, v___x_293_);
v___x_295_ = v___x_286_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_293_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
}
else
{
lean_object* v_a_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_311_; 
v_a_299_ = lean_ctor_get(v_a_284_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v_a_284_);
if (v_isSharedCheck_311_ == 0)
{
v___x_301_ = v_a_284_;
v_isShared_302_ = v_isSharedCheck_311_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_a_299_);
lean_dec(v_a_284_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_311_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_306_; 
v___x_303_ = lean_st_ref_get(v___x_282_);
lean_dec(v___x_282_);
v___x_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_304_, 0, v_a_299_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 0, v___x_304_);
v___x_306_ = v___x_301_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_304_);
v___x_306_ = v_reuseFailAlloc_310_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
lean_object* v___x_308_; 
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 0, v___x_306_);
v___x_308_ = v___x_286_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_306_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
}
}
else
{
lean_object* v_a_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_320_; 
lean_dec(v___x_282_);
v_a_313_ = lean_ctor_get(v___x_283_, 0);
v_isSharedCheck_320_ = !lean_is_exclusive(v___x_283_);
if (v_isSharedCheck_320_ == 0)
{
v___x_315_ = v___x_283_;
v_isShared_316_ = v_isSharedCheck_320_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_a_313_);
lean_dec(v___x_283_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_320_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_318_; 
if (v_isShared_316_ == 0)
{
v___x_318_ = v___x_315_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v_a_313_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0___boxed(lean_object* v___x_321_, lean_object* v_x_322_, lean_object* v___x_323_, lean_object* v_a_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0(v___x_321_, v_x_322_, v___x_323_, v_a_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_);
lean_dec_ref(v_a_324_);
return v_res_330_;
}
}
static lean_object* _init_l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = l_Lean_Server_RequestCancellation_requestCancelled;
v___x_334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(lean_object* v_uri_335_, lean_object* v_pos_336_, lean_object* v_completionInfoPos_337_, lean_object* v_ctx_338_, lean_object* v_lctx_339_, lean_object* v_x_340_, lean_object* v_a_341_){
_start:
{
lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___f_345_; lean_object* v___x_346_; 
v___x_343_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_343_, 0, v_uri_335_);
lean_ctor_set(v___x_343_, 1, v_pos_336_);
lean_ctor_set(v___x_343_, 2, v_completionInfoPos_337_);
v___x_344_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0));
lean_inc_ref(v_a_341_);
v___f_345_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0___boxed), 9, 4);
lean_closure_set(v___f_345_, 0, v___x_344_);
lean_closure_set(v___f_345_, 1, v_x_340_);
lean_closure_set(v___f_345_, 2, v___x_343_);
lean_closure_set(v___f_345_, 3, v_a_341_);
v___x_346_ = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_338_, v_lctx_339_, v___f_345_);
if (lean_obj_tag(v___x_346_) == 0)
{
lean_object* v_a_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_367_; 
v_a_347_ = lean_ctor_get(v___x_346_, 0);
v_isSharedCheck_367_ = !lean_is_exclusive(v___x_346_);
if (v_isSharedCheck_367_ == 0)
{
v___x_349_ = v___x_346_;
v_isShared_350_ = v_isSharedCheck_367_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_a_347_);
lean_dec(v___x_346_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_367_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
if (lean_obj_tag(v_a_347_) == 0)
{
lean_object* v___x_351_; lean_object* v___x_353_; 
lean_dec_ref_known(v_a_347_, 1);
v___x_351_ = lean_obj_once(&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1, &l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1_once, _init_l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1);
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 0, v___x_351_);
v___x_353_ = v___x_349_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_351_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
else
{
lean_object* v_a_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_366_; 
v_a_355_ = lean_ctor_get(v_a_347_, 0);
v_isSharedCheck_366_ = !lean_is_exclusive(v_a_347_);
if (v_isSharedCheck_366_ == 0)
{
v___x_357_ = v_a_347_;
v_isShared_358_ = v_isSharedCheck_366_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_a_355_);
lean_dec(v_a_347_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_366_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v_snd_359_; lean_object* v___x_361_; 
v_snd_359_ = lean_ctor_get(v_a_355_, 1);
lean_inc(v_snd_359_);
lean_dec(v_a_355_);
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 0, v_snd_359_);
v___x_361_ = v___x_357_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v_snd_359_);
v___x_361_ = v_reuseFailAlloc_365_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
lean_object* v___x_363_; 
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 0, v___x_361_);
v___x_363_ = v___x_349_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_361_);
v___x_363_ = v_reuseFailAlloc_364_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
return v___x_363_;
}
}
}
}
}
}
else
{
lean_object* v_a_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_375_; 
v_a_368_ = lean_ctor_get(v___x_346_, 0);
v_isSharedCheck_375_ = !lean_is_exclusive(v___x_346_);
if (v_isSharedCheck_375_ == 0)
{
v___x_370_ = v___x_346_;
v_isShared_371_ = v_isSharedCheck_375_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_a_368_);
lean_dec(v___x_346_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_375_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___x_373_; 
if (v_isShared_371_ == 0)
{
v___x_373_ = v___x_370_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_a_368_);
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
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___boxed(lean_object* v_uri_376_, lean_object* v_pos_377_, lean_object* v_completionInfoPos_378_, lean_object* v_ctx_379_, lean_object* v_lctx_380_, lean_object* v_x_381_, lean_object* v_a_382_, lean_object* v_a_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_376_, v_pos_377_, v_completionInfoPos_378_, v_ctx_379_, v_lctx_380_, v_x_381_, v_a_382_);
lean_dec_ref(v_a_382_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(lean_object* v_declName_385_, lean_object* v_a_386_){
_start:
{
lean_object* v___x_388_; 
lean_inc(v_declName_385_);
v___x_388_ = l_Lean_privateToUserName_x3f(v_declName_385_);
if (lean_obj_tag(v___x_388_) == 0)
{
lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_389_, 0, v_declName_385_);
v___x_390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
return v___x_390_;
}
else
{
lean_object* v_val_391_; lean_object* v___x_392_; lean_object* v_env_393_; lean_object* v___x_394_; uint8_t v___x_395_; 
v_val_391_ = lean_ctor_get(v___x_388_, 0);
v___x_392_ = lean_st_ref_get(v_a_386_);
v_env_393_ = lean_ctor_get(v___x_392_, 0);
lean_inc_ref(v_env_393_);
lean_dec(v___x_392_);
lean_inc(v_val_391_);
v___x_394_ = l_Lean_mkPrivateName(v_env_393_, v_val_391_);
lean_dec_ref(v_env_393_);
v___x_395_ = lean_name_eq(v___x_394_, v_declName_385_);
lean_dec(v_declName_385_);
lean_dec(v___x_394_);
if (v___x_395_ == 0)
{
lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_403_; 
v_isSharedCheck_403_ = !lean_is_exclusive(v___x_388_);
if (v_isSharedCheck_403_ == 0)
{
lean_object* v_unused_404_; 
v_unused_404_ = lean_ctor_get(v___x_388_, 0);
lean_dec(v_unused_404_);
v___x_397_ = v___x_388_;
v_isShared_398_ = v_isSharedCheck_403_;
goto v_resetjp_396_;
}
else
{
lean_dec(v___x_388_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_403_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_399_; lean_object* v___x_401_; 
v___x_399_ = lean_box(0);
if (v_isShared_398_ == 0)
{
lean_ctor_set_tag(v___x_397_, 0);
lean_ctor_set(v___x_397_, 0, v___x_399_);
v___x_401_ = v___x_397_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v___x_399_);
v___x_401_ = v_reuseFailAlloc_402_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
return v___x_401_;
}
}
}
else
{
lean_object* v___x_405_; 
v___x_405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_405_, 0, v___x_388_);
return v___x_405_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg___boxed(lean_object* v_declName_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_406_, v_a_407_);
lean_dec(v_a_407_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f(lean_object* v_declName_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_410_, v_a_414_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___boxed(lean_object* v_declName_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f(v_declName_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_);
lean_dec(v_a_421_);
lean_dec_ref(v_a_420_);
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(lean_object* v_ns_424_, lean_object* v_id_425_, uint8_t v_danglingDot_426_, lean_object* v_declName_427_, lean_object* v_a_428_){
_start:
{
lean_object* v___x_433_; lean_object* v_a_434_; 
v___x_433_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_427_, v_a_428_);
v_a_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_a_434_);
if (lean_obj_tag(v_a_434_) == 0)
{
return v___x_433_;
}
else
{
lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_488_; 
v_isSharedCheck_488_ = !lean_is_exclusive(v___x_433_);
if (v_isSharedCheck_488_ == 0)
{
lean_object* v_unused_489_; 
v_unused_489_ = lean_ctor_get(v___x_433_, 0);
lean_dec(v_unused_489_);
v___x_436_ = v___x_433_;
v_isShared_437_ = v_isSharedCheck_488_;
goto v_resetjp_435_;
}
else
{
lean_dec(v___x_433_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_488_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v_val_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_487_; 
v_val_438_ = lean_ctor_get(v_a_434_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v_a_434_);
if (v_isSharedCheck_487_ == 0)
{
v___x_440_ = v_a_434_;
v_isShared_441_ = v_isSharedCheck_487_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_val_438_);
lean_dec(v_a_434_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_487_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
uint8_t v___x_442_; 
v___x_442_ = l_Lean_Name_isPrefixOf(v_ns_424_, v_val_438_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_445_; 
lean_del_object(v___x_440_);
lean_dec(v_val_438_);
v___x_443_ = lean_box(0);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_443_);
v___x_445_ = v___x_436_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_443_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
return v___x_445_;
}
}
else
{
lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_447_ = lean_box(0);
v___x_448_ = l_Lean_Name_replacePrefix(v_val_438_, v_ns_424_, v___x_447_);
if (v_danglingDot_426_ == 0)
{
if (lean_obj_tag(v_id_425_) == 1)
{
if (lean_obj_tag(v___x_448_) == 1)
{
lean_object* v_pre_449_; lean_object* v_str_450_; lean_object* v_pre_451_; lean_object* v_str_452_; uint8_t v___x_453_; 
v_pre_449_ = lean_ctor_get(v_id_425_, 0);
v_str_450_ = lean_ctor_get(v_id_425_, 1);
v_pre_451_ = lean_ctor_get(v___x_448_, 0);
v_str_452_ = lean_ctor_get(v___x_448_, 1);
v___x_453_ = lean_name_eq(v_pre_449_, v_pre_451_);
if (v___x_453_ == 0)
{
uint8_t v___x_454_; 
v___x_454_ = l_Lean_Name_isAnonymous(v_pre_449_);
if (v___x_454_ == 0)
{
lean_dec_ref_known(v___x_448_, 2);
lean_del_object(v___x_440_);
lean_del_object(v___x_436_);
goto v___jp_430_;
}
else
{
uint8_t v___x_455_; 
v___x_455_ = l_Lean_String_charactersIn(v_str_450_, v_str_452_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; lean_object* v___x_458_; 
lean_dec_ref_known(v___x_448_, 2);
lean_del_object(v___x_440_);
v___x_456_ = lean_box(0);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_456_);
v___x_458_ = v___x_436_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v___x_456_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
else
{
lean_object* v___x_461_; 
if (v_isShared_441_ == 0)
{
lean_ctor_set(v___x_440_, 0, v___x_448_);
v___x_461_ = v___x_440_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v___x_448_);
v___x_461_ = v_reuseFailAlloc_465_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
lean_object* v___x_463_; 
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_461_);
v___x_463_ = v___x_436_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_461_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
}
else
{
uint8_t v___x_466_; 
lean_inc_ref(v_str_452_);
lean_dec_ref_known(v___x_448_, 2);
v___x_466_ = l_Lean_String_charactersIn(v_str_450_, v_str_452_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; lean_object* v___x_469_; 
lean_dec_ref(v_str_452_);
lean_del_object(v___x_440_);
v___x_467_ = lean_box(0);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_467_);
v___x_469_ = v___x_436_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v___x_467_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
else
{
lean_object* v___x_471_; lean_object* v___x_473_; 
v___x_471_ = l_Lean_Name_str___override(v___x_447_, v_str_452_);
if (v_isShared_441_ == 0)
{
lean_ctor_set(v___x_440_, 0, v___x_471_);
v___x_473_ = v___x_440_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_471_);
v___x_473_ = v_reuseFailAlloc_477_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
lean_object* v___x_475_; 
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_473_);
v___x_475_ = v___x_436_;
goto v_reusejp_474_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_473_);
v___x_475_ = v_reuseFailAlloc_476_;
goto v_reusejp_474_;
}
v_reusejp_474_:
{
return v___x_475_;
}
}
}
}
}
else
{
lean_dec(v___x_448_);
lean_del_object(v___x_440_);
lean_del_object(v___x_436_);
goto v___jp_430_;
}
}
else
{
lean_dec(v___x_448_);
lean_del_object(v___x_440_);
lean_del_object(v___x_436_);
goto v___jp_430_;
}
}
else
{
uint8_t v___x_478_; 
v___x_478_ = l_Lean_Name_isPrefixOf(v_id_425_, v___x_448_);
if (v___x_478_ == 0)
{
lean_dec(v___x_448_);
lean_del_object(v___x_440_);
lean_del_object(v___x_436_);
goto v___jp_430_;
}
else
{
lean_object* v___x_479_; uint8_t v___x_480_; 
v___x_479_ = l_Lean_Name_replacePrefix(v___x_448_, v_id_425_, v___x_447_);
v___x_480_ = l_Lean_Name_hasSingleComponent(v___x_479_);
if (v___x_480_ == 0)
{
lean_dec(v___x_479_);
lean_del_object(v___x_440_);
lean_del_object(v___x_436_);
goto v___jp_430_;
}
else
{
lean_object* v___x_482_; 
if (v_isShared_441_ == 0)
{
lean_ctor_set(v___x_440_, 0, v___x_479_);
v___x_482_ = v___x_440_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_479_);
v___x_482_ = v_reuseFailAlloc_486_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
lean_object* v___x_484_; 
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_482_);
v___x_484_ = v___x_436_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v___x_482_);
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
}
}
v___jp_430_:
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = lean_box(0);
v___x_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg___boxed(lean_object* v_ns_490_, lean_object* v_id_491_, lean_object* v_danglingDot_492_, lean_object* v_declName_493_, lean_object* v_a_494_, lean_object* v_a_495_){
_start:
{
uint8_t v_danglingDot_boxed_496_; lean_object* v_res_497_; 
v_danglingDot_boxed_496_ = lean_unbox(v_danglingDot_492_);
v_res_497_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_490_, v_id_491_, v_danglingDot_boxed_496_, v_declName_493_, v_a_494_);
lean_dec(v_a_494_);
lean_dec(v_id_491_);
lean_dec(v_ns_490_);
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f(lean_object* v_ns_498_, lean_object* v_id_499_, uint8_t v_danglingDot_500_, lean_object* v_declName_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_498_, v_id_499_, v_danglingDot_500_, v_declName_501_, v_a_505_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___boxed(lean_object* v_ns_508_, lean_object* v_id_509_, lean_object* v_danglingDot_510_, lean_object* v_declName_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_){
_start:
{
uint8_t v_danglingDot_boxed_517_; lean_object* v_res_518_; 
v_danglingDot_boxed_517_ = lean_unbox(v_danglingDot_510_);
v_res_518_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f(v_ns_508_, v_id_509_, v_danglingDot_boxed_517_, v_declName_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_);
lean_dec(v_a_515_);
lean_dec_ref(v_a_514_);
lean_dec(v_a_513_);
lean_dec_ref(v_a_512_);
lean_dec(v_id_509_);
lean_dec(v_ns_508_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__0(lean_object* v___y_519_, lean_object* v_toPure_520_, lean_object* v_a_521_){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v_a_521_);
lean_ctor_set(v___x_522_, 1, v___y_519_);
v___x_523_ = lean_apply_2(v_toPure_520_, lean_box(0), v___x_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__1(lean_object* v_f_524_, lean_object* v_decl_525_, lean_object* v_ci_526_, lean_object* v_toPure_527_, lean_object* v_toBind_528_, lean_object* v_____r_529_, lean_object* v___y_530_){
_start:
{
lean_object* v___x_531_; lean_object* v___f_532_; lean_object* v___x_533_; 
v___x_531_ = lean_apply_2(v_f_524_, v_decl_525_, v_ci_526_);
v___f_532_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_532_, 0, v___y_530_);
lean_closure_set(v___f_532_, 1, v_toPure_527_);
v___x_533_ = lean_apply_4(v_toBind_528_, lean_box(0), lean_box(0), v___x_531_, v___f_532_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__2(lean_object* v___f_534_, lean_object* v_____x_535_){
_start:
{
lean_object* v_fst_536_; lean_object* v_snd_537_; lean_object* v___x_538_; 
v_fst_536_ = lean_ctor_get(v_____x_535_, 0);
lean_inc(v_fst_536_);
v_snd_537_ = lean_ctor_get(v_____x_535_, 1);
lean_inc(v_snd_537_);
lean_dec_ref(v_____x_535_);
v___x_538_ = lean_apply_2(v___f_534_, v_fst_536_, v_snd_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3(lean_object* v_toPure_542_, lean_object* v_toBind_543_, lean_object* v___f_544_, lean_object* v_____x_545_){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_546_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___closed__0));
v___x_547_ = lean_apply_2(v_toPure_542_, lean_box(0), v___x_546_);
v___x_548_ = lean_apply_4(v_toBind_543_, lean_box(0), lean_box(0), v___x_547_, v___f_544_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___boxed(lean_object* v_toPure_549_, lean_object* v_toBind_550_, lean_object* v___f_551_, lean_object* v_____x_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3(v_toPure_549_, v_toBind_550_, v___f_551_, v_____x_552_);
lean_dec_ref(v_____x_552_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__4(lean_object* v_snd_554_, lean_object* v_toPure_555_, lean_object* v_a_556_){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v_a_556_);
lean_ctor_set(v___x_557_, 1, v_snd_554_);
v___x_558_ = lean_apply_2(v_toPure_555_, lean_box(0), v___x_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__5(lean_object* v___f_559_, lean_object* v_toPure_560_, lean_object* v_toBind_561_, lean_object* v_inst_562_, lean_object* v___f_563_, lean_object* v_____x_564_){
_start:
{
lean_object* v_fst_565_; lean_object* v_snd_566_; lean_object* v___x_567_; uint8_t v___x_568_; 
v_fst_565_ = lean_ctor_get(v_____x_564_, 0);
lean_inc(v_fst_565_);
v_snd_566_ = lean_ctor_get(v_____x_564_, 1);
lean_inc(v_snd_566_);
lean_dec_ref(v_____x_564_);
v___x_567_ = lean_unsigned_to_nat(10000u);
v___x_568_ = lean_nat_dec_le(v___x_567_, v_fst_565_);
lean_dec(v_fst_565_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; 
lean_dec(v___f_563_);
lean_dec(v_inst_562_);
lean_dec(v_toBind_561_);
lean_dec(v_toPure_560_);
v___x_569_ = lean_box(0);
v___x_570_ = lean_apply_2(v___f_559_, v___x_569_, v_snd_566_);
return v___x_570_;
}
else
{
lean_object* v___f_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
lean_dec(v___f_559_);
v___f_571_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__4), 3, 2);
lean_closure_set(v___f_571_, 0, v_snd_566_);
lean_closure_set(v___f_571_, 1, v_toPure_560_);
lean_inc(v_toBind_561_);
v___x_572_ = lean_apply_4(v_toBind_561_, lean_box(0), lean_box(0), v_inst_562_, v___f_571_);
v___x_573_ = lean_apply_4(v_toBind_561_, lean_box(0), lean_box(0), v___x_572_, v___f_563_);
return v___x_573_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__6(lean_object* v_toPure_574_, lean_object* v_toBind_575_, lean_object* v___f_576_, lean_object* v_____x_577_){
_start:
{
lean_object* v_snd_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_587_; 
v_snd_578_ = lean_ctor_get(v_____x_577_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v_____x_577_);
if (v_isSharedCheck_587_ == 0)
{
lean_object* v_unused_588_; 
v_unused_588_ = lean_ctor_get(v_____x_577_, 0);
lean_dec(v_unused_588_);
v___x_580_ = v_____x_577_;
v_isShared_581_ = v_isSharedCheck_587_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_snd_578_);
lean_dec(v_____x_577_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_587_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_583_; 
lean_inc(v_snd_578_);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 0, v_snd_578_);
v___x_583_ = v___x_580_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_snd_578_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_snd_578_);
v___x_583_ = v_reuseFailAlloc_586_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_584_ = lean_apply_2(v_toPure_574_, lean_box(0), v___x_583_);
v___x_585_ = lean_apply_4(v_toBind_575_, lean_box(0), lean_box(0), v___x_584_, v___f_576_);
return v___x_585_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7(lean_object* v_f_589_, lean_object* v_toPure_590_, lean_object* v_toBind_591_, lean_object* v_inst_592_, lean_object* v_decl_593_, lean_object* v_ci_594_, lean_object* v___y_595_){
_start:
{
lean_object* v___f_596_; lean_object* v___f_597_; lean_object* v___f_598_; lean_object* v___f_599_; lean_object* v___f_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
lean_inc_n(v_toBind_591_, 4);
lean_inc_n(v_toPure_590_, 4);
v___f_596_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__1), 7, 5);
lean_closure_set(v___f_596_, 0, v_f_589_);
lean_closure_set(v___f_596_, 1, v_decl_593_);
lean_closure_set(v___f_596_, 2, v_ci_594_);
lean_closure_set(v___f_596_, 3, v_toPure_590_);
lean_closure_set(v___f_596_, 4, v_toBind_591_);
lean_inc_ref(v___f_596_);
v___f_597_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_597_, 0, v___f_596_);
v___f_598_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_598_, 0, v_toPure_590_);
lean_closure_set(v___f_598_, 1, v_toBind_591_);
lean_closure_set(v___f_598_, 2, v___f_597_);
v___f_599_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__5), 6, 5);
lean_closure_set(v___f_599_, 0, v___f_596_);
lean_closure_set(v___f_599_, 1, v_toPure_590_);
lean_closure_set(v___f_599_, 2, v_toBind_591_);
lean_closure_set(v___f_599_, 3, v_inst_592_);
lean_closure_set(v___f_599_, 4, v___f_598_);
v___f_600_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__6), 4, 3);
lean_closure_set(v___f_600_, 0, v_toPure_590_);
lean_closure_set(v___f_600_, 1, v_toBind_591_);
lean_closure_set(v___f_600_, 2, v___f_599_);
v___x_601_ = lean_box(0);
v___x_602_ = lean_unsigned_to_nat(1u);
v___x_603_ = lean_nat_add(v___y_595_, v___x_602_);
v___x_604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_604_, 0, v___x_601_);
lean_ctor_set(v___x_604_, 1, v___x_603_);
v___x_605_ = lean_apply_2(v_toPure_590_, lean_box(0), v___x_604_);
v___x_606_ = lean_apply_4(v_toBind_591_, lean_box(0), lean_box(0), v___x_605_, v___f_600_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7___boxed(lean_object* v_f_607_, lean_object* v_toPure_608_, lean_object* v_toBind_609_, lean_object* v_inst_610_, lean_object* v_decl_611_, lean_object* v_ci_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7(v_f_607_, v_toPure_608_, v_toBind_609_, v_inst_610_, v_decl_611_, v_ci_612_, v___y_613_);
lean_dec(v___y_613_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8(lean_object* v_toPure_615_, lean_object* v_____x_616_){
_start:
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = lean_box(0);
v___x_618_ = lean_apply_2(v_toPure_615_, lean_box(0), v___x_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8___boxed(lean_object* v_toPure_619_, lean_object* v_____x_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8(v_toPure_619_, v_____x_620_);
lean_dec_ref(v_____x_620_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg(lean_object* v_inst_622_, lean_object* v_inst_623_, lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_f_626_){
_start:
{
lean_object* v_toApplicative_627_; lean_object* v_toBind_628_; lean_object* v___f_629_; lean_object* v___f_630_; lean_object* v___f_631_; lean_object* v___f_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v_getEnv_639_; lean_object* v_modifyEnv_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_658_; 
v_toApplicative_627_ = lean_ctor_get(v_inst_622_, 0);
lean_inc_ref(v_toApplicative_627_);
v_toBind_628_ = lean_ctor_get(v_inst_622_, 1);
lean_inc(v_toBind_628_);
lean_inc_ref_n(v_inst_622_, 7);
v___f_629_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_629_, 0, v_inst_622_);
v___f_630_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_630_, 0, v_inst_622_);
v___f_631_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_631_, 0, v_inst_622_);
v___f_632_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_632_, 0, v_inst_622_);
v___x_633_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_633_, 0, lean_box(0));
lean_closure_set(v___x_633_, 1, lean_box(0));
lean_closure_set(v___x_633_, 2, v_inst_622_);
v___x_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
lean_ctor_set(v___x_634_, 1, v___f_629_);
v___x_635_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_635_, 0, lean_box(0));
lean_closure_set(v___x_635_, 1, lean_box(0));
lean_closure_set(v___x_635_, 2, v_inst_622_);
v___x_636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_636_, 0, v___x_634_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
lean_ctor_set(v___x_636_, 2, v___f_630_);
lean_ctor_set(v___x_636_, 3, v___f_631_);
lean_ctor_set(v___x_636_, 4, v___f_632_);
v___x_637_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_637_, 0, lean_box(0));
lean_closure_set(v___x_637_, 1, lean_box(0));
lean_closure_set(v___x_637_, 2, v_inst_622_);
v___x_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_638_, 0, v___x_636_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
v_getEnv_639_ = lean_ctor_get(v_inst_623_, 0);
v_modifyEnv_640_ = lean_ctor_get(v_inst_623_, 1);
v_isSharedCheck_658_ = !lean_is_exclusive(v_inst_623_);
if (v_isSharedCheck_658_ == 0)
{
v___x_642_ = v_inst_623_;
v_isShared_643_ = v_isSharedCheck_658_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_modifyEnv_640_);
lean_inc(v_getEnv_639_);
lean_dec(v_inst_623_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_658_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___x_644_; lean_object* v___f_645_; lean_object* v___x_646_; lean_object* v___x_648_; 
lean_inc_ref(v_inst_622_);
v___x_644_ = lean_alloc_closure((void*)(l_StateT_lift), 6, 3);
lean_closure_set(v___x_644_, 0, lean_box(0));
lean_closure_set(v___x_644_, 1, lean_box(0));
lean_closure_set(v___x_644_, 2, v_inst_622_);
lean_inc_ref(v___x_644_);
v___f_645_ = lean_alloc_closure((void*)(l_Lean_instMonadEnvOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_645_, 0, v_modifyEnv_640_);
lean_closure_set(v___f_645_, 1, v___x_644_);
v___x_646_ = lean_alloc_closure((void*)(l_StateT_lift), 6, 5);
lean_closure_set(v___x_646_, 0, lean_box(0));
lean_closure_set(v___x_646_, 1, lean_box(0));
lean_closure_set(v___x_646_, 2, v_inst_622_);
lean_closure_set(v___x_646_, 3, lean_box(0));
lean_closure_set(v___x_646_, 4, v_getEnv_639_);
if (v_isShared_643_ == 0)
{
lean_ctor_set(v___x_642_, 1, v___f_645_);
lean_ctor_set(v___x_642_, 0, v___x_646_);
v___x_648_ = v___x_642_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v___x_646_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v___f_645_);
v___x_648_ = v_reuseFailAlloc_657_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
lean_object* v_toPure_649_; lean_object* v___f_650_; lean_object* v___f_651_; lean_object* v___f_652_; lean_object* v___x_653_; lean_object* v___x_467__overap_654_; lean_object* v___x_655_; lean_object* v___x_656_; 
v_toPure_649_ = lean_ctor_get(v_toApplicative_627_, 1);
lean_inc_n(v_toPure_649_, 2);
lean_dec_ref(v_toApplicative_627_);
lean_inc(v_toBind_628_);
v___f_650_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7___boxed), 7, 4);
lean_closure_set(v___f_650_, 0, v_f_626_);
lean_closure_set(v___f_650_, 1, v_toPure_649_);
lean_closure_set(v___f_650_, 2, v_toBind_628_);
lean_closure_set(v___f_650_, 3, v_inst_625_);
v___f_651_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_651_, 0, v_inst_624_);
lean_closure_set(v___f_651_, 1, v___x_644_);
v___f_652_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_652_, 0, v_toPure_649_);
v___x_653_ = lean_unsigned_to_nat(0u);
v___x_467__overap_654_ = l_Lean_Server_Completion_forEligibleDeclsM___redArg(v___x_638_, v___x_648_, v___f_651_, v___f_650_);
v___x_655_ = lean_apply_1(v___x_467__overap_654_, v___x_653_);
v___x_656_ = lean_apply_4(v_toBind_628_, lean_box(0), lean_box(0), v___x_655_, v___f_652_);
return v___x_656_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM(lean_object* v_m_659_, lean_object* v_inst_660_, lean_object* v_inst_661_, lean_object* v_inst_662_, lean_object* v_inst_663_, lean_object* v_f_664_){
_start:
{
lean_object* v___x_665_; 
v___x_665_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg(v_inst_660_, v_inst_661_, v_inst_662_, v_inst_663_, v_f_664_);
return v___x_665_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(lean_object* v_id_666_, lean_object* v_declName_667_, uint8_t v_danglingDot_668_){
_start:
{
if (v_danglingDot_668_ == 0)
{
if (lean_obj_tag(v_id_666_) == 1)
{
lean_object* v_pre_669_; 
v_pre_669_ = lean_ctor_get(v_id_666_, 0);
if (lean_obj_tag(v_pre_669_) == 0)
{
if (lean_obj_tag(v_declName_667_) == 1)
{
lean_object* v_pre_670_; 
v_pre_670_ = lean_ctor_get(v_declName_667_, 0);
if (lean_obj_tag(v_pre_670_) == 0)
{
lean_object* v_str_671_; lean_object* v_str_672_; uint8_t v___x_673_; 
v_str_671_ = lean_ctor_get(v_id_666_, 1);
v_str_672_ = lean_ctor_get(v_declName_667_, 1);
v___x_673_ = l_Lean_String_charactersIn(v_str_671_, v_str_672_);
return v___x_673_;
}
else
{
return v_danglingDot_668_;
}
}
else
{
return v_danglingDot_668_;
}
}
else
{
return v_danglingDot_668_;
}
}
else
{
return v_danglingDot_668_;
}
}
else
{
uint8_t v___x_674_; 
v___x_674_ = 0;
return v___x_674_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic___boxed(lean_object* v_id_675_, lean_object* v_declName_676_, lean_object* v_danglingDot_677_){
_start:
{
uint8_t v_danglingDot_boxed_678_; uint8_t v_res_679_; lean_object* v_r_680_; 
v_danglingDot_boxed_678_ = lean_unbox(v_danglingDot_677_);
v_res_679_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_675_, v_declName_676_, v_danglingDot_boxed_678_);
lean_dec(v_declName_676_);
lean_dec(v_id_675_);
v_r_680_ = lean_box(v_res_679_);
return v_r_680_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0(lean_object* v_msg_684_){
_start:
{
lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_685_ = ((lean_object*)(l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0___closed__0));
v___x_686_ = lean_panic_fn_borrowed(v___x_685_, v_msg_684_);
return v___x_686_;
}
}
static lean_object* _init_l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3(void){
_start:
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v___x_690_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__2));
v___x_691_ = lean_unsigned_to_nat(26u);
v___x_692_ = lean_unsigned_to_nat(177u);
v___x_693_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__1));
v___x_694_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__0));
v___x_695_ = l_mkPanicMessageWithDecl(v___x_694_, v___x_693_, v___x_692_, v___x_691_, v___x_690_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go(lean_object* v_newLen_696_, lean_object* v_id_697_){
_start:
{
switch(lean_obj_tag(v_id_697_))
{
case 0:
{
lean_object* v___x_698_; lean_object* v___x_699_; 
lean_dec(v_newLen_696_);
v___x_698_ = lean_unsigned_to_nat(0u);
v___x_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_699_, 0, v_id_697_);
lean_ctor_set(v___x_699_, 1, v___x_698_);
return v___x_699_;
}
case 1:
{
lean_object* v_pre_700_; lean_object* v_str_701_; lean_object* v___x_702_; lean_object* v_snd_703_; lean_object* v___y_705_; lean_object* v___x_717_; lean_object* v___x_718_; uint8_t v___x_719_; 
v_pre_700_ = lean_ctor_get(v_id_697_, 0);
v_str_701_ = lean_ctor_get(v_id_697_, 1);
lean_inc(v_pre_700_);
lean_inc(v_newLen_696_);
v___x_702_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go(v_newLen_696_, v_pre_700_);
v_snd_703_ = lean_ctor_get(v___x_702_, 1);
v___x_717_ = lean_unsigned_to_nat(1u);
v___x_718_ = lean_nat_add(v_snd_703_, v___x_717_);
v___x_719_ = lean_nat_dec_le(v_newLen_696_, v___x_718_);
lean_dec(v___x_718_);
if (v___x_719_ == 0)
{
uint8_t v___x_720_; 
lean_inc(v_snd_703_);
lean_dec_ref(v___x_702_);
v___x_720_ = l_Lean_Name_isAnonymous(v_pre_700_);
if (v___x_720_ == 0)
{
v___y_705_ = v___x_717_;
goto v___jp_704_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = lean_unsigned_to_nat(0u);
v___y_705_ = v___x_721_;
goto v___jp_704_;
}
}
else
{
lean_dec_ref_known(v_id_697_, 2);
lean_dec(v_newLen_696_);
return v___x_702_;
}
v___jp_704_:
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v_len_x27_708_; uint8_t v___x_709_; 
v___x_706_ = lean_nat_add(v_snd_703_, v___y_705_);
v___x_707_ = lean_string_length(v_str_701_);
v_len_x27_708_ = lean_nat_add(v___x_706_, v___x_707_);
lean_dec(v___x_706_);
v___x_709_ = lean_nat_dec_le(v_len_x27_708_, v_newLen_696_);
if (v___x_709_ == 0)
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
lean_inc_ref(v_str_701_);
lean_inc(v_pre_700_);
lean_dec(v_len_x27_708_);
lean_dec_ref_known(v_id_697_, 2);
v___x_710_ = lean_unsigned_to_nat(0u);
v___x_711_ = lean_nat_sub(v_newLen_696_, v___y_705_);
v___x_712_ = lean_nat_sub(v___x_711_, v_snd_703_);
lean_dec(v_snd_703_);
lean_dec(v___x_711_);
v___x_713_ = lean_string_utf8_extract(v_str_701_, v___x_710_, v___x_712_);
lean_dec(v___x_712_);
lean_dec_ref(v_str_701_);
v___x_714_ = l_Lean_Name_str___override(v_pre_700_, v___x_713_);
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
lean_ctor_set(v___x_715_, 1, v_newLen_696_);
return v___x_715_;
}
else
{
lean_object* v___x_716_; 
lean_dec(v_snd_703_);
lean_dec(v_newLen_696_);
v___x_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_716_, 0, v_id_697_);
lean_ctor_set(v___x_716_, 1, v_len_x27_708_);
return v___x_716_;
}
}
}
default: 
{
lean_object* v___x_722_; lean_object* v___x_723_; 
lean_dec_ref_known(v_id_697_, 2);
lean_dec(v_newLen_696_);
v___x_722_ = lean_obj_once(&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3, &l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3_once, _init_l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3);
v___x_723_ = l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0(v___x_722_);
return v___x_723_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate(lean_object* v_id_724_, lean_object* v_newLen_725_){
_start:
{
lean_object* v___x_726_; lean_object* v_fst_727_; 
v___x_726_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go(v_newLen_725_, v_id_724_);
v_fst_727_ = lean_ctor_get(v___x_726_, 0);
lean_inc(v_fst_727_);
lean_dec_ref(v___x_726_);
return v_fst_727_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces(lean_object* v_matchUsingNamespace_728_, lean_object* v_ns_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_){
_start:
{
if (lean_obj_tag(v_ns_729_) == 1)
{
lean_object* v_pre_739_; lean_object* v___x_740_; 
v_pre_739_ = lean_ctor_get(v_ns_729_, 0);
lean_inc(v_pre_739_);
lean_inc_ref(v_matchUsingNamespace_728_);
lean_inc(v_a_737_);
lean_inc_ref(v_a_736_);
lean_inc(v_a_735_);
lean_inc_ref(v_a_734_);
lean_inc_ref(v_a_733_);
lean_inc(v_a_732_);
lean_inc_ref(v_a_731_);
v___x_740_ = lean_apply_10(v_matchUsingNamespace_728_, v_ns_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_, lean_box(0));
if (lean_obj_tag(v___x_740_) == 0)
{
lean_object* v_a_741_; 
v_a_741_ = lean_ctor_get(v___x_740_, 0);
lean_inc(v_a_741_);
if (lean_obj_tag(v_a_741_) == 0)
{
lean_dec_ref_known(v_a_741_, 1);
lean_dec(v_pre_739_);
lean_dec_ref(v_matchUsingNamespace_728_);
return v___x_740_;
}
else
{
lean_object* v_a_742_; lean_object* v_snd_743_; 
lean_dec_ref_known(v___x_740_, 1);
v_a_742_ = lean_ctor_get(v_a_741_, 0);
lean_inc(v_a_742_);
lean_dec_ref_known(v_a_741_, 1);
v_snd_743_ = lean_ctor_get(v_a_742_, 1);
lean_inc(v_snd_743_);
lean_dec(v_a_742_);
v_ns_729_ = v_pre_739_;
v_a_730_ = v_snd_743_;
goto _start;
}
}
else
{
lean_dec(v_pre_739_);
lean_dec_ref(v_matchUsingNamespace_728_);
return v___x_740_;
}
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
lean_dec(v_ns_729_);
lean_dec_ref(v_matchUsingNamespace_728_);
v___x_745_ = lean_box(0);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v___x_745_);
lean_ctor_set(v___x_746_, 1, v_a_730_);
v___x_747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_747_, 0, v___x_746_);
v___x_748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_748_, 0, v___x_747_);
return v___x_748_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces___boxed(lean_object* v_matchUsingNamespace_749_, lean_object* v_ns_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces(v_matchUsingNamespace_749_, v_ns_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_);
lean_dec(v_a_758_);
lean_dec_ref(v_a_757_);
lean_dec(v_a_756_);
lean_dec_ref(v_a_755_);
lean_dec_ref(v_a_754_);
lean_dec(v_a_753_);
lean_dec_ref(v_a_752_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0(lean_object* v_id_761_, uint8_t v_danglingDot_762_, lean_object* v_declName_763_, lean_object* v_ns_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v___x_774_; lean_object* v_a_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_796_; 
v___x_774_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_764_, v_id_761_, v_danglingDot_762_, v_declName_763_, v___y_772_);
v_a_775_ = lean_ctor_get(v___x_774_, 0);
v_isSharedCheck_796_ = !lean_is_exclusive(v___x_774_);
if (v_isSharedCheck_796_ == 0)
{
v___x_777_ = v___x_774_;
v_isShared_778_ = v_isSharedCheck_796_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_a_775_);
lean_dec(v___x_774_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_796_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
if (lean_obj_tag(v_a_775_) == 0)
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_783_; 
v___x_779_ = lean_box(0);
v___x_780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
lean_ctor_set(v___x_780_, 1, v___y_765_);
v___x_781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_781_, 0, v___x_780_);
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 0, v___x_781_);
v___x_783_ = v___x_777_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_781_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
return v___x_783_;
}
}
else
{
lean_object* v_val_785_; lean_object* v___x_786_; lean_object* v___y_788_; 
v_val_785_ = lean_ctor_get(v_a_775_, 0);
v___x_786_ = lean_box(0);
if (lean_obj_tag(v___y_765_) == 0)
{
v___y_788_ = v_a_775_;
goto v___jp_787_;
}
else
{
lean_object* v_val_794_; uint8_t v___x_795_; 
v_val_794_ = lean_ctor_get(v___y_765_, 0);
v___x_795_ = l_Lean_Name_isSuffixOf(v_val_785_, v_val_794_);
if (v___x_795_ == 0)
{
lean_dec_ref_known(v_a_775_, 1);
v___y_788_ = v___y_765_;
goto v___jp_787_;
}
else
{
lean_dec_ref_known(v___y_765_, 1);
v___y_788_ = v_a_775_;
goto v___jp_787_;
}
}
v___jp_787_:
{
lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_792_; 
v___x_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_786_);
lean_ctor_set(v___x_789_, 1, v___y_788_);
v___x_790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_790_, 0, v___x_789_);
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 0, v___x_790_);
v___x_792_ = v___x_777_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v___x_790_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0___boxed(lean_object* v_id_797_, lean_object* v_danglingDot_798_, lean_object* v_declName_799_, lean_object* v_ns_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
uint8_t v_danglingDot_boxed_810_; lean_object* v_res_811_; 
v_danglingDot_boxed_810_ = lean_unbox(v_danglingDot_798_);
v_res_811_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0(v_id_797_, v_danglingDot_boxed_810_, v_declName_799_, v_ns_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec_ref(v___y_804_);
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v_ns_800_);
lean_dec(v_id_797_);
return v_res_811_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(lean_object* v_a_812_, lean_object* v_x_813_){
_start:
{
if (lean_obj_tag(v_x_813_) == 0)
{
uint8_t v___x_814_; 
v___x_814_ = 0;
return v___x_814_;
}
else
{
lean_object* v_head_815_; lean_object* v_tail_816_; uint8_t v___x_817_; 
v_head_815_ = lean_ctor_get(v_x_813_, 0);
v_tail_816_ = lean_ctor_get(v_x_813_, 1);
v___x_817_ = lean_name_eq(v_a_812_, v_head_815_);
if (v___x_817_ == 0)
{
v_x_813_ = v_tail_816_;
goto _start;
}
else
{
return v___x_817_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0___boxed(lean_object* v_a_819_, lean_object* v_x_820_){
_start:
{
uint8_t v_res_821_; lean_object* v_r_822_; 
v_res_821_ = l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(v_a_819_, v_x_820_);
lean_dec(v_x_820_);
lean_dec(v_a_819_);
v_r_822_ = lean_box(v_res_821_);
return v_r_822_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(lean_object* v_declName_823_, lean_object* v_id_824_, uint8_t v_danglingDot_825_, lean_object* v_as_x27_826_, lean_object* v_b_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
if (lean_obj_tag(v_as_x27_826_) == 0)
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
lean_dec(v_declName_823_);
v___x_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_831_, 0, v_b_827_);
lean_ctor_set(v___x_831_, 1, v___y_828_);
v___x_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
v___x_833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
return v___x_833_;
}
else
{
lean_object* v_head_834_; lean_object* v_tail_835_; lean_object* v___x_836_; 
v_head_834_ = lean_ctor_get(v_as_x27_826_, 0);
v_tail_835_ = lean_ctor_get(v_as_x27_826_, 1);
v___x_836_ = lean_box(0);
if (lean_obj_tag(v_head_834_) == 0)
{
lean_object* v_ns_837_; lean_object* v_except_838_; uint8_t v___x_839_; 
v_ns_837_ = lean_ctor_get(v_head_834_, 0);
v_except_838_ = lean_ctor_get(v_head_834_, 1);
v___x_839_ = l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(v_declName_823_, v_except_838_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; lean_object* v_a_841_; 
lean_inc(v_declName_823_);
v___x_840_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_837_, v_id_824_, v_danglingDot_825_, v_declName_823_, v___y_829_);
v_a_841_ = lean_ctor_get(v___x_840_, 0);
lean_inc(v_a_841_);
lean_dec_ref(v___x_840_);
if (lean_obj_tag(v_a_841_) == 0)
{
v_as_x27_826_ = v_tail_835_;
v_b_827_ = v___x_836_;
goto _start;
}
else
{
if (lean_obj_tag(v___y_828_) == 0)
{
v_as_x27_826_ = v_tail_835_;
v_b_827_ = v___x_836_;
v___y_828_ = v_a_841_;
goto _start;
}
else
{
lean_object* v_val_844_; lean_object* v_val_845_; uint8_t v___x_846_; 
v_val_844_ = lean_ctor_get(v_a_841_, 0);
v_val_845_ = lean_ctor_get(v___y_828_, 0);
v___x_846_ = l_Lean_Name_isSuffixOf(v_val_844_, v_val_845_);
if (v___x_846_ == 0)
{
lean_dec_ref_known(v_a_841_, 1);
v_as_x27_826_ = v_tail_835_;
v_b_827_ = v___x_836_;
goto _start;
}
else
{
lean_dec_ref_known(v___y_828_, 1);
v_as_x27_826_ = v_tail_835_;
v_b_827_ = v___x_836_;
v___y_828_ = v_a_841_;
goto _start;
}
}
}
}
else
{
v_as_x27_826_ = v_tail_835_;
v_b_827_ = v___x_836_;
goto _start;
}
}
else
{
v_as_x27_826_ = v_tail_835_;
v_b_827_ = v___x_836_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_declName_851_, lean_object* v_id_852_, lean_object* v_danglingDot_853_, lean_object* v_as_x27_854_, lean_object* v_b_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
uint8_t v_danglingDot_boxed_859_; lean_object* v_res_860_; 
v_danglingDot_boxed_859_ = lean_unbox(v_danglingDot_853_);
v_res_860_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_851_, v_id_852_, v_danglingDot_boxed_859_, v_as_x27_854_, v_b_855_, v___y_856_, v___y_857_);
lean_dec(v___y_857_);
lean_dec(v_as_x27_854_);
lean_dec(v_id_852_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(lean_object* v_declName_861_, lean_object* v_id_862_, uint8_t v_danglingDot_863_, lean_object* v_as_864_, lean_object* v_as_x27_865_, lean_object* v_b_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_){
_start:
{
if (lean_obj_tag(v_as_x27_865_) == 0)
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
lean_dec(v_declName_861_);
v___x_876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_876_, 0, v_b_866_);
lean_ctor_set(v___x_876_, 1, v___y_867_);
v___x_877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_877_, 0, v___x_876_);
v___x_878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
return v___x_878_;
}
else
{
lean_object* v_head_879_; lean_object* v_tail_880_; lean_object* v___x_881_; 
v_head_879_ = lean_ctor_get(v_as_x27_865_, 0);
v_tail_880_ = lean_ctor_get(v_as_x27_865_, 1);
v___x_881_ = lean_box(0);
if (lean_obj_tag(v_head_879_) == 0)
{
lean_object* v_ns_882_; lean_object* v_except_883_; uint8_t v___x_884_; 
v_ns_882_ = lean_ctor_get(v_head_879_, 0);
v_except_883_ = lean_ctor_get(v_head_879_, 1);
v___x_884_ = l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(v_declName_861_, v_except_883_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; lean_object* v_a_886_; 
lean_inc(v_declName_861_);
v___x_885_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_882_, v_id_862_, v_danglingDot_863_, v_declName_861_, v___y_874_);
v_a_886_ = lean_ctor_get(v___x_885_, 0);
lean_inc(v_a_886_);
lean_dec_ref(v___x_885_);
if (lean_obj_tag(v_a_886_) == 0)
{
lean_object* v___x_887_; 
v___x_887_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_861_, v_id_862_, v_danglingDot_863_, v_tail_880_, v___x_881_, v___y_867_, v___y_874_);
return v___x_887_;
}
else
{
if (lean_obj_tag(v___y_867_) == 0)
{
lean_object* v___x_888_; 
v___x_888_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_861_, v_id_862_, v_danglingDot_863_, v_tail_880_, v___x_881_, v_a_886_, v___y_874_);
return v___x_888_;
}
else
{
lean_object* v_val_889_; lean_object* v_val_890_; uint8_t v___x_891_; 
v_val_889_ = lean_ctor_get(v_a_886_, 0);
v_val_890_ = lean_ctor_get(v___y_867_, 0);
v___x_891_ = l_Lean_Name_isSuffixOf(v_val_889_, v_val_890_);
if (v___x_891_ == 0)
{
lean_object* v___x_892_; 
lean_dec_ref_known(v_a_886_, 1);
v___x_892_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_861_, v_id_862_, v_danglingDot_863_, v_tail_880_, v___x_881_, v___y_867_, v___y_874_);
return v___x_892_;
}
else
{
lean_object* v___x_893_; 
lean_dec_ref_known(v___y_867_, 1);
v___x_893_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_861_, v_id_862_, v_danglingDot_863_, v_tail_880_, v___x_881_, v_a_886_, v___y_874_);
return v___x_893_;
}
}
}
}
else
{
lean_object* v___x_894_; 
v___x_894_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_861_, v_id_862_, v_danglingDot_863_, v_tail_880_, v___x_881_, v___y_867_, v___y_874_);
return v___x_894_;
}
}
else
{
lean_object* v___x_895_; 
v___x_895_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_861_, v_id_862_, v_danglingDot_863_, v_tail_880_, v___x_881_, v___y_867_, v___y_874_);
return v___x_895_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg___boxed(lean_object* v_declName_896_, lean_object* v_id_897_, lean_object* v_danglingDot_898_, lean_object* v_as_899_, lean_object* v_as_x27_900_, lean_object* v_b_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
uint8_t v_danglingDot_boxed_911_; lean_object* v_res_912_; 
v_danglingDot_boxed_911_ = lean_unbox(v_danglingDot_898_);
v_res_912_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(v_declName_896_, v_id_897_, v_danglingDot_boxed_911_, v_as_899_, v_as_x27_900_, v_b_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v_as_x27_900_);
lean_dec(v_as_899_);
lean_dec(v_id_897_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(lean_object* v_ctx_913_, lean_object* v_declName_914_, lean_object* v_id_915_, uint8_t v_danglingDot_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_){
_start:
{
lean_object* v_a_926_; lean_object* v_toCommandContextInfo_929_; lean_object* v_currNamespace_930_; lean_object* v_openDecls_931_; lean_object* v___x_932_; lean_object* v_matchUsingNamespace_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
v_toCommandContextInfo_929_ = lean_ctor_get(v_ctx_913_, 0);
lean_inc_ref(v_toCommandContextInfo_929_);
lean_dec_ref(v_ctx_913_);
v_currNamespace_930_ = lean_ctor_get(v_toCommandContextInfo_929_, 5);
lean_inc(v_currNamespace_930_);
v_openDecls_931_ = lean_ctor_get(v_toCommandContextInfo_929_, 6);
lean_inc(v_openDecls_931_);
lean_dec_ref(v_toCommandContextInfo_929_);
v___x_932_ = lean_box(v_danglingDot_916_);
lean_inc(v_declName_914_);
lean_inc(v_id_915_);
v_matchUsingNamespace_933_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0___boxed), 13, 3);
lean_closure_set(v_matchUsingNamespace_933_, 0, v_id_915_);
lean_closure_set(v_matchUsingNamespace_933_, 1, v___x_932_);
lean_closure_set(v_matchUsingNamespace_933_, 2, v_declName_914_);
v___x_934_ = lean_box(0);
v___x_935_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces(v_matchUsingNamespace_933_, v_currNamespace_930_, v___x_934_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
if (lean_obj_tag(v___x_935_) == 0)
{
lean_object* v_a_936_; 
v_a_936_ = lean_ctor_get(v___x_935_, 0);
lean_inc(v_a_936_);
lean_dec_ref_known(v___x_935_, 1);
if (lean_obj_tag(v_a_936_) == 0)
{
lean_object* v_a_937_; 
lean_dec(v_openDecls_931_);
lean_dec(v_id_915_);
lean_dec(v_declName_914_);
v_a_937_ = lean_ctor_get(v_a_936_, 0);
lean_inc(v_a_937_);
lean_dec_ref_known(v_a_936_, 1);
v_a_926_ = v_a_937_;
goto v___jp_925_;
}
else
{
lean_object* v_a_938_; lean_object* v_snd_939_; lean_object* v___x_940_; lean_object* v___x_941_; 
v_a_938_ = lean_ctor_get(v_a_936_, 0);
lean_inc(v_a_938_);
lean_dec_ref_known(v_a_936_, 1);
v_snd_939_ = lean_ctor_get(v_a_938_, 1);
lean_inc(v_snd_939_);
lean_dec(v_a_938_);
v___x_940_ = lean_box(0);
lean_inc(v_declName_914_);
v___x_941_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(v_declName_914_, v_id_915_, v_danglingDot_916_, v_openDecls_931_, v_openDecls_931_, v___x_940_, v_snd_939_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
lean_dec(v_openDecls_931_);
if (lean_obj_tag(v___x_941_) == 0)
{
lean_object* v_a_942_; lean_object* v_a_943_; lean_object* v_snd_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v_a_942_ = lean_ctor_get(v___x_941_, 0);
lean_inc(v_a_942_);
lean_dec_ref_known(v___x_941_, 1);
v_a_943_ = lean_ctor_get(v_a_942_, 0);
lean_inc(v_a_943_);
lean_dec(v_a_942_);
v_snd_944_ = lean_ctor_get(v_a_943_, 1);
lean_inc(v_snd_944_);
lean_dec(v_a_943_);
v___x_945_ = lean_box(0);
v___x_946_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0(v_id_915_, v_danglingDot_916_, v_declName_914_, v___x_945_, v_snd_944_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
lean_dec(v_id_915_);
if (lean_obj_tag(v___x_946_) == 0)
{
lean_object* v_a_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_963_; 
v_a_947_ = lean_ctor_get(v___x_946_, 0);
v_isSharedCheck_963_ = !lean_is_exclusive(v___x_946_);
if (v_isSharedCheck_963_ == 0)
{
v___x_949_ = v___x_946_;
v_isShared_950_ = v_isSharedCheck_963_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_a_947_);
lean_dec(v___x_946_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_963_;
goto v_resetjp_948_;
}
v_resetjp_948_:
{
lean_object* v_a_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_962_; 
v_a_951_ = lean_ctor_get(v_a_947_, 0);
v_isSharedCheck_962_ = !lean_is_exclusive(v_a_947_);
if (v_isSharedCheck_962_ == 0)
{
v___x_953_ = v_a_947_;
v_isShared_954_ = v_isSharedCheck_962_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_a_951_);
lean_dec(v_a_947_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_962_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v_snd_955_; lean_object* v___x_957_; 
v_snd_955_ = lean_ctor_get(v_a_951_, 1);
lean_inc(v_snd_955_);
lean_dec(v_a_951_);
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 0, v_snd_955_);
v___x_957_ = v___x_953_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_snd_955_);
v___x_957_ = v_reuseFailAlloc_961_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
lean_object* v___x_959_; 
if (v_isShared_950_ == 0)
{
lean_ctor_set(v___x_949_, 0, v___x_957_);
v___x_959_ = v___x_949_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v___x_957_);
v___x_959_ = v_reuseFailAlloc_960_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
return v___x_959_;
}
}
}
}
}
else
{
lean_object* v_a_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_971_; 
v_a_964_ = lean_ctor_get(v___x_946_, 0);
v_isSharedCheck_971_ = !lean_is_exclusive(v___x_946_);
if (v_isSharedCheck_971_ == 0)
{
v___x_966_ = v___x_946_;
v_isShared_967_ = v_isSharedCheck_971_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_a_964_);
lean_dec(v___x_946_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_971_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
lean_object* v___x_969_; 
if (v_isShared_967_ == 0)
{
v___x_969_ = v___x_966_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_a_964_);
v___x_969_ = v_reuseFailAlloc_970_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
return v___x_969_;
}
}
}
}
else
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec(v_id_915_);
lean_dec(v_declName_914_);
v_a_972_ = lean_ctor_get(v___x_941_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_941_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_941_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_941_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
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
}
else
{
lean_object* v_a_980_; lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_987_; 
lean_dec(v_openDecls_931_);
lean_dec(v_id_915_);
lean_dec(v_declName_914_);
v_a_980_ = lean_ctor_get(v___x_935_, 0);
v_isSharedCheck_987_ = !lean_is_exclusive(v___x_935_);
if (v_isSharedCheck_987_ == 0)
{
v___x_982_ = v___x_935_;
v_isShared_983_ = v_isSharedCheck_987_;
goto v_resetjp_981_;
}
else
{
lean_inc(v_a_980_);
lean_dec(v___x_935_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_987_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
lean_object* v___x_985_; 
if (v_isShared_983_ == 0)
{
v___x_985_ = v___x_982_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v_a_980_);
v___x_985_ = v_reuseFailAlloc_986_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
return v___x_985_;
}
}
}
v___jp_925_:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_927_, 0, v_a_926_);
v___x_928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
return v___x_928_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___boxed(lean_object* v_ctx_988_, lean_object* v_declName_989_, lean_object* v_id_990_, lean_object* v_danglingDot_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_){
_start:
{
uint8_t v_danglingDot_boxed_1000_; lean_object* v_res_1001_; 
v_danglingDot_boxed_1000_ = lean_unbox(v_danglingDot_991_);
v_res_1001_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(v_ctx_988_, v_declName_989_, v_id_990_, v_danglingDot_boxed_1000_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_, v_a_997_, v_a_998_);
lean_dec(v_a_998_);
lean_dec_ref(v_a_997_);
lean_dec(v_a_996_);
lean_dec_ref(v_a_995_);
lean_dec_ref(v_a_994_);
lean_dec(v_a_993_);
lean_dec_ref(v_a_992_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1(lean_object* v_declName_1002_, lean_object* v_id_1003_, uint8_t v_danglingDot_1004_, lean_object* v_as_1005_, lean_object* v_as_x27_1006_, lean_object* v_b_1007_, lean_object* v_a_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(v_declName_1002_, v_id_1003_, v_danglingDot_1004_, v_as_1005_, v_as_x27_1006_, v_b_1007_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___boxed(lean_object* v_declName_1019_, lean_object* v_id_1020_, lean_object* v_danglingDot_1021_, lean_object* v_as_1022_, lean_object* v_as_x27_1023_, lean_object* v_b_1024_, lean_object* v_a_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
uint8_t v_danglingDot_boxed_1035_; lean_object* v_res_1036_; 
v_danglingDot_boxed_1035_ = lean_unbox(v_danglingDot_1021_);
v_res_1036_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1(v_declName_1019_, v_id_1020_, v_danglingDot_boxed_1035_, v_as_1022_, v_as_x27_1023_, v_b_1024_, v_a_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
lean_dec(v_as_x27_1023_);
lean_dec(v_as_1022_);
lean_dec(v_id_1020_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1(lean_object* v_declName_1037_, lean_object* v_id_1038_, uint8_t v_danglingDot_1039_, lean_object* v_as_1040_, lean_object* v_as_x27_1041_, lean_object* v_b_1042_, lean_object* v_a_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_){
_start:
{
lean_object* v___x_1053_; 
v___x_1053_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_1037_, v_id_1038_, v_danglingDot_1039_, v_as_x27_1041_, v_b_1042_, v___y_1044_, v___y_1051_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___boxed(lean_object* v_declName_1054_, lean_object* v_id_1055_, lean_object* v_danglingDot_1056_, lean_object* v_as_1057_, lean_object* v_as_x27_1058_, lean_object* v_b_1059_, lean_object* v_a_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
uint8_t v_danglingDot_boxed_1070_; lean_object* v_res_1071_; 
v_danglingDot_boxed_1070_ = lean_unbox(v_danglingDot_1056_);
v_res_1071_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1(v_declName_1054_, v_id_1055_, v_danglingDot_boxed_1070_, v_as_1057_, v_as_x27_1058_, v_b_1059_, v_a_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1063_);
lean_dec_ref(v___y_1062_);
lean_dec(v_as_x27_1058_);
lean_dec(v_as_1057_);
lean_dec(v_id_1055_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(lean_object* v___x_1072_, lean_object* v_ctx_1073_, lean_object* v_id_1074_, uint8_t v_danglingDot_1075_, lean_object* v_a_1076_, lean_object* v_b_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
lean_object* v_a_1087_; lean_object* v_it_1091_; lean_object* v___x_1094_; lean_object* v_it_1096_; lean_object* v_fst_1097_; lean_object* v_it_1122_; lean_object* v_fst_1123_; 
v___x_1094_ = lean_box(0);
if (lean_obj_tag(v_a_1076_) == 0)
{
lean_object* v_a_1125_; lean_object* v_a_1126_; lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1193_; 
v_a_1125_ = lean_ctor_get(v_a_1076_, 0);
v_a_1126_ = lean_ctor_get(v_a_1076_, 1);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_a_1076_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1128_ = v_a_1076_;
v_isShared_1129_ = v_isSharedCheck_1193_;
goto v_resetjp_1127_;
}
else
{
lean_inc(v_a_1126_);
lean_inc(v_a_1125_);
lean_dec(v_a_1076_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1193_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v_it_1131_; lean_object* v_it_u2082_1136_; 
v_it_u2082_1136_ = lean_ctor_get(v_a_1125_, 1);
lean_inc(v_it_u2082_1136_);
if (lean_obj_tag(v_it_u2082_1136_) == 0)
{
lean_object* v_it_u2081_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1161_; 
v_it_u2081_1137_ = lean_ctor_get(v_a_1125_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_a_1125_);
if (v_isSharedCheck_1161_ == 0)
{
lean_object* v_unused_1162_; 
v_unused_1162_ = lean_ctor_get(v_a_1125_, 1);
lean_dec(v_unused_1162_);
v___x_1139_ = v_a_1125_;
v_isShared_1140_ = v_isSharedCheck_1161_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_it_u2081_1137_);
lean_dec(v_a_1125_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1161_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
lean_object* v_array_1141_; lean_object* v_pos_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1160_; 
v_array_1141_ = lean_ctor_get(v_it_u2081_1137_, 0);
v_pos_1142_ = lean_ctor_get(v_it_u2081_1137_, 1);
v_isSharedCheck_1160_ = !lean_is_exclusive(v_it_u2081_1137_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1144_ = v_it_u2081_1137_;
v_isShared_1145_ = v_isSharedCheck_1160_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_pos_1142_);
lean_inc(v_array_1141_);
lean_dec(v_it_u2081_1137_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1160_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v___x_1146_; uint8_t v___x_1147_; 
v___x_1146_ = lean_array_get_size(v_array_1141_);
v___x_1147_ = lean_nat_dec_lt(v_pos_1142_, v___x_1146_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; 
lean_del_object(v___x_1144_);
lean_dec(v_pos_1142_);
lean_dec_ref(v_array_1141_);
lean_del_object(v___x_1139_);
lean_del_object(v___x_1128_);
v___x_1148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1148_, 0, v_a_1126_);
v_a_1076_ = v___x_1148_;
goto _start;
}
else
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1153_; 
v___x_1150_ = lean_unsigned_to_nat(1u);
v___x_1151_ = lean_nat_add(v_pos_1142_, v___x_1150_);
lean_inc_ref(v_array_1141_);
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 1, v___x_1151_);
v___x_1153_ = v___x_1144_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_array_1141_);
lean_ctor_set(v_reuseFailAlloc_1159_, 1, v___x_1151_);
v___x_1153_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1157_; 
v___x_1154_ = lean_array_fget(v_array_1141_, v_pos_1142_);
lean_dec(v_pos_1142_);
lean_dec_ref(v_array_1141_);
v___x_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 1, v___x_1155_);
lean_ctor_set(v___x_1139_, 0, v___x_1153_);
v___x_1157_ = v___x_1139_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v___x_1153_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v___x_1155_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
v_it_1131_ = v___x_1157_;
goto v___jp_1130_;
}
}
}
}
}
}
else
{
lean_object* v_val_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1192_; 
v_val_1163_ = lean_ctor_get(v_it_u2082_1136_, 0);
v_isSharedCheck_1192_ = !lean_is_exclusive(v_it_u2082_1136_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1165_ = v_it_u2082_1136_;
v_isShared_1166_ = v_isSharedCheck_1192_;
goto v_resetjp_1164_;
}
else
{
lean_inc(v_val_1163_);
lean_dec(v_it_u2082_1136_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1192_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
if (lean_obj_tag(v_val_1163_) == 0)
{
lean_object* v_it_u2081_1167_; lean_object* v___x_1169_; uint8_t v_isShared_1170_; uint8_t v_isSharedCheck_1175_; 
lean_del_object(v___x_1165_);
v_it_u2081_1167_ = lean_ctor_get(v_a_1125_, 0);
v_isSharedCheck_1175_ = !lean_is_exclusive(v_a_1125_);
if (v_isSharedCheck_1175_ == 0)
{
lean_object* v_unused_1176_; 
v_unused_1176_ = lean_ctor_get(v_a_1125_, 1);
lean_dec(v_unused_1176_);
v___x_1169_ = v_a_1125_;
v_isShared_1170_ = v_isSharedCheck_1175_;
goto v_resetjp_1168_;
}
else
{
lean_inc(v_it_u2081_1167_);
lean_dec(v_a_1125_);
v___x_1169_ = lean_box(0);
v_isShared_1170_ = v_isSharedCheck_1175_;
goto v_resetjp_1168_;
}
v_resetjp_1168_:
{
lean_object* v___x_1171_; lean_object* v___x_1173_; 
v___x_1171_ = lean_box(0);
if (v_isShared_1170_ == 0)
{
lean_ctor_set(v___x_1169_, 1, v___x_1171_);
v___x_1173_ = v___x_1169_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_it_u2081_1167_);
lean_ctor_set(v_reuseFailAlloc_1174_, 1, v___x_1171_);
v___x_1173_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
v_it_1131_ = v___x_1173_;
goto v___jp_1130_;
}
}
}
else
{
lean_object* v_it_u2081_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1190_; 
lean_del_object(v___x_1128_);
v_it_u2081_1177_ = lean_ctor_get(v_a_1125_, 0);
v_isSharedCheck_1190_ = !lean_is_exclusive(v_a_1125_);
if (v_isSharedCheck_1190_ == 0)
{
lean_object* v_unused_1191_; 
v_unused_1191_ = lean_ctor_get(v_a_1125_, 1);
lean_dec(v_unused_1191_);
v___x_1179_ = v_a_1125_;
v_isShared_1180_ = v_isSharedCheck_1190_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_it_u2081_1177_);
lean_dec(v_a_1125_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1190_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v_key_1181_; lean_object* v_tail_1182_; lean_object* v___x_1184_; 
v_key_1181_ = lean_ctor_get(v_val_1163_, 0);
lean_inc(v_key_1181_);
v_tail_1182_ = lean_ctor_get(v_val_1163_, 2);
lean_inc(v_tail_1182_);
lean_dec_ref_known(v_val_1163_, 3);
if (v_isShared_1166_ == 0)
{
lean_ctor_set(v___x_1165_, 0, v_tail_1182_);
v___x_1184_ = v___x_1165_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v_tail_1182_);
v___x_1184_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
lean_object* v___x_1186_; 
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1184_);
v___x_1186_ = v___x_1179_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_it_u2081_1177_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v___x_1184_);
v___x_1186_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
lean_object* v___x_1187_; 
v___x_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
lean_ctor_set(v___x_1187_, 1, v_a_1126_);
v_it_1096_ = v___x_1187_;
v_fst_1097_ = v_key_1181_;
goto v___jp_1095_;
}
}
}
}
}
}
v___jp_1130_:
{
lean_object* v___x_1133_; 
if (v_isShared_1129_ == 0)
{
lean_ctor_set(v___x_1128_, 0, v_it_1131_);
v___x_1133_ = v___x_1128_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_it_1131_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v_a_1126_);
v___x_1133_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
v_a_1076_ = v___x_1133_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1194_; 
v_a_1194_ = lean_ctor_get(v_a_1076_, 0);
lean_inc(v_a_1194_);
lean_dec_ref_known(v_a_1076_, 1);
switch(lean_obj_tag(v_a_1194_))
{
case 0:
{
lean_object* v___x_1195_; lean_object* v___x_1196_; 
lean_dec(v_id_1074_);
lean_dec_ref(v_ctx_1073_);
lean_dec_ref(v___x_1072_);
v___x_1195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1195_, 0, v_b_1077_);
v___x_1196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
return v___x_1196_;
}
case 1:
{
lean_object* v_a_1197_; lean_object* v_a_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1216_; 
v_a_1197_ = lean_ctor_get(v_a_1194_, 0);
v_a_1198_ = lean_ctor_get(v_a_1194_, 1);
v_isSharedCheck_1216_ = !lean_is_exclusive(v_a_1194_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1200_ = v_a_1194_;
v_isShared_1201_ = v_isSharedCheck_1216_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_a_1198_);
lean_inc(v_a_1197_);
lean_dec(v_a_1194_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1216_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v_start_1202_; lean_object* v_stop_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v_start_1202_ = lean_ctor_get(v_a_1197_, 1);
v_stop_1203_ = lean_ctor_get(v_a_1197_, 2);
v___x_1204_ = lean_unsigned_to_nat(0u);
v___x_1205_ = lean_nat_sub(v_stop_1203_, v_start_1202_);
v___x_1206_ = lean_nat_dec_lt(v___x_1204_, v___x_1205_);
lean_dec(v___x_1205_);
if (v___x_1206_ == 0)
{
lean_del_object(v___x_1200_);
lean_dec_ref(v_a_1197_);
v_it_1091_ = v_a_1198_;
goto v___jp_1090_;
}
else
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v_z_1210_; 
v___x_1207_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_a_1197_);
v___x_1208_ = l_Subarray_drop___redArg(v_a_1197_, v___x_1207_);
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 0, v___x_1208_);
v_z_1210_ = v___x_1200_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v___x_1208_);
lean_ctor_set(v_reuseFailAlloc_1215_, 1, v_a_1198_);
v_z_1210_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
lean_object* v___x_1211_; 
v___x_1211_ = l_Subarray_get___redArg(v_a_1197_, v___x_1204_);
lean_dec_ref(v_a_1197_);
switch(lean_obj_tag(v___x_1211_))
{
case 0:
{
lean_object* v_key_1212_; 
v_key_1212_ = lean_ctor_get(v___x_1211_, 0);
lean_inc(v_key_1212_);
lean_dec_ref_known(v___x_1211_, 2);
v_it_1122_ = v_z_1210_;
v_fst_1123_ = v_key_1212_;
goto v___jp_1121_;
}
case 1:
{
lean_object* v_node_1213_; lean_object* v___x_1214_; 
v_node_1213_ = lean_ctor_get(v___x_1211_, 0);
lean_inc(v_node_1213_);
lean_dec_ref_known(v___x_1211_, 1);
v___x_1214_ = l_Lean_PersistentHashMap_Zipper_prependNode___redArg(v_node_1213_, v_z_1210_);
v_it_1091_ = v___x_1214_;
goto v___jp_1090_;
}
default: 
{
v_it_1091_ = v_z_1210_;
goto v___jp_1090_;
}
}
}
}
}
}
default: 
{
lean_object* v_vals_1217_; lean_object* v_keys_1218_; lean_object* v_a_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1235_; 
v_vals_1217_ = lean_ctor_get(v_a_1194_, 1);
v_keys_1218_ = lean_ctor_get(v_a_1194_, 0);
v_a_1219_ = lean_ctor_get(v_a_1194_, 2);
v_isSharedCheck_1235_ = !lean_is_exclusive(v_a_1194_);
if (v_isSharedCheck_1235_ == 0)
{
v___x_1221_ = v_a_1194_;
v_isShared_1222_ = v_isSharedCheck_1235_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_a_1219_);
lean_inc(v_vals_1217_);
lean_inc(v_keys_1218_);
lean_dec(v_a_1194_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1235_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v_start_1223_; lean_object* v_stop_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
v_start_1223_ = lean_ctor_get(v_vals_1217_, 1);
v_stop_1224_ = lean_ctor_get(v_vals_1217_, 2);
v___x_1225_ = lean_unsigned_to_nat(0u);
v___x_1226_ = lean_nat_sub(v_stop_1224_, v_start_1223_);
v___x_1227_ = lean_nat_dec_lt(v___x_1225_, v___x_1226_);
lean_dec(v___x_1226_);
if (v___x_1227_ == 0)
{
lean_del_object(v___x_1221_);
lean_dec_ref(v_keys_1218_);
lean_dec_ref(v_vals_1217_);
v_it_1091_ = v_a_1219_;
goto v___jp_1090_;
}
else
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1232_; 
v___x_1228_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_keys_1218_);
v___x_1229_ = l_Subarray_drop___redArg(v_keys_1218_, v___x_1228_);
v___x_1230_ = l_Subarray_drop___redArg(v_vals_1217_, v___x_1228_);
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 1, v___x_1230_);
lean_ctor_set(v___x_1221_, 0, v___x_1229_);
v___x_1232_ = v___x_1221_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v___x_1229_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v___x_1230_);
lean_ctor_set(v_reuseFailAlloc_1234_, 2, v_a_1219_);
v___x_1232_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1233_; 
v___x_1233_ = l_Subarray_get___redArg(v_keys_1218_, v___x_1225_);
lean_dec_ref(v_keys_1218_);
v_it_1122_ = v___x_1232_;
v_fst_1123_ = v___x_1233_;
goto v___jp_1121_;
}
}
}
}
}
}
v___jp_1086_:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1088_, 0, v_a_1087_);
v___x_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
return v___x_1089_;
}
v___jp_1090_:
{
lean_object* v___x_1092_; 
v___x_1092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1092_, 0, v_it_1091_);
v_a_1076_ = v___x_1092_;
goto _start;
}
v___jp_1095_:
{
uint8_t v___x_1098_; 
v___x_1098_ = l_Lean_Name_isInternal(v_fst_1097_);
if (v___x_1098_ == 0)
{
uint8_t v___x_1099_; uint8_t v___x_1100_; 
v___x_1099_ = 1;
lean_inc(v_fst_1097_);
lean_inc_ref(v___x_1072_);
v___x_1100_ = l_Lean_Environment_contains(v___x_1072_, v_fst_1097_, v___x_1099_);
if (v___x_1100_ == 0)
{
lean_object* v___x_1101_; 
lean_inc(v_id_1074_);
lean_inc_ref(v_ctx_1073_);
v___x_1101_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(v_ctx_1073_, v_fst_1097_, v_id_1074_, v_danglingDot_1075_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
if (lean_obj_tag(v___x_1101_) == 0)
{
lean_object* v_a_1102_; 
v_a_1102_ = lean_ctor_get(v___x_1101_, 0);
lean_inc(v_a_1102_);
lean_dec_ref_known(v___x_1101_, 1);
if (lean_obj_tag(v_a_1102_) == 0)
{
lean_object* v_a_1103_; 
lean_dec_ref(v_it_1096_);
lean_dec(v_id_1074_);
lean_dec_ref(v_ctx_1073_);
lean_dec_ref(v___x_1072_);
v_a_1103_ = lean_ctor_get(v_a_1102_, 0);
lean_inc(v_a_1103_);
lean_dec_ref_known(v_a_1102_, 1);
v_a_1087_ = v_a_1103_;
goto v___jp_1086_;
}
else
{
lean_object* v_a_1104_; 
v_a_1104_ = lean_ctor_get(v_a_1102_, 0);
lean_inc(v_a_1104_);
lean_dec_ref_known(v_a_1102_, 1);
if (lean_obj_tag(v_a_1104_) == 0)
{
v_a_1076_ = v_it_1096_;
v_b_1077_ = v___x_1094_;
goto _start;
}
else
{
lean_object* v_val_1106_; lean_object* v___x_1107_; 
v_val_1106_ = lean_ctor_get(v_a_1104_, 0);
lean_inc(v_val_1106_);
lean_dec_ref_known(v_a_1104_, 1);
v___x_1107_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(v_val_1106_, v___y_1078_, v___y_1079_);
if (lean_obj_tag(v___x_1107_) == 0)
{
lean_object* v_a_1108_; 
v_a_1108_ = lean_ctor_get(v___x_1107_, 0);
lean_inc(v_a_1108_);
lean_dec_ref_known(v___x_1107_, 1);
if (lean_obj_tag(v_a_1108_) == 0)
{
lean_object* v_a_1109_; 
lean_dec_ref(v_it_1096_);
lean_dec(v_id_1074_);
lean_dec_ref(v_ctx_1073_);
lean_dec_ref(v___x_1072_);
v_a_1109_ = lean_ctor_get(v_a_1108_, 0);
lean_inc(v_a_1109_);
lean_dec_ref_known(v_a_1108_, 1);
v_a_1087_ = v_a_1109_;
goto v___jp_1086_;
}
else
{
lean_dec_ref_known(v_a_1108_, 1);
v_a_1076_ = v_it_1096_;
v_b_1077_ = v___x_1094_;
goto _start;
}
}
else
{
lean_dec_ref(v_it_1096_);
lean_dec(v_id_1074_);
lean_dec_ref(v_ctx_1073_);
lean_dec_ref(v___x_1072_);
return v___x_1107_;
}
}
}
}
else
{
lean_object* v_a_1111_; lean_object* v___x_1113_; uint8_t v_isShared_1114_; uint8_t v_isSharedCheck_1118_; 
lean_dec_ref(v_it_1096_);
lean_dec(v_id_1074_);
lean_dec_ref(v_ctx_1073_);
lean_dec_ref(v___x_1072_);
v_a_1111_ = lean_ctor_get(v___x_1101_, 0);
v_isSharedCheck_1118_ = !lean_is_exclusive(v___x_1101_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1113_ = v___x_1101_;
v_isShared_1114_ = v_isSharedCheck_1118_;
goto v_resetjp_1112_;
}
else
{
lean_inc(v_a_1111_);
lean_dec(v___x_1101_);
v___x_1113_ = lean_box(0);
v_isShared_1114_ = v_isSharedCheck_1118_;
goto v_resetjp_1112_;
}
v_resetjp_1112_:
{
lean_object* v___x_1116_; 
if (v_isShared_1114_ == 0)
{
v___x_1116_ = v___x_1113_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v_a_1111_);
v___x_1116_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
return v___x_1116_;
}
}
}
}
else
{
lean_dec(v_fst_1097_);
v_a_1076_ = v_it_1096_;
v_b_1077_ = v___x_1094_;
goto _start;
}
}
else
{
lean_dec(v_fst_1097_);
v_a_1076_ = v_it_1096_;
v_b_1077_ = v___x_1094_;
goto _start;
}
}
v___jp_1121_:
{
lean_object* v___x_1124_; 
v___x_1124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1124_, 0, v_it_1122_);
v_it_1096_ = v___x_1124_;
v_fst_1097_ = v_fst_1123_;
goto v___jp_1095_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg___boxed(lean_object* v___x_1236_, lean_object* v_ctx_1237_, lean_object* v_id_1238_, lean_object* v_danglingDot_1239_, lean_object* v_a_1240_, lean_object* v_b_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_){
_start:
{
uint8_t v_danglingDot_boxed_1250_; lean_object* v_res_1251_; 
v_danglingDot_boxed_1250_ = lean_unbox(v_danglingDot_1239_);
v_res_1251_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(v___x_1236_, v_ctx_1237_, v_id_1238_, v_danglingDot_boxed_1250_, v_a_1240_, v_b_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_);
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(lean_object* v_ctx_1252_, lean_object* v_id_1253_, uint8_t v_danglingDot_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_){
_start:
{
lean_object* v___x_1263_; lean_object* v_env_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1263_ = lean_st_ref_get(v_a_1261_);
v_env_1264_ = lean_ctor_get(v___x_1263_, 0);
lean_inc_ref_n(v_env_1264_, 2);
lean_dec(v___x_1263_);
v___x_1265_ = l_Lean_Environment_getNamespaces(v_env_1264_);
v___x_1266_ = lean_box(0);
v___x_1267_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(v_env_1264_, v_ctx_1252_, v_id_1253_, v_danglingDot_1254_, v___x_1265_, v___x_1266_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_);
if (lean_obj_tag(v___x_1267_) == 0)
{
lean_object* v_a_1268_; 
v_a_1268_ = lean_ctor_get(v___x_1267_, 0);
if (lean_obj_tag(v_a_1268_) == 0)
{
return v___x_1267_;
}
else
{
lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1276_; 
v_isSharedCheck_1276_ = !lean_is_exclusive(v___x_1267_);
if (v_isSharedCheck_1276_ == 0)
{
lean_object* v_unused_1277_; 
v_unused_1277_ = lean_ctor_get(v___x_1267_, 0);
lean_dec(v_unused_1277_);
v___x_1270_ = v___x_1267_;
v_isShared_1271_ = v_isSharedCheck_1276_;
goto v_resetjp_1269_;
}
else
{
lean_dec(v___x_1267_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1276_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v___x_1272_; lean_object* v___x_1274_; 
v___x_1272_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_1271_ == 0)
{
lean_ctor_set(v___x_1270_, 0, v___x_1272_);
v___x_1274_ = v___x_1270_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___x_1272_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
}
else
{
return v___x_1267_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces___boxed(lean_object* v_ctx_1278_, lean_object* v_id_1279_, lean_object* v_danglingDot_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_){
_start:
{
uint8_t v_danglingDot_boxed_1289_; lean_object* v_res_1290_; 
v_danglingDot_boxed_1289_ = lean_unbox(v_danglingDot_1280_);
v_res_1290_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_1278_, v_id_1279_, v_danglingDot_boxed_1289_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_);
lean_dec(v_a_1287_);
lean_dec_ref(v_a_1286_);
lean_dec(v_a_1285_);
lean_dec_ref(v_a_1284_);
lean_dec_ref(v_a_1283_);
lean_dec(v_a_1282_);
lean_dec_ref(v_a_1281_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0(lean_object* v___x_1291_, lean_object* v_ctx_1292_, lean_object* v_id_1293_, uint8_t v_danglingDot_1294_, lean_object* v_inst_1295_, lean_object* v_R_1296_, lean_object* v_a_1297_, lean_object* v_b_1298_, lean_object* v_c_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
lean_object* v___x_1308_; 
v___x_1308_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(v___x_1291_, v_ctx_1292_, v_id_1293_, v_danglingDot_1294_, v_a_1297_, v_b_1298_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___boxed(lean_object** _args){
lean_object* v___x_1309_ = _args[0];
lean_object* v_ctx_1310_ = _args[1];
lean_object* v_id_1311_ = _args[2];
lean_object* v_danglingDot_1312_ = _args[3];
lean_object* v_inst_1313_ = _args[4];
lean_object* v_R_1314_ = _args[5];
lean_object* v_a_1315_ = _args[6];
lean_object* v_b_1316_ = _args[7];
lean_object* v_c_1317_ = _args[8];
lean_object* v___y_1318_ = _args[9];
lean_object* v___y_1319_ = _args[10];
lean_object* v___y_1320_ = _args[11];
lean_object* v___y_1321_ = _args[12];
lean_object* v___y_1322_ = _args[13];
lean_object* v___y_1323_ = _args[14];
lean_object* v___y_1324_ = _args[15];
lean_object* v___y_1325_ = _args[16];
_start:
{
uint8_t v_danglingDot_boxed_1326_; lean_object* v_res_1327_; 
v_danglingDot_boxed_1326_ = lean_unbox(v_danglingDot_1312_);
v_res_1327_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0(v___x_1309_, v_ctx_1310_, v_id_1311_, v_danglingDot_boxed_1326_, v_inst_1313_, v_R_1314_, v_a_1315_, v_b_1316_, v_c_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_);
lean_dec(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(lean_object* v_n_1328_){
_start:
{
if (lean_obj_tag(v_n_1328_) == 2)
{
lean_object* v_pre_1329_; lean_object* v_i_1330_; lean_object* v___x_1331_; uint8_t v___x_1332_; 
v_pre_1329_ = lean_ctor_get(v_n_1328_, 0);
v_i_1330_ = lean_ctor_get(v_n_1328_, 1);
v___x_1331_ = lean_unsigned_to_nat(0u);
v___x_1332_ = lean_nat_dec_eq(v_i_1330_, v___x_1331_);
if (v___x_1332_ == 0)
{
lean_inc_ref(v_n_1328_);
return v_n_1328_;
}
else
{
uint8_t v___x_1333_; 
v___x_1333_ = l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go(v_pre_1329_);
if (v___x_1333_ == 0)
{
lean_inc_ref(v_n_1328_);
return v_n_1328_;
}
else
{
lean_object* v___x_1334_; 
v___x_1334_ = lean_box(0);
return v___x_1334_;
}
}
}
else
{
lean_inc(v_n_1328_);
return v_n_1328_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix___boxed(lean_object* v_n_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(v_n_1335_);
lean_dec(v_n_1335_);
return v_res_1336_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(lean_object* v_n_u2081_1337_, lean_object* v_n_u2082_1338_){
_start:
{
lean_object* v_n_u2081_1339_; lean_object* v_n_u2082_1340_; 
v_n_u2081_1339_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(v_n_u2081_1337_);
lean_dec(v_n_u2081_1337_);
v_n_u2082_1340_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(v_n_u2082_1338_);
lean_dec(v_n_u2082_1338_);
switch(lean_obj_tag(v_n_u2081_1339_))
{
case 0:
{
if (lean_obj_tag(v_n_u2082_1340_) == 0)
{
uint8_t v___x_1341_; 
v___x_1341_ = 1;
return v___x_1341_;
}
else
{
uint8_t v___x_1342_; 
lean_dec(v_n_u2082_1340_);
v___x_1342_ = 0;
return v___x_1342_;
}
}
case 1:
{
if (lean_obj_tag(v_n_u2082_1340_) == 1)
{
lean_object* v_pre_1343_; lean_object* v_str_1344_; lean_object* v_pre_1345_; lean_object* v_str_1346_; uint8_t v___x_1347_; 
v_pre_1343_ = lean_ctor_get(v_n_u2081_1339_, 0);
lean_inc(v_pre_1343_);
v_str_1344_ = lean_ctor_get(v_n_u2081_1339_, 1);
lean_inc_ref(v_str_1344_);
lean_dec_ref_known(v_n_u2081_1339_, 2);
v_pre_1345_ = lean_ctor_get(v_n_u2082_1340_, 0);
lean_inc(v_pre_1345_);
v_str_1346_ = lean_ctor_get(v_n_u2082_1340_, 1);
lean_inc_ref(v_str_1346_);
lean_dec_ref_known(v_n_u2082_1340_, 2);
v___x_1347_ = lean_string_compare(v_str_1344_, v_str_1346_);
lean_dec_ref(v_str_1346_);
lean_dec_ref(v_str_1344_);
if (v___x_1347_ == 1)
{
v_n_u2081_1337_ = v_pre_1343_;
v_n_u2082_1338_ = v_pre_1345_;
goto _start;
}
else
{
lean_dec(v_pre_1345_);
lean_dec(v_pre_1343_);
return v___x_1347_;
}
}
else
{
uint8_t v___x_1349_; 
lean_dec_ref_known(v_n_u2081_1339_, 2);
lean_dec(v_n_u2082_1340_);
v___x_1349_ = 2;
return v___x_1349_;
}
}
default: 
{
switch(lean_obj_tag(v_n_u2082_1340_))
{
case 0:
{
uint8_t v___x_1350_; 
lean_dec_ref_known(v_n_u2081_1339_, 2);
v___x_1350_ = 2;
return v___x_1350_;
}
case 1:
{
uint8_t v___x_1351_; 
lean_dec_ref_known(v_n_u2082_1340_, 2);
lean_dec_ref_known(v_n_u2081_1339_, 2);
v___x_1351_ = 0;
return v___x_1351_;
}
default: 
{
lean_object* v_pre_1352_; lean_object* v_i_1353_; lean_object* v_pre_1354_; lean_object* v_i_1355_; uint8_t v___x_1356_; 
v_pre_1352_ = lean_ctor_get(v_n_u2081_1339_, 0);
lean_inc(v_pre_1352_);
v_i_1353_ = lean_ctor_get(v_n_u2081_1339_, 1);
lean_inc(v_i_1353_);
lean_dec_ref_known(v_n_u2081_1339_, 2);
v_pre_1354_ = lean_ctor_get(v_n_u2082_1340_, 0);
lean_inc(v_pre_1354_);
v_i_1355_ = lean_ctor_get(v_n_u2082_1340_, 1);
lean_inc(v_i_1355_);
lean_dec_ref_known(v_n_u2082_1340_, 2);
v___x_1356_ = lean_nat_dec_lt(v_i_1353_, v_i_1355_);
if (v___x_1356_ == 0)
{
uint8_t v___x_1357_; 
v___x_1357_ = lean_nat_dec_eq(v_i_1353_, v_i_1355_);
lean_dec(v_i_1355_);
lean_dec(v_i_1353_);
if (v___x_1357_ == 0)
{
uint8_t v___x_1358_; 
lean_dec(v_pre_1354_);
lean_dec(v_pre_1352_);
v___x_1358_ = 2;
return v___x_1358_;
}
else
{
v_n_u2081_1337_ = v_pre_1352_;
v_n_u2082_1338_ = v_pre_1354_;
goto _start;
}
}
else
{
uint8_t v___x_1360_; 
lean_dec(v_i_1355_);
lean_dec(v_pre_1354_);
lean_dec(v_i_1353_);
lean_dec(v_pre_1352_);
v___x_1360_ = 0;
return v___x_1360_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate___boxed(lean_object* v_n_u2081_1361_, lean_object* v_n_u2082_1362_){
_start:
{
uint8_t v_res_1363_; lean_object* v_r_1364_; 
v_res_1363_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(v_n_u2081_1361_, v_n_u2082_1362_);
v_r_1364_ = lean_box(v_res_1363_);
return v_r_1364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray(lean_object* v_names_1366_){
_start:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1367_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray___closed__0));
v___x_1368_ = l_Std_TreeSet_ofArray___redArg(v_names_1366_, v___x_1367_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray___boxed(lean_object* v_names_1369_){
_start:
{
lean_object* v_res_1370_; 
v_res_1370_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray(v_names_1369_);
lean_dec_ref(v_names_1369_);
return v_res_1370_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(lean_object* v_k_1371_, lean_object* v_t_1372_){
_start:
{
if (lean_obj_tag(v_t_1372_) == 0)
{
lean_object* v_k_1373_; lean_object* v_l_1374_; lean_object* v_r_1375_; uint8_t v___x_1376_; 
v_k_1373_ = lean_ctor_get(v_t_1372_, 1);
lean_inc(v_k_1373_);
v_l_1374_ = lean_ctor_get(v_t_1372_, 3);
lean_inc(v_l_1374_);
v_r_1375_ = lean_ctor_get(v_t_1372_, 4);
lean_inc(v_r_1375_);
lean_dec_ref_known(v_t_1372_, 5);
lean_inc(v_k_1371_);
v___x_1376_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(v_k_1371_, v_k_1373_);
switch(v___x_1376_)
{
case 0:
{
lean_dec(v_r_1375_);
v_t_1372_ = v_l_1374_;
goto _start;
}
case 1:
{
uint8_t v___x_1378_; 
lean_dec(v_r_1375_);
lean_dec(v_l_1374_);
lean_dec(v_k_1371_);
v___x_1378_ = 1;
return v___x_1378_;
}
default: 
{
lean_dec(v_l_1374_);
v_t_1372_ = v_r_1375_;
goto _start;
}
}
}
else
{
uint8_t v___x_1380_; 
lean_dec(v_k_1371_);
v___x_1380_ = 0;
return v___x_1380_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg___boxed(lean_object* v_k_1381_, lean_object* v_t_1382_){
_start:
{
uint8_t v_res_1383_; lean_object* v_r_1384_; 
v_res_1383_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_k_1381_, v_t_1382_);
v_r_1384_ = lean_box(v_res_1383_);
return v_r_1384_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(lean_object* v_k_1385_, lean_object* v_v_1386_, lean_object* v_t_1387_){
_start:
{
if (lean_obj_tag(v_t_1387_) == 0)
{
lean_object* v_size_1388_; lean_object* v_k_1389_; lean_object* v_v_1390_; lean_object* v_l_1391_; lean_object* v_r_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1672_; 
v_size_1388_ = lean_ctor_get(v_t_1387_, 0);
v_k_1389_ = lean_ctor_get(v_t_1387_, 1);
v_v_1390_ = lean_ctor_get(v_t_1387_, 2);
v_l_1391_ = lean_ctor_get(v_t_1387_, 3);
v_r_1392_ = lean_ctor_get(v_t_1387_, 4);
v_isSharedCheck_1672_ = !lean_is_exclusive(v_t_1387_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1394_ = v_t_1387_;
v_isShared_1395_ = v_isSharedCheck_1672_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_r_1392_);
lean_inc(v_l_1391_);
lean_inc(v_v_1390_);
lean_inc(v_k_1389_);
lean_inc(v_size_1388_);
lean_dec(v_t_1387_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1672_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
uint8_t v___x_1396_; 
lean_inc(v_k_1389_);
lean_inc(v_k_1385_);
v___x_1396_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(v_k_1385_, v_k_1389_);
switch(v___x_1396_)
{
case 0:
{
lean_object* v_impl_1397_; lean_object* v___x_1398_; 
lean_dec(v_size_1388_);
v_impl_1397_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(v_k_1385_, v_v_1386_, v_l_1391_);
v___x_1398_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_1392_) == 0)
{
lean_object* v_size_1399_; lean_object* v_size_1400_; lean_object* v_k_1401_; lean_object* v_v_1402_; lean_object* v_l_1403_; lean_object* v_r_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; uint8_t v___x_1407_; 
v_size_1399_ = lean_ctor_get(v_r_1392_, 0);
v_size_1400_ = lean_ctor_get(v_impl_1397_, 0);
v_k_1401_ = lean_ctor_get(v_impl_1397_, 1);
v_v_1402_ = lean_ctor_get(v_impl_1397_, 2);
v_l_1403_ = lean_ctor_get(v_impl_1397_, 3);
v_r_1404_ = lean_ctor_get(v_impl_1397_, 4);
lean_inc(v_r_1404_);
v___x_1405_ = lean_unsigned_to_nat(3u);
v___x_1406_ = lean_nat_mul(v___x_1405_, v_size_1399_);
v___x_1407_ = lean_nat_dec_lt(v___x_1406_, v_size_1400_);
lean_dec(v___x_1406_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1411_; 
lean_dec(v_r_1404_);
v___x_1408_ = lean_nat_add(v___x_1398_, v_size_1400_);
v___x_1409_ = lean_nat_add(v___x_1408_, v_size_1399_);
lean_dec(v___x_1408_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 3, v_impl_1397_);
lean_ctor_set(v___x_1394_, 0, v___x_1409_);
v___x_1411_ = v___x_1394_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1412_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1412_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1412_, 4, v_r_1392_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
else
{
lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1478_; 
lean_inc(v_l_1403_);
lean_inc(v_v_1402_);
lean_inc(v_k_1401_);
lean_inc(v_size_1400_);
v_isSharedCheck_1478_ = !lean_is_exclusive(v_impl_1397_);
if (v_isSharedCheck_1478_ == 0)
{
lean_object* v_unused_1479_; lean_object* v_unused_1480_; lean_object* v_unused_1481_; lean_object* v_unused_1482_; lean_object* v_unused_1483_; 
v_unused_1479_ = lean_ctor_get(v_impl_1397_, 4);
lean_dec(v_unused_1479_);
v_unused_1480_ = lean_ctor_get(v_impl_1397_, 3);
lean_dec(v_unused_1480_);
v_unused_1481_ = lean_ctor_get(v_impl_1397_, 2);
lean_dec(v_unused_1481_);
v_unused_1482_ = lean_ctor_get(v_impl_1397_, 1);
lean_dec(v_unused_1482_);
v_unused_1483_ = lean_ctor_get(v_impl_1397_, 0);
lean_dec(v_unused_1483_);
v___x_1414_ = v_impl_1397_;
v_isShared_1415_ = v_isSharedCheck_1478_;
goto v_resetjp_1413_;
}
else
{
lean_dec(v_impl_1397_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1478_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v_size_1416_; lean_object* v_size_1417_; lean_object* v_k_1418_; lean_object* v_v_1419_; lean_object* v_l_1420_; lean_object* v_r_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; uint8_t v___x_1424_; 
v_size_1416_ = lean_ctor_get(v_l_1403_, 0);
v_size_1417_ = lean_ctor_get(v_r_1404_, 0);
v_k_1418_ = lean_ctor_get(v_r_1404_, 1);
v_v_1419_ = lean_ctor_get(v_r_1404_, 2);
v_l_1420_ = lean_ctor_get(v_r_1404_, 3);
v_r_1421_ = lean_ctor_get(v_r_1404_, 4);
v___x_1422_ = lean_unsigned_to_nat(2u);
v___x_1423_ = lean_nat_mul(v___x_1422_, v_size_1416_);
v___x_1424_ = lean_nat_dec_lt(v_size_1417_, v___x_1423_);
lean_dec(v___x_1423_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1453_; 
lean_inc(v_r_1421_);
lean_inc(v_l_1420_);
lean_inc(v_v_1419_);
lean_inc(v_k_1418_);
v_isSharedCheck_1453_ = !lean_is_exclusive(v_r_1404_);
if (v_isSharedCheck_1453_ == 0)
{
lean_object* v_unused_1454_; lean_object* v_unused_1455_; lean_object* v_unused_1456_; lean_object* v_unused_1457_; lean_object* v_unused_1458_; 
v_unused_1454_ = lean_ctor_get(v_r_1404_, 4);
lean_dec(v_unused_1454_);
v_unused_1455_ = lean_ctor_get(v_r_1404_, 3);
lean_dec(v_unused_1455_);
v_unused_1456_ = lean_ctor_get(v_r_1404_, 2);
lean_dec(v_unused_1456_);
v_unused_1457_ = lean_ctor_get(v_r_1404_, 1);
lean_dec(v_unused_1457_);
v_unused_1458_ = lean_ctor_get(v_r_1404_, 0);
lean_dec(v_unused_1458_);
v___x_1426_ = v_r_1404_;
v_isShared_1427_ = v_isSharedCheck_1453_;
goto v_resetjp_1425_;
}
else
{
lean_dec(v_r_1404_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1453_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___x_1441_; lean_object* v___y_1443_; 
v___x_1428_ = lean_nat_add(v___x_1398_, v_size_1400_);
lean_dec(v_size_1400_);
v___x_1429_ = lean_nat_add(v___x_1428_, v_size_1399_);
lean_dec(v___x_1428_);
v___x_1441_ = lean_nat_add(v___x_1398_, v_size_1416_);
if (lean_obj_tag(v_l_1420_) == 0)
{
lean_object* v_size_1451_; 
v_size_1451_ = lean_ctor_get(v_l_1420_, 0);
lean_inc(v_size_1451_);
v___y_1443_ = v_size_1451_;
goto v___jp_1442_;
}
else
{
lean_object* v___x_1452_; 
v___x_1452_ = lean_unsigned_to_nat(0u);
v___y_1443_ = v___x_1452_;
goto v___jp_1442_;
}
v___jp_1430_:
{
lean_object* v___x_1434_; lean_object* v___x_1436_; 
v___x_1434_ = lean_nat_add(v___y_1431_, v___y_1433_);
lean_dec(v___y_1433_);
lean_dec(v___y_1431_);
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 4, v_r_1392_);
lean_ctor_set(v___x_1426_, 3, v_r_1421_);
lean_ctor_set(v___x_1426_, 2, v_v_1390_);
lean_ctor_set(v___x_1426_, 1, v_k_1389_);
lean_ctor_set(v___x_1426_, 0, v___x_1434_);
v___x_1436_ = v___x_1426_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1434_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1440_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1440_, 3, v_r_1421_);
lean_ctor_set(v_reuseFailAlloc_1440_, 4, v_r_1392_);
v___x_1436_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
lean_object* v___x_1438_; 
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 4, v___x_1436_);
lean_ctor_set(v___x_1414_, 3, v___y_1432_);
lean_ctor_set(v___x_1414_, 2, v_v_1419_);
lean_ctor_set(v___x_1414_, 1, v_k_1418_);
lean_ctor_set(v___x_1414_, 0, v___x_1429_);
v___x_1438_ = v___x_1414_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v_k_1418_);
lean_ctor_set(v_reuseFailAlloc_1439_, 2, v_v_1419_);
lean_ctor_set(v_reuseFailAlloc_1439_, 3, v___y_1432_);
lean_ctor_set(v_reuseFailAlloc_1439_, 4, v___x_1436_);
v___x_1438_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
return v___x_1438_;
}
}
}
v___jp_1442_:
{
lean_object* v___x_1444_; lean_object* v___x_1446_; 
v___x_1444_ = lean_nat_add(v___x_1441_, v___y_1443_);
lean_dec(v___y_1443_);
lean_dec(v___x_1441_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_l_1420_);
lean_ctor_set(v___x_1394_, 3, v_l_1403_);
lean_ctor_set(v___x_1394_, 2, v_v_1402_);
lean_ctor_set(v___x_1394_, 1, v_k_1401_);
lean_ctor_set(v___x_1394_, 0, v___x_1444_);
v___x_1446_ = v___x_1394_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1450_; 
v_reuseFailAlloc_1450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1450_, 0, v___x_1444_);
lean_ctor_set(v_reuseFailAlloc_1450_, 1, v_k_1401_);
lean_ctor_set(v_reuseFailAlloc_1450_, 2, v_v_1402_);
lean_ctor_set(v_reuseFailAlloc_1450_, 3, v_l_1403_);
lean_ctor_set(v_reuseFailAlloc_1450_, 4, v_l_1420_);
v___x_1446_ = v_reuseFailAlloc_1450_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
lean_object* v___x_1447_; 
v___x_1447_ = lean_nat_add(v___x_1398_, v_size_1399_);
if (lean_obj_tag(v_r_1421_) == 0)
{
lean_object* v_size_1448_; 
v_size_1448_ = lean_ctor_get(v_r_1421_, 0);
lean_inc(v_size_1448_);
v___y_1431_ = v___x_1447_;
v___y_1432_ = v___x_1446_;
v___y_1433_ = v_size_1448_;
goto v___jp_1430_;
}
else
{
lean_object* v___x_1449_; 
v___x_1449_ = lean_unsigned_to_nat(0u);
v___y_1431_ = v___x_1447_;
v___y_1432_ = v___x_1446_;
v___y_1433_ = v___x_1449_;
goto v___jp_1430_;
}
}
}
}
}
else
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1464_; 
lean_del_object(v___x_1394_);
v___x_1459_ = lean_nat_add(v___x_1398_, v_size_1400_);
lean_dec(v_size_1400_);
v___x_1460_ = lean_nat_add(v___x_1459_, v_size_1399_);
lean_dec(v___x_1459_);
v___x_1461_ = lean_nat_add(v___x_1398_, v_size_1399_);
v___x_1462_ = lean_nat_add(v___x_1461_, v_size_1417_);
lean_dec(v___x_1461_);
lean_inc_ref(v_r_1392_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 4, v_r_1392_);
lean_ctor_set(v___x_1414_, 3, v_r_1404_);
lean_ctor_set(v___x_1414_, 2, v_v_1390_);
lean_ctor_set(v___x_1414_, 1, v_k_1389_);
lean_ctor_set(v___x_1414_, 0, v___x_1462_);
v___x_1464_ = v___x_1414_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1462_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1477_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1477_, 3, v_r_1404_);
lean_ctor_set(v_reuseFailAlloc_1477_, 4, v_r_1392_);
v___x_1464_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1471_; 
v_isSharedCheck_1471_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1471_ == 0)
{
lean_object* v_unused_1472_; lean_object* v_unused_1473_; lean_object* v_unused_1474_; lean_object* v_unused_1475_; lean_object* v_unused_1476_; 
v_unused_1472_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1472_);
v_unused_1473_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1473_);
v_unused_1474_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1474_);
v_unused_1475_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1475_);
v_unused_1476_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1476_);
v___x_1466_ = v_r_1392_;
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
else
{
lean_dec(v_r_1392_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1469_; 
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 4, v___x_1464_);
lean_ctor_set(v___x_1466_, 3, v_l_1403_);
lean_ctor_set(v___x_1466_, 2, v_v_1402_);
lean_ctor_set(v___x_1466_, 1, v_k_1401_);
lean_ctor_set(v___x_1466_, 0, v___x_1460_);
v___x_1469_ = v___x_1466_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_k_1401_);
lean_ctor_set(v_reuseFailAlloc_1470_, 2, v_v_1402_);
lean_ctor_set(v_reuseFailAlloc_1470_, 3, v_l_1403_);
lean_ctor_set(v_reuseFailAlloc_1470_, 4, v___x_1464_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1484_; 
v_l_1484_ = lean_ctor_get(v_impl_1397_, 3);
if (lean_obj_tag(v_l_1484_) == 0)
{
lean_object* v_r_1485_; lean_object* v_k_1486_; lean_object* v_v_1487_; lean_object* v___x_1489_; uint8_t v_isShared_1490_; uint8_t v_isSharedCheck_1498_; 
lean_inc_ref(v_l_1484_);
v_r_1485_ = lean_ctor_get(v_impl_1397_, 4);
v_k_1486_ = lean_ctor_get(v_impl_1397_, 1);
v_v_1487_ = lean_ctor_get(v_impl_1397_, 2);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_impl_1397_);
if (v_isSharedCheck_1498_ == 0)
{
lean_object* v_unused_1499_; lean_object* v_unused_1500_; 
v_unused_1499_ = lean_ctor_get(v_impl_1397_, 3);
lean_dec(v_unused_1499_);
v_unused_1500_ = lean_ctor_get(v_impl_1397_, 0);
lean_dec(v_unused_1500_);
v___x_1489_ = v_impl_1397_;
v_isShared_1490_ = v_isSharedCheck_1498_;
goto v_resetjp_1488_;
}
else
{
lean_inc(v_r_1485_);
lean_inc(v_v_1487_);
lean_inc(v_k_1486_);
lean_dec(v_impl_1397_);
v___x_1489_ = lean_box(0);
v_isShared_1490_ = v_isSharedCheck_1498_;
goto v_resetjp_1488_;
}
v_resetjp_1488_:
{
lean_object* v___x_1491_; lean_object* v___x_1493_; 
v___x_1491_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1485_);
if (v_isShared_1490_ == 0)
{
lean_ctor_set(v___x_1489_, 3, v_r_1485_);
lean_ctor_set(v___x_1489_, 2, v_v_1390_);
lean_ctor_set(v___x_1489_, 1, v_k_1389_);
lean_ctor_set(v___x_1489_, 0, v___x_1398_);
v___x_1493_ = v___x_1489_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1497_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1497_, 3, v_r_1485_);
lean_ctor_set(v_reuseFailAlloc_1497_, 4, v_r_1485_);
v___x_1493_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
lean_object* v___x_1495_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1493_);
lean_ctor_set(v___x_1394_, 3, v_l_1484_);
lean_ctor_set(v___x_1394_, 2, v_v_1487_);
lean_ctor_set(v___x_1394_, 1, v_k_1486_);
lean_ctor_set(v___x_1394_, 0, v___x_1491_);
v___x_1495_ = v___x_1394_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v___x_1491_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_k_1486_);
lean_ctor_set(v_reuseFailAlloc_1496_, 2, v_v_1487_);
lean_ctor_set(v_reuseFailAlloc_1496_, 3, v_l_1484_);
lean_ctor_set(v_reuseFailAlloc_1496_, 4, v___x_1493_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
else
{
lean_object* v_r_1501_; 
v_r_1501_ = lean_ctor_get(v_impl_1397_, 4);
lean_inc(v_r_1501_);
if (lean_obj_tag(v_r_1501_) == 0)
{
lean_object* v_k_1502_; lean_object* v_v_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1526_; 
lean_inc(v_l_1484_);
v_k_1502_ = lean_ctor_get(v_impl_1397_, 1);
v_v_1503_ = lean_ctor_get(v_impl_1397_, 2);
v_isSharedCheck_1526_ = !lean_is_exclusive(v_impl_1397_);
if (v_isSharedCheck_1526_ == 0)
{
lean_object* v_unused_1527_; lean_object* v_unused_1528_; lean_object* v_unused_1529_; 
v_unused_1527_ = lean_ctor_get(v_impl_1397_, 4);
lean_dec(v_unused_1527_);
v_unused_1528_ = lean_ctor_get(v_impl_1397_, 3);
lean_dec(v_unused_1528_);
v_unused_1529_ = lean_ctor_get(v_impl_1397_, 0);
lean_dec(v_unused_1529_);
v___x_1505_ = v_impl_1397_;
v_isShared_1506_ = v_isSharedCheck_1526_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_v_1503_);
lean_inc(v_k_1502_);
lean_dec(v_impl_1397_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1526_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v_k_1507_; lean_object* v_v_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1522_; 
v_k_1507_ = lean_ctor_get(v_r_1501_, 1);
v_v_1508_ = lean_ctor_get(v_r_1501_, 2);
v_isSharedCheck_1522_ = !lean_is_exclusive(v_r_1501_);
if (v_isSharedCheck_1522_ == 0)
{
lean_object* v_unused_1523_; lean_object* v_unused_1524_; lean_object* v_unused_1525_; 
v_unused_1523_ = lean_ctor_get(v_r_1501_, 4);
lean_dec(v_unused_1523_);
v_unused_1524_ = lean_ctor_get(v_r_1501_, 3);
lean_dec(v_unused_1524_);
v_unused_1525_ = lean_ctor_get(v_r_1501_, 0);
lean_dec(v_unused_1525_);
v___x_1510_ = v_r_1501_;
v_isShared_1511_ = v_isSharedCheck_1522_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_v_1508_);
lean_inc(v_k_1507_);
lean_dec(v_r_1501_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1522_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v___x_1512_; lean_object* v___x_1514_; 
v___x_1512_ = lean_unsigned_to_nat(3u);
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 4, v_l_1484_);
lean_ctor_set(v___x_1510_, 3, v_l_1484_);
lean_ctor_set(v___x_1510_, 2, v_v_1503_);
lean_ctor_set(v___x_1510_, 1, v_k_1502_);
lean_ctor_set(v___x_1510_, 0, v___x_1398_);
v___x_1514_ = v___x_1510_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1521_, 1, v_k_1502_);
lean_ctor_set(v_reuseFailAlloc_1521_, 2, v_v_1503_);
lean_ctor_set(v_reuseFailAlloc_1521_, 3, v_l_1484_);
lean_ctor_set(v_reuseFailAlloc_1521_, 4, v_l_1484_);
v___x_1514_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
lean_object* v___x_1516_; 
if (v_isShared_1506_ == 0)
{
lean_ctor_set(v___x_1505_, 4, v_l_1484_);
lean_ctor_set(v___x_1505_, 2, v_v_1390_);
lean_ctor_set(v___x_1505_, 1, v_k_1389_);
lean_ctor_set(v___x_1505_, 0, v___x_1398_);
v___x_1516_ = v___x_1505_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1520_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1520_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1520_, 3, v_l_1484_);
lean_ctor_set(v_reuseFailAlloc_1520_, 4, v_l_1484_);
v___x_1516_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
lean_object* v___x_1518_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1516_);
lean_ctor_set(v___x_1394_, 3, v___x_1514_);
lean_ctor_set(v___x_1394_, 2, v_v_1508_);
lean_ctor_set(v___x_1394_, 1, v_k_1507_);
lean_ctor_set(v___x_1394_, 0, v___x_1512_);
v___x_1518_ = v___x_1394_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v___x_1512_);
lean_ctor_set(v_reuseFailAlloc_1519_, 1, v_k_1507_);
lean_ctor_set(v_reuseFailAlloc_1519_, 2, v_v_1508_);
lean_ctor_set(v_reuseFailAlloc_1519_, 3, v___x_1514_);
lean_ctor_set(v_reuseFailAlloc_1519_, 4, v___x_1516_);
v___x_1518_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
return v___x_1518_;
}
}
}
}
}
}
else
{
lean_object* v___x_1530_; lean_object* v___x_1532_; 
v___x_1530_ = lean_unsigned_to_nat(2u);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_1501_);
lean_ctor_set(v___x_1394_, 3, v_impl_1397_);
lean_ctor_set(v___x_1394_, 0, v___x_1530_);
v___x_1532_ = v___x_1394_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___x_1530_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1533_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1533_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1533_, 4, v_r_1501_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1535_; 
lean_dec(v_v_1390_);
lean_dec(v_k_1389_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 2, v_v_1386_);
lean_ctor_set(v___x_1394_, 1, v_k_1385_);
v___x_1535_ = v___x_1394_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v_size_1388_);
lean_ctor_set(v_reuseFailAlloc_1536_, 1, v_k_1385_);
lean_ctor_set(v_reuseFailAlloc_1536_, 2, v_v_1386_);
lean_ctor_set(v_reuseFailAlloc_1536_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1536_, 4, v_r_1392_);
v___x_1535_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
return v___x_1535_;
}
}
default: 
{
lean_object* v_impl_1537_; lean_object* v___x_1538_; 
lean_dec(v_size_1388_);
v_impl_1537_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(v_k_1385_, v_v_1386_, v_r_1392_);
v___x_1538_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_1391_) == 0)
{
lean_object* v_size_1539_; lean_object* v_size_1540_; lean_object* v_k_1541_; lean_object* v_v_1542_; lean_object* v_l_1543_; lean_object* v_r_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; uint8_t v___x_1547_; 
v_size_1539_ = lean_ctor_get(v_l_1391_, 0);
v_size_1540_ = lean_ctor_get(v_impl_1537_, 0);
v_k_1541_ = lean_ctor_get(v_impl_1537_, 1);
v_v_1542_ = lean_ctor_get(v_impl_1537_, 2);
v_l_1543_ = lean_ctor_get(v_impl_1537_, 3);
lean_inc(v_l_1543_);
v_r_1544_ = lean_ctor_get(v_impl_1537_, 4);
v___x_1545_ = lean_unsigned_to_nat(3u);
v___x_1546_ = lean_nat_mul(v___x_1545_, v_size_1539_);
v___x_1547_ = lean_nat_dec_lt(v___x_1546_, v_size_1540_);
lean_dec(v___x_1546_);
if (v___x_1547_ == 0)
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1551_; 
lean_dec(v_l_1543_);
v___x_1548_ = lean_nat_add(v___x_1538_, v_size_1539_);
v___x_1549_ = lean_nat_add(v___x_1548_, v_size_1540_);
lean_dec(v___x_1548_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_impl_1537_);
lean_ctor_set(v___x_1394_, 0, v___x_1549_);
v___x_1551_ = v___x_1394_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v___x_1549_);
lean_ctor_set(v_reuseFailAlloc_1552_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1552_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1552_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1552_, 4, v_impl_1537_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
else
{
lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1616_; 
lean_inc(v_r_1544_);
lean_inc(v_v_1542_);
lean_inc(v_k_1541_);
lean_inc(v_size_1540_);
v_isSharedCheck_1616_ = !lean_is_exclusive(v_impl_1537_);
if (v_isSharedCheck_1616_ == 0)
{
lean_object* v_unused_1617_; lean_object* v_unused_1618_; lean_object* v_unused_1619_; lean_object* v_unused_1620_; lean_object* v_unused_1621_; 
v_unused_1617_ = lean_ctor_get(v_impl_1537_, 4);
lean_dec(v_unused_1617_);
v_unused_1618_ = lean_ctor_get(v_impl_1537_, 3);
lean_dec(v_unused_1618_);
v_unused_1619_ = lean_ctor_get(v_impl_1537_, 2);
lean_dec(v_unused_1619_);
v_unused_1620_ = lean_ctor_get(v_impl_1537_, 1);
lean_dec(v_unused_1620_);
v_unused_1621_ = lean_ctor_get(v_impl_1537_, 0);
lean_dec(v_unused_1621_);
v___x_1554_ = v_impl_1537_;
v_isShared_1555_ = v_isSharedCheck_1616_;
goto v_resetjp_1553_;
}
else
{
lean_dec(v_impl_1537_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1616_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v_size_1556_; lean_object* v_k_1557_; lean_object* v_v_1558_; lean_object* v_l_1559_; lean_object* v_r_1560_; lean_object* v_size_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; uint8_t v___x_1564_; 
v_size_1556_ = lean_ctor_get(v_l_1543_, 0);
v_k_1557_ = lean_ctor_get(v_l_1543_, 1);
v_v_1558_ = lean_ctor_get(v_l_1543_, 2);
v_l_1559_ = lean_ctor_get(v_l_1543_, 3);
v_r_1560_ = lean_ctor_get(v_l_1543_, 4);
v_size_1561_ = lean_ctor_get(v_r_1544_, 0);
v___x_1562_ = lean_unsigned_to_nat(2u);
v___x_1563_ = lean_nat_mul(v___x_1562_, v_size_1561_);
v___x_1564_ = lean_nat_dec_lt(v_size_1556_, v___x_1563_);
lean_dec(v___x_1563_);
if (v___x_1564_ == 0)
{
lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1592_; 
lean_inc(v_r_1560_);
lean_inc(v_l_1559_);
lean_inc(v_v_1558_);
lean_inc(v_k_1557_);
v_isSharedCheck_1592_ = !lean_is_exclusive(v_l_1543_);
if (v_isSharedCheck_1592_ == 0)
{
lean_object* v_unused_1593_; lean_object* v_unused_1594_; lean_object* v_unused_1595_; lean_object* v_unused_1596_; lean_object* v_unused_1597_; 
v_unused_1593_ = lean_ctor_get(v_l_1543_, 4);
lean_dec(v_unused_1593_);
v_unused_1594_ = lean_ctor_get(v_l_1543_, 3);
lean_dec(v_unused_1594_);
v_unused_1595_ = lean_ctor_get(v_l_1543_, 2);
lean_dec(v_unused_1595_);
v_unused_1596_ = lean_ctor_get(v_l_1543_, 1);
lean_dec(v_unused_1596_);
v_unused_1597_ = lean_ctor_get(v_l_1543_, 0);
lean_dec(v_unused_1597_);
v___x_1566_ = v_l_1543_;
v_isShared_1567_ = v_isSharedCheck_1592_;
goto v_resetjp_1565_;
}
else
{
lean_dec(v_l_1543_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1592_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___y_1582_; 
v___x_1568_ = lean_nat_add(v___x_1538_, v_size_1539_);
v___x_1569_ = lean_nat_add(v___x_1568_, v_size_1540_);
lean_dec(v_size_1540_);
if (lean_obj_tag(v_l_1559_) == 0)
{
lean_object* v_size_1590_; 
v_size_1590_ = lean_ctor_get(v_l_1559_, 0);
lean_inc(v_size_1590_);
v___y_1582_ = v_size_1590_;
goto v___jp_1581_;
}
else
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_unsigned_to_nat(0u);
v___y_1582_ = v___x_1591_;
goto v___jp_1581_;
}
v___jp_1570_:
{
lean_object* v___x_1574_; lean_object* v___x_1576_; 
v___x_1574_ = lean_nat_add(v___y_1571_, v___y_1573_);
lean_dec(v___y_1573_);
lean_dec(v___y_1571_);
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 4, v_r_1544_);
lean_ctor_set(v___x_1566_, 3, v_r_1560_);
lean_ctor_set(v___x_1566_, 2, v_v_1542_);
lean_ctor_set(v___x_1566_, 1, v_k_1541_);
lean_ctor_set(v___x_1566_, 0, v___x_1574_);
v___x_1576_ = v___x_1566_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v___x_1574_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v_k_1541_);
lean_ctor_set(v_reuseFailAlloc_1580_, 2, v_v_1542_);
lean_ctor_set(v_reuseFailAlloc_1580_, 3, v_r_1560_);
lean_ctor_set(v_reuseFailAlloc_1580_, 4, v_r_1544_);
v___x_1576_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
lean_object* v___x_1578_; 
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v___x_1576_);
lean_ctor_set(v___x_1554_, 3, v___y_1572_);
lean_ctor_set(v___x_1554_, 2, v_v_1558_);
lean_ctor_set(v___x_1554_, 1, v_k_1557_);
lean_ctor_set(v___x_1554_, 0, v___x_1569_);
v___x_1578_ = v___x_1554_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v___x_1569_);
lean_ctor_set(v_reuseFailAlloc_1579_, 1, v_k_1557_);
lean_ctor_set(v_reuseFailAlloc_1579_, 2, v_v_1558_);
lean_ctor_set(v_reuseFailAlloc_1579_, 3, v___y_1572_);
lean_ctor_set(v_reuseFailAlloc_1579_, 4, v___x_1576_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
return v___x_1578_;
}
}
}
v___jp_1581_:
{
lean_object* v___x_1583_; lean_object* v___x_1585_; 
v___x_1583_ = lean_nat_add(v___x_1568_, v___y_1582_);
lean_dec(v___y_1582_);
lean_dec(v___x_1568_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_l_1559_);
lean_ctor_set(v___x_1394_, 0, v___x_1583_);
v___x_1585_ = v___x_1394_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v___x_1583_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1589_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1589_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1589_, 4, v_l_1559_);
v___x_1585_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
lean_object* v___x_1586_; 
v___x_1586_ = lean_nat_add(v___x_1538_, v_size_1561_);
if (lean_obj_tag(v_r_1560_) == 0)
{
lean_object* v_size_1587_; 
v_size_1587_ = lean_ctor_get(v_r_1560_, 0);
lean_inc(v_size_1587_);
v___y_1571_ = v___x_1586_;
v___y_1572_ = v___x_1585_;
v___y_1573_ = v_size_1587_;
goto v___jp_1570_;
}
else
{
lean_object* v___x_1588_; 
v___x_1588_ = lean_unsigned_to_nat(0u);
v___y_1571_ = v___x_1586_;
v___y_1572_ = v___x_1585_;
v___y_1573_ = v___x_1588_;
goto v___jp_1570_;
}
}
}
}
}
else
{
lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1602_; 
lean_del_object(v___x_1394_);
v___x_1598_ = lean_nat_add(v___x_1538_, v_size_1539_);
v___x_1599_ = lean_nat_add(v___x_1598_, v_size_1540_);
lean_dec(v_size_1540_);
v___x_1600_ = lean_nat_add(v___x_1598_, v_size_1556_);
lean_dec(v___x_1598_);
lean_inc_ref(v_l_1391_);
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v_l_1543_);
lean_ctor_set(v___x_1554_, 3, v_l_1391_);
lean_ctor_set(v___x_1554_, 2, v_v_1390_);
lean_ctor_set(v___x_1554_, 1, v_k_1389_);
lean_ctor_set(v___x_1554_, 0, v___x_1600_);
v___x_1602_ = v___x_1554_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1615_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1615_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1615_, 4, v_l_1543_);
v___x_1602_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1609_; 
v_isSharedCheck_1609_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1609_ == 0)
{
lean_object* v_unused_1610_; lean_object* v_unused_1611_; lean_object* v_unused_1612_; lean_object* v_unused_1613_; lean_object* v_unused_1614_; 
v_unused_1610_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1610_);
v_unused_1611_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1611_);
v_unused_1612_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1612_);
v_unused_1613_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1613_);
v_unused_1614_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1614_);
v___x_1604_ = v_l_1391_;
v_isShared_1605_ = v_isSharedCheck_1609_;
goto v_resetjp_1603_;
}
else
{
lean_dec(v_l_1391_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1609_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v___x_1607_; 
if (v_isShared_1605_ == 0)
{
lean_ctor_set(v___x_1604_, 4, v_r_1544_);
lean_ctor_set(v___x_1604_, 3, v___x_1602_);
lean_ctor_set(v___x_1604_, 2, v_v_1542_);
lean_ctor_set(v___x_1604_, 1, v_k_1541_);
lean_ctor_set(v___x_1604_, 0, v___x_1599_);
v___x_1607_ = v___x_1604_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v___x_1599_);
lean_ctor_set(v_reuseFailAlloc_1608_, 1, v_k_1541_);
lean_ctor_set(v_reuseFailAlloc_1608_, 2, v_v_1542_);
lean_ctor_set(v_reuseFailAlloc_1608_, 3, v___x_1602_);
lean_ctor_set(v_reuseFailAlloc_1608_, 4, v_r_1544_);
v___x_1607_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
return v___x_1607_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1622_; 
v_l_1622_ = lean_ctor_get(v_impl_1537_, 3);
lean_inc(v_l_1622_);
if (lean_obj_tag(v_l_1622_) == 0)
{
lean_object* v_r_1623_; lean_object* v_k_1624_; lean_object* v_v_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1648_; 
v_r_1623_ = lean_ctor_get(v_impl_1537_, 4);
v_k_1624_ = lean_ctor_get(v_impl_1537_, 1);
v_v_1625_ = lean_ctor_get(v_impl_1537_, 2);
v_isSharedCheck_1648_ = !lean_is_exclusive(v_impl_1537_);
if (v_isSharedCheck_1648_ == 0)
{
lean_object* v_unused_1649_; lean_object* v_unused_1650_; 
v_unused_1649_ = lean_ctor_get(v_impl_1537_, 3);
lean_dec(v_unused_1649_);
v_unused_1650_ = lean_ctor_get(v_impl_1537_, 0);
lean_dec(v_unused_1650_);
v___x_1627_ = v_impl_1537_;
v_isShared_1628_ = v_isSharedCheck_1648_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_r_1623_);
lean_inc(v_v_1625_);
lean_inc(v_k_1624_);
lean_dec(v_impl_1537_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1648_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v_k_1629_; lean_object* v_v_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1644_; 
v_k_1629_ = lean_ctor_get(v_l_1622_, 1);
v_v_1630_ = lean_ctor_get(v_l_1622_, 2);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_l_1622_);
if (v_isSharedCheck_1644_ == 0)
{
lean_object* v_unused_1645_; lean_object* v_unused_1646_; lean_object* v_unused_1647_; 
v_unused_1645_ = lean_ctor_get(v_l_1622_, 4);
lean_dec(v_unused_1645_);
v_unused_1646_ = lean_ctor_get(v_l_1622_, 3);
lean_dec(v_unused_1646_);
v_unused_1647_ = lean_ctor_get(v_l_1622_, 0);
lean_dec(v_unused_1647_);
v___x_1632_ = v_l_1622_;
v_isShared_1633_ = v_isSharedCheck_1644_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_v_1630_);
lean_inc(v_k_1629_);
lean_dec(v_l_1622_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1644_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v___x_1634_; lean_object* v___x_1636_; 
v___x_1634_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1623_, 2);
if (v_isShared_1633_ == 0)
{
lean_ctor_set(v___x_1632_, 4, v_r_1623_);
lean_ctor_set(v___x_1632_, 3, v_r_1623_);
lean_ctor_set(v___x_1632_, 2, v_v_1390_);
lean_ctor_set(v___x_1632_, 1, v_k_1389_);
lean_ctor_set(v___x_1632_, 0, v___x_1538_);
v___x_1636_ = v___x_1632_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v___x_1538_);
lean_ctor_set(v_reuseFailAlloc_1643_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1643_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1643_, 3, v_r_1623_);
lean_ctor_set(v_reuseFailAlloc_1643_, 4, v_r_1623_);
v___x_1636_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
lean_object* v___x_1638_; 
lean_inc(v_r_1623_);
if (v_isShared_1628_ == 0)
{
lean_ctor_set(v___x_1627_, 3, v_r_1623_);
lean_ctor_set(v___x_1627_, 0, v___x_1538_);
v___x_1638_ = v___x_1627_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v___x_1538_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v_k_1624_);
lean_ctor_set(v_reuseFailAlloc_1642_, 2, v_v_1625_);
lean_ctor_set(v_reuseFailAlloc_1642_, 3, v_r_1623_);
lean_ctor_set(v_reuseFailAlloc_1642_, 4, v_r_1623_);
v___x_1638_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
lean_object* v___x_1640_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1638_);
lean_ctor_set(v___x_1394_, 3, v___x_1636_);
lean_ctor_set(v___x_1394_, 2, v_v_1630_);
lean_ctor_set(v___x_1394_, 1, v_k_1629_);
lean_ctor_set(v___x_1394_, 0, v___x_1634_);
v___x_1640_ = v___x_1394_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v_k_1629_);
lean_ctor_set(v_reuseFailAlloc_1641_, 2, v_v_1630_);
lean_ctor_set(v_reuseFailAlloc_1641_, 3, v___x_1636_);
lean_ctor_set(v_reuseFailAlloc_1641_, 4, v___x_1638_);
v___x_1640_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
return v___x_1640_;
}
}
}
}
}
}
else
{
lean_object* v_r_1651_; 
v_r_1651_ = lean_ctor_get(v_impl_1537_, 4);
lean_inc(v_r_1651_);
if (lean_obj_tag(v_r_1651_) == 0)
{
lean_object* v_k_1652_; lean_object* v_v_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1664_; 
v_k_1652_ = lean_ctor_get(v_impl_1537_, 1);
v_v_1653_ = lean_ctor_get(v_impl_1537_, 2);
v_isSharedCheck_1664_ = !lean_is_exclusive(v_impl_1537_);
if (v_isSharedCheck_1664_ == 0)
{
lean_object* v_unused_1665_; lean_object* v_unused_1666_; lean_object* v_unused_1667_; 
v_unused_1665_ = lean_ctor_get(v_impl_1537_, 4);
lean_dec(v_unused_1665_);
v_unused_1666_ = lean_ctor_get(v_impl_1537_, 3);
lean_dec(v_unused_1666_);
v_unused_1667_ = lean_ctor_get(v_impl_1537_, 0);
lean_dec(v_unused_1667_);
v___x_1655_ = v_impl_1537_;
v_isShared_1656_ = v_isSharedCheck_1664_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_v_1653_);
lean_inc(v_k_1652_);
lean_dec(v_impl_1537_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1664_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1657_; lean_object* v___x_1659_; 
v___x_1657_ = lean_unsigned_to_nat(3u);
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 4, v_l_1622_);
lean_ctor_set(v___x_1655_, 2, v_v_1390_);
lean_ctor_set(v___x_1655_, 1, v_k_1389_);
lean_ctor_set(v___x_1655_, 0, v___x_1538_);
v___x_1659_ = v___x_1655_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1538_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1663_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1663_, 3, v_l_1622_);
lean_ctor_set(v_reuseFailAlloc_1663_, 4, v_l_1622_);
v___x_1659_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_object* v___x_1661_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_1651_);
lean_ctor_set(v___x_1394_, 3, v___x_1659_);
lean_ctor_set(v___x_1394_, 2, v_v_1653_);
lean_ctor_set(v___x_1394_, 1, v_k_1652_);
lean_ctor_set(v___x_1394_, 0, v___x_1657_);
v___x_1661_ = v___x_1394_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1657_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_k_1652_);
lean_ctor_set(v_reuseFailAlloc_1662_, 2, v_v_1653_);
lean_ctor_set(v_reuseFailAlloc_1662_, 3, v___x_1659_);
lean_ctor_set(v_reuseFailAlloc_1662_, 4, v_r_1651_);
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
else
{
lean_object* v___x_1668_; lean_object* v___x_1670_; 
v___x_1668_ = lean_unsigned_to_nat(2u);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_impl_1537_);
lean_ctor_set(v___x_1394_, 3, v_r_1651_);
lean_ctor_set(v___x_1394_, 0, v___x_1668_);
v___x_1670_ = v___x_1394_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1668_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v_r_1651_);
lean_ctor_set(v_reuseFailAlloc_1671_, 4, v_impl_1537_);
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
}
}
}
}
else
{
lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1673_ = lean_unsigned_to_nat(1u);
v___x_1674_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1673_);
lean_ctor_set(v___x_1674_, 1, v_k_1385_);
lean_ctor_set(v___x_1674_, 2, v_v_1386_);
lean_ctor_set(v___x_1674_, 3, v_t_1387_);
lean_ctor_set(v___x_1674_, 4, v_t_1387_);
return v___x_1674_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(lean_object* v_as_1675_, size_t v_sz_1676_, size_t v_i_1677_, lean_object* v_b_1678_){
_start:
{
lean_object* v___y_1681_; uint8_t v___x_1685_; 
v___x_1685_ = lean_usize_dec_lt(v_i_1677_, v_sz_1676_);
if (v___x_1685_ == 0)
{
lean_object* v___x_1686_; 
v___x_1686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1686_, 0, v_b_1678_);
return v___x_1686_;
}
else
{
lean_object* v_a_1687_; uint8_t v___x_1688_; 
v_a_1687_ = lean_array_uget_borrowed(v_as_1675_, v_i_1677_);
lean_inc(v_b_1678_);
lean_inc(v_a_1687_);
v___x_1688_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_a_1687_, v_b_1678_);
if (v___x_1688_ == 0)
{
lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___x_1689_ = lean_box(0);
lean_inc(v_a_1687_);
v___x_1690_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(v_a_1687_, v___x_1689_, v_b_1678_);
v___y_1681_ = v___x_1690_;
goto v___jp_1680_;
}
else
{
v___y_1681_ = v_b_1678_;
goto v___jp_1680_;
}
}
v___jp_1680_:
{
size_t v___x_1682_; size_t v___x_1683_; 
v___x_1682_ = ((size_t)1ULL);
v___x_1683_ = lean_usize_add(v_i_1677_, v___x_1682_);
v_i_1677_ = v___x_1683_;
v_b_1678_ = v___y_1681_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg___boxed(lean_object* v_as_1691_, lean_object* v_sz_1692_, lean_object* v_i_1693_, lean_object* v_b_1694_, lean_object* v___y_1695_){
_start:
{
size_t v_sz_boxed_1696_; size_t v_i_boxed_1697_; lean_object* v_res_1698_; 
v_sz_boxed_1696_ = lean_unbox_usize(v_sz_1692_);
lean_dec(v_sz_1692_);
v_i_boxed_1697_ = lean_unbox_usize(v_i_1693_);
lean_dec(v_i_1693_);
v_res_1698_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(v_as_1691_, v_sz_boxed_1696_, v_i_boxed_1697_, v_b_1694_);
lean_dec_ref(v_as_1691_);
return v_res_1698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet(lean_object* v_type_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_){
_start:
{
lean_object* v_set_1705_; lean_object* v___x_1706_; 
v_set_1705_ = lean_box(1);
v___x_1706_ = l_Lean_Server_Completion_getDotCompletionTypeNames(v_type_1699_, v_a_1700_, v_a_1701_, v_a_1702_, v_a_1703_);
if (lean_obj_tag(v___x_1706_) == 0)
{
lean_object* v_a_1707_; size_t v_sz_1708_; size_t v___x_1709_; lean_object* v___x_1710_; 
v_a_1707_ = lean_ctor_get(v___x_1706_, 0);
lean_inc(v_a_1707_);
lean_dec_ref_known(v___x_1706_, 1);
v_sz_1708_ = lean_array_size(v_a_1707_);
v___x_1709_ = ((size_t)0ULL);
v___x_1710_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(v_a_1707_, v_sz_1708_, v___x_1709_, v_set_1705_);
lean_dec(v_a_1707_);
return v___x_1710_;
}
else
{
lean_object* v_a_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1718_; 
v_a_1711_ = lean_ctor_get(v___x_1706_, 0);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1706_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1713_ = v___x_1706_;
v_isShared_1714_ = v_isSharedCheck_1718_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_a_1711_);
lean_dec(v___x_1706_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1718_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1716_; 
if (v_isShared_1714_ == 0)
{
v___x_1716_ = v___x_1713_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v_a_1711_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
return v___x_1716_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet___boxed(lean_object* v_type_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_){
_start:
{
lean_object* v_res_1725_; 
v_res_1725_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet(v_type_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_);
lean_dec(v_a_1723_);
lean_dec_ref(v_a_1722_);
lean_dec(v_a_1721_);
lean_dec_ref(v_a_1720_);
return v_res_1725_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0(lean_object* v_00_u03b2_1726_, lean_object* v_k_1727_, lean_object* v_t_1728_){
_start:
{
uint8_t v___x_1729_; 
v___x_1729_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_k_1727_, v_t_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___boxed(lean_object* v_00_u03b2_1730_, lean_object* v_k_1731_, lean_object* v_t_1732_){
_start:
{
uint8_t v_res_1733_; lean_object* v_r_1734_; 
v_res_1733_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0(v_00_u03b2_1730_, v_k_1731_, v_t_1732_);
v_r_1734_ = lean_box(v_res_1733_);
return v_r_1734_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1(lean_object* v_00_u03b2_1735_, lean_object* v_k_1736_, lean_object* v_v_1737_, lean_object* v_t_1738_, lean_object* v_hl_1739_){
_start:
{
lean_object* v___x_1740_; 
v___x_1740_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(v_k_1736_, v_v_1737_, v_t_1738_);
return v___x_1740_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2(lean_object* v_as_1741_, size_t v_sz_1742_, size_t v_i_1743_, lean_object* v_b_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_){
_start:
{
lean_object* v___x_1750_; 
v___x_1750_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(v_as_1741_, v_sz_1742_, v_i_1743_, v_b_1744_);
return v___x_1750_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___boxed(lean_object* v_as_1751_, lean_object* v_sz_1752_, lean_object* v_i_1753_, lean_object* v_b_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_){
_start:
{
size_t v_sz_boxed_1760_; size_t v_i_boxed_1761_; lean_object* v_res_1762_; 
v_sz_boxed_1760_ = lean_unbox_usize(v_sz_1752_);
lean_dec(v_sz_1752_);
v_i_boxed_1761_ = lean_unbox_usize(v_i_1753_);
lean_dec(v_i_1753_);
v_res_1762_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2(v_as_1751_, v_sz_boxed_1760_, v_i_boxed_1761_, v_b_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
lean_dec(v___y_1756_);
lean_dec_ref(v___y_1755_);
lean_dec_ref(v_as_1751_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf(lean_object* v_e_1763_, lean_object* v_declName_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_){
_start:
{
uint8_t v___y_1771_; uint8_t v___y_1793_; lean_object* v___x_1796_; 
v___x_1796_ = l_Lean_Expr_getAppFn(v_e_1763_);
if (lean_obj_tag(v___x_1796_) == 4)
{
lean_object* v_declName_1797_; lean_object* v___x_1798_; 
v_declName_1797_ = lean_ctor_get(v___x_1796_, 0);
lean_inc_n(v_declName_1797_, 2);
lean_dec_ref_known(v___x_1796_, 2);
v___x_1798_ = l_Lean_privateToUserName_x3f(v_declName_1797_);
if (lean_obj_tag(v___x_1798_) == 0)
{
uint8_t v___x_1799_; 
v___x_1799_ = lean_name_eq(v_declName_1797_, v_declName_1764_);
lean_dec(v_declName_1797_);
v___y_1793_ = v___x_1799_;
goto v___jp_1792_;
}
else
{
lean_object* v_val_1800_; uint8_t v___x_1801_; 
lean_dec(v_declName_1797_);
v_val_1800_ = lean_ctor_get(v___x_1798_, 0);
lean_inc(v_val_1800_);
lean_dec_ref_known(v___x_1798_, 1);
v___x_1801_ = lean_name_eq(v_val_1800_, v_declName_1764_);
lean_dec(v_val_1800_);
v___y_1793_ = v___x_1801_;
goto v___jp_1792_;
}
}
else
{
uint8_t v___x_1802_; 
lean_dec_ref(v___x_1796_);
v___x_1802_ = 0;
v___y_1771_ = v___x_1802_;
goto v___jp_1770_;
}
v___jp_1770_:
{
lean_object* v___x_1772_; 
v___x_1772_ = l_Lean_Server_Completion_unfoldDefinitionGuarded_x3f(v_e_1763_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
if (lean_obj_tag(v___x_1772_) == 0)
{
lean_object* v_a_1773_; lean_object* v___x_1775_; uint8_t v_isShared_1776_; uint8_t v_isSharedCheck_1783_; 
v_a_1773_ = lean_ctor_get(v___x_1772_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v___x_1772_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1775_ = v___x_1772_;
v_isShared_1776_ = v_isSharedCheck_1783_;
goto v_resetjp_1774_;
}
else
{
lean_inc(v_a_1773_);
lean_dec(v___x_1772_);
v___x_1775_ = lean_box(0);
v_isShared_1776_ = v_isSharedCheck_1783_;
goto v_resetjp_1774_;
}
v_resetjp_1774_:
{
if (lean_obj_tag(v_a_1773_) == 0)
{
lean_object* v___x_1777_; lean_object* v___x_1779_; 
v___x_1777_ = lean_box(v___y_1771_);
if (v_isShared_1776_ == 0)
{
lean_ctor_set(v___x_1775_, 0, v___x_1777_);
v___x_1779_ = v___x_1775_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v___x_1777_);
v___x_1779_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
return v___x_1779_;
}
}
else
{
lean_object* v_val_1781_; 
lean_del_object(v___x_1775_);
v_val_1781_ = lean_ctor_get(v_a_1773_, 0);
lean_inc(v_val_1781_);
lean_dec_ref_known(v_a_1773_, 1);
v_e_1763_ = v_val_1781_;
goto _start;
}
}
}
else
{
lean_object* v_a_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1791_; 
v_a_1784_ = lean_ctor_get(v___x_1772_, 0);
v_isSharedCheck_1791_ = !lean_is_exclusive(v___x_1772_);
if (v_isSharedCheck_1791_ == 0)
{
v___x_1786_ = v___x_1772_;
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_a_1784_);
lean_dec(v___x_1772_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v___x_1789_; 
if (v_isShared_1787_ == 0)
{
v___x_1789_ = v___x_1786_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1790_; 
v_reuseFailAlloc_1790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1790_, 0, v_a_1784_);
v___x_1789_ = v_reuseFailAlloc_1790_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
return v___x_1789_;
}
}
}
}
v___jp_1792_:
{
if (v___y_1793_ == 0)
{
v___y_1771_ = v___y_1793_;
goto v___jp_1770_;
}
else
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
lean_dec_ref(v_e_1763_);
v___x_1794_ = lean_box(v___y_1793_);
v___x_1795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1794_);
return v___x_1795_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf___boxed(lean_object* v_e_1803_, lean_object* v_declName_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_){
_start:
{
lean_object* v_res_1810_; 
v_res_1810_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf(v_e_1803_, v_declName_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_);
lean_dec(v_a_1808_);
lean_dec_ref(v_a_1807_);
lean_dec(v_a_1806_);
lean_dec_ref(v_a_1805_);
lean_dec(v_declName_1804_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0(lean_object* v_k_1811_, lean_object* v_b_1812_, lean_object* v_c_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_){
_start:
{
lean_object* v___x_1819_; 
lean_inc(v___y_1817_);
lean_inc_ref(v___y_1816_);
lean_inc(v___y_1815_);
lean_inc_ref(v___y_1814_);
v___x_1819_ = lean_apply_7(v_k_1811_, v_b_1812_, v_c_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, lean_box(0));
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0___boxed(lean_object* v_k_1820_, lean_object* v_b_1821_, lean_object* v_c_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_){
_start:
{
lean_object* v_res_1828_; 
v_res_1828_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0(v_k_1820_, v_b_1821_, v_c_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_);
lean_dec(v___y_1826_);
lean_dec_ref(v___y_1825_);
lean_dec(v___y_1824_);
lean_dec_ref(v___y_1823_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(lean_object* v_type_1829_, lean_object* v_k_1830_, uint8_t v_cleanupAnnotations_1831_, uint8_t v_whnfType_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_){
_start:
{
lean_object* v___f_1838_; lean_object* v___x_1839_; 
v___f_1838_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1838_, 0, v_k_1830_);
v___x_1839_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_1829_, v___f_1838_, v_cleanupAnnotations_1831_, v_whnfType_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_);
if (lean_obj_tag(v___x_1839_) == 0)
{
lean_object* v_a_1840_; lean_object* v___x_1842_; uint8_t v_isShared_1843_; uint8_t v_isSharedCheck_1847_; 
v_a_1840_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1847_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1847_ == 0)
{
v___x_1842_ = v___x_1839_;
v_isShared_1843_ = v_isSharedCheck_1847_;
goto v_resetjp_1841_;
}
else
{
lean_inc(v_a_1840_);
lean_dec(v___x_1839_);
v___x_1842_ = lean_box(0);
v_isShared_1843_ = v_isSharedCheck_1847_;
goto v_resetjp_1841_;
}
v_resetjp_1841_:
{
lean_object* v___x_1845_; 
if (v_isShared_1843_ == 0)
{
v___x_1845_ = v___x_1842_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v_a_1840_);
v___x_1845_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
return v___x_1845_;
}
}
}
else
{
lean_object* v_a_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1855_; 
v_a_1848_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1850_ = v___x_1839_;
v_isShared_1851_ = v_isSharedCheck_1855_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_a_1848_);
lean_dec(v___x_1839_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1855_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1853_; 
if (v_isShared_1851_ == 0)
{
v___x_1853_ = v___x_1850_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v_a_1848_);
v___x_1853_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
return v___x_1853_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___boxed(lean_object* v_type_1856_, lean_object* v_k_1857_, lean_object* v_cleanupAnnotations_1858_, lean_object* v_whnfType_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1865_; uint8_t v_whnfType_boxed_1866_; lean_object* v_res_1867_; 
v_cleanupAnnotations_boxed_1865_ = lean_unbox(v_cleanupAnnotations_1858_);
v_whnfType_boxed_1866_ = lean_unbox(v_whnfType_1859_);
v_res_1867_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(v_type_1856_, v_k_1857_, v_cleanupAnnotations_boxed_1865_, v_whnfType_boxed_1866_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_);
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
return v_res_1867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1(lean_object* v_00_u03b1_1868_, lean_object* v_type_1869_, lean_object* v_k_1870_, uint8_t v_cleanupAnnotations_1871_, uint8_t v_whnfType_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_){
_start:
{
lean_object* v___x_1878_; 
v___x_1878_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(v_type_1869_, v_k_1870_, v_cleanupAnnotations_1871_, v_whnfType_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___boxed(lean_object* v_00_u03b1_1879_, lean_object* v_type_1880_, lean_object* v_k_1881_, lean_object* v_cleanupAnnotations_1882_, lean_object* v_whnfType_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1889_; uint8_t v_whnfType_boxed_1890_; lean_object* v_res_1891_; 
v_cleanupAnnotations_boxed_1889_ = lean_unbox(v_cleanupAnnotations_1882_);
v_whnfType_boxed_1890_ = lean_unbox(v_whnfType_1883_);
v_res_1891_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1(v_00_u03b1_1879_, v_type_1880_, v_k_1881_, v_cleanupAnnotations_boxed_1889_, v_whnfType_boxed_1890_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0(lean_object* v_typeName_1895_, lean_object* v_as_1896_, size_t v_sz_1897_, size_t v_i_1898_, lean_object* v_b_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_){
_start:
{
uint8_t v___x_1905_; 
v___x_1905_ = lean_usize_dec_lt(v_i_1898_, v_sz_1897_);
if (v___x_1905_ == 0)
{
lean_object* v___x_1906_; 
v___x_1906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1906_, 0, v_b_1899_);
return v___x_1906_;
}
else
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v_a_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
lean_dec_ref(v_b_1899_);
v___x_1907_ = lean_box(0);
v___x_1908_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0));
v_a_1909_ = lean_array_uget_borrowed(v_as_1896_, v_i_1898_);
v___x_1910_ = l_Lean_Expr_fvarId_x21(v_a_1909_);
v___x_1911_ = l_Lean_FVarId_getDecl___redArg(v___x_1910_, v___y_1900_, v___y_1902_, v___y_1903_);
if (lean_obj_tag(v___x_1911_) == 0)
{
lean_object* v_a_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v_a_1912_ = lean_ctor_get(v___x_1911_, 0);
lean_inc(v_a_1912_);
lean_dec_ref_known(v___x_1911_, 1);
v___x_1913_ = l_Lean_LocalDecl_type(v_a_1912_);
lean_dec(v_a_1912_);
v___x_1914_ = l_Lean_Expr_consumeMData(v___x_1913_);
lean_dec_ref(v___x_1913_);
v___x_1915_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf(v___x_1914_, v_typeName_1895_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_);
if (lean_obj_tag(v___x_1915_) == 0)
{
lean_object* v_a_1916_; lean_object* v___x_1918_; uint8_t v_isShared_1919_; uint8_t v_isSharedCheck_1929_; 
v_a_1916_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_1929_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1918_ = v___x_1915_;
v_isShared_1919_ = v_isSharedCheck_1929_;
goto v_resetjp_1917_;
}
else
{
lean_inc(v_a_1916_);
lean_dec(v___x_1915_);
v___x_1918_ = lean_box(0);
v_isShared_1919_ = v_isSharedCheck_1929_;
goto v_resetjp_1917_;
}
v_resetjp_1917_:
{
uint8_t v___x_1920_; 
v___x_1920_ = lean_unbox(v_a_1916_);
if (v___x_1920_ == 0)
{
size_t v___x_1921_; size_t v___x_1922_; 
lean_del_object(v___x_1918_);
lean_dec(v_a_1916_);
v___x_1921_ = ((size_t)1ULL);
v___x_1922_ = lean_usize_add(v_i_1898_, v___x_1921_);
v_i_1898_ = v___x_1922_;
v_b_1899_ = v___x_1908_;
goto _start;
}
else
{
lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1927_; 
v___x_1924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1924_, 0, v_a_1916_);
v___x_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1924_);
lean_ctor_set(v___x_1925_, 1, v___x_1907_);
if (v_isShared_1919_ == 0)
{
lean_ctor_set(v___x_1918_, 0, v___x_1925_);
v___x_1927_ = v___x_1918_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1925_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
}
else
{
lean_object* v_a_1930_; lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1937_; 
v_a_1930_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_1937_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_1937_ == 0)
{
v___x_1932_ = v___x_1915_;
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
else
{
lean_inc(v_a_1930_);
lean_dec(v___x_1915_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v___x_1935_; 
if (v_isShared_1933_ == 0)
{
v___x_1935_ = v___x_1932_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_a_1930_);
v___x_1935_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
return v___x_1935_;
}
}
}
}
else
{
lean_object* v_a_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_1945_; 
v_a_1938_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1945_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1945_ == 0)
{
v___x_1940_ = v___x_1911_;
v_isShared_1941_ = v_isSharedCheck_1945_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_a_1938_);
lean_dec(v___x_1911_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_1945_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
lean_object* v___x_1943_; 
if (v_isShared_1941_ == 0)
{
v___x_1943_ = v___x_1940_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_a_1938_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___boxed(lean_object* v_typeName_1946_, lean_object* v_as_1947_, lean_object* v_sz_1948_, lean_object* v_i_1949_, lean_object* v_b_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
size_t v_sz_boxed_1956_; size_t v_i_boxed_1957_; lean_object* v_res_1958_; 
v_sz_boxed_1956_ = lean_unbox_usize(v_sz_1948_);
lean_dec(v_sz_1948_);
v_i_boxed_1957_ = lean_unbox_usize(v_i_1949_);
lean_dec(v_i_1949_);
v_res_1958_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0(v_typeName_1946_, v_as_1947_, v_sz_boxed_1956_, v_i_boxed_1957_, v_b_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_);
lean_dec(v___y_1954_);
lean_dec_ref(v___y_1953_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec_ref(v_as_1947_);
lean_dec(v_typeName_1946_);
return v_res_1958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0(lean_object* v_typeName_1959_, lean_object* v_xs_1960_, lean_object* v_x_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_){
_start:
{
lean_object* v___x_1967_; size_t v_sz_1968_; size_t v___x_1969_; lean_object* v___x_1970_; 
v___x_1967_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0));
v_sz_1968_ = lean_array_size(v_xs_1960_);
v___x_1969_ = ((size_t)0ULL);
v___x_1970_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0(v_typeName_1959_, v_xs_1960_, v_sz_1968_, v___x_1969_, v___x_1967_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
if (lean_obj_tag(v___x_1970_) == 0)
{
lean_object* v_a_1971_; lean_object* v___x_1973_; uint8_t v_isShared_1974_; uint8_t v_isSharedCheck_1985_; 
v_a_1971_ = lean_ctor_get(v___x_1970_, 0);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1973_ = v___x_1970_;
v_isShared_1974_ = v_isSharedCheck_1985_;
goto v_resetjp_1972_;
}
else
{
lean_inc(v_a_1971_);
lean_dec(v___x_1970_);
v___x_1973_ = lean_box(0);
v_isShared_1974_ = v_isSharedCheck_1985_;
goto v_resetjp_1972_;
}
v_resetjp_1972_:
{
lean_object* v_fst_1975_; 
v_fst_1975_ = lean_ctor_get(v_a_1971_, 0);
lean_inc(v_fst_1975_);
lean_dec(v_a_1971_);
if (lean_obj_tag(v_fst_1975_) == 0)
{
uint8_t v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1979_; 
v___x_1976_ = 0;
v___x_1977_ = lean_box(v___x_1976_);
if (v_isShared_1974_ == 0)
{
lean_ctor_set(v___x_1973_, 0, v___x_1977_);
v___x_1979_ = v___x_1973_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v___x_1977_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
else
{
lean_object* v_val_1981_; lean_object* v___x_1983_; 
v_val_1981_ = lean_ctor_get(v_fst_1975_, 0);
lean_inc(v_val_1981_);
lean_dec_ref_known(v_fst_1975_, 1);
if (v_isShared_1974_ == 0)
{
lean_ctor_set(v___x_1973_, 0, v_val_1981_);
v___x_1983_ = v___x_1973_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v_val_1981_);
v___x_1983_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
return v___x_1983_;
}
}
}
}
else
{
lean_object* v_a_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1993_; 
v_a_1986_ = lean_ctor_get(v___x_1970_, 0);
v_isSharedCheck_1993_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1988_ = v___x_1970_;
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_a_1986_);
lean_dec(v___x_1970_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1991_; 
if (v_isShared_1989_ == 0)
{
v___x_1991_ = v___x_1988_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_a_1986_);
v___x_1991_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
return v___x_1991_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0___boxed(lean_object* v_typeName_1994_, lean_object* v_xs_1995_, lean_object* v_x_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v_res_2002_; 
v_res_2002_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0(v_typeName_1994_, v_xs_1995_, v_x_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_);
lean_dec(v___y_2000_);
lean_dec_ref(v___y_1999_);
lean_dec(v___y_1998_);
lean_dec_ref(v___y_1997_);
lean_dec_ref(v_x_1996_);
lean_dec_ref(v_xs_1995_);
lean_dec(v_typeName_1994_);
return v_res_2002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod(lean_object* v_typeName_2003_, lean_object* v_info_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v___f_2010_; lean_object* v___x_2011_; uint8_t v___x_2012_; lean_object* v___x_2013_; 
v___f_2010_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2010_, 0, v_typeName_2003_);
v___x_2011_ = l_Lean_ConstantInfo_type(v_info_2004_);
v___x_2012_ = 0;
v___x_2013_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(v___x_2011_, v___f_2010_, v___x_2012_, v___x_2012_, v_a_2005_, v_a_2006_, v_a_2007_, v_a_2008_);
return v___x_2013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___boxed(lean_object* v_typeName_2014_, lean_object* v_info_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_){
_start:
{
lean_object* v_res_2021_; 
v_res_2021_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod(v_typeName_2014_, v_info_2015_, v_a_2016_, v_a_2017_, v_a_2018_, v_a_2019_);
lean_dec(v_a_2019_);
lean_dec_ref(v_a_2018_);
lean_dec(v_a_2017_);
lean_dec_ref(v_a_2016_);
lean_dec_ref(v_info_2015_);
return v_res_2021_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(lean_object* v_e_2022_, lean_object* v___y_2023_){
_start:
{
uint8_t v___x_2025_; 
v___x_2025_ = l_Lean_Expr_hasMVar(v_e_2022_);
if (v___x_2025_ == 0)
{
lean_object* v___x_2026_; 
v___x_2026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2026_, 0, v_e_2022_);
return v___x_2026_;
}
else
{
lean_object* v___x_2027_; lean_object* v_mctx_2028_; lean_object* v___x_2029_; lean_object* v_fst_2030_; lean_object* v_snd_2031_; lean_object* v___x_2032_; lean_object* v_cache_2033_; lean_object* v_zetaDeltaFVarIds_2034_; lean_object* v_postponed_2035_; lean_object* v_diag_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2045_; 
v___x_2027_ = lean_st_ref_get(v___y_2023_);
v_mctx_2028_ = lean_ctor_get(v___x_2027_, 0);
lean_inc_ref(v_mctx_2028_);
lean_dec(v___x_2027_);
v___x_2029_ = l_Lean_instantiateMVarsCore(v_mctx_2028_, v_e_2022_);
v_fst_2030_ = lean_ctor_get(v___x_2029_, 0);
lean_inc(v_fst_2030_);
v_snd_2031_ = lean_ctor_get(v___x_2029_, 1);
lean_inc(v_snd_2031_);
lean_dec_ref(v___x_2029_);
v___x_2032_ = lean_st_ref_take(v___y_2023_);
v_cache_2033_ = lean_ctor_get(v___x_2032_, 1);
v_zetaDeltaFVarIds_2034_ = lean_ctor_get(v___x_2032_, 2);
v_postponed_2035_ = lean_ctor_get(v___x_2032_, 3);
v_diag_2036_ = lean_ctor_get(v___x_2032_, 4);
v_isSharedCheck_2045_ = !lean_is_exclusive(v___x_2032_);
if (v_isSharedCheck_2045_ == 0)
{
lean_object* v_unused_2046_; 
v_unused_2046_ = lean_ctor_get(v___x_2032_, 0);
lean_dec(v_unused_2046_);
v___x_2038_ = v___x_2032_;
v_isShared_2039_ = v_isSharedCheck_2045_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_diag_2036_);
lean_inc(v_postponed_2035_);
lean_inc(v_zetaDeltaFVarIds_2034_);
lean_inc(v_cache_2033_);
lean_dec(v___x_2032_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2045_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v___x_2041_; 
if (v_isShared_2039_ == 0)
{
lean_ctor_set(v___x_2038_, 0, v_snd_2031_);
v___x_2041_ = v___x_2038_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v_snd_2031_);
lean_ctor_set(v_reuseFailAlloc_2044_, 1, v_cache_2033_);
lean_ctor_set(v_reuseFailAlloc_2044_, 2, v_zetaDeltaFVarIds_2034_);
lean_ctor_set(v_reuseFailAlloc_2044_, 3, v_postponed_2035_);
lean_ctor_set(v_reuseFailAlloc_2044_, 4, v_diag_2036_);
v___x_2041_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2042_ = lean_st_ref_put(v___y_2023_, v___x_2041_);
v___x_2043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2043_, 0, v_fst_2030_);
return v___x_2043_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg___boxed(lean_object* v_e_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_){
_start:
{
lean_object* v_res_2050_; 
v_res_2050_ = l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(v_e_2047_, v___y_2048_);
lean_dec(v___y_2048_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0(lean_object* v_e_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v___x_2057_; 
v___x_2057_ = l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(v_e_2051_, v___y_2053_);
return v___x_2057_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___boxed(lean_object* v_e_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_){
_start:
{
lean_object* v_res_2064_; 
v_res_2064_ = l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0(v_e_2058_, v___y_2059_, v___y_2060_, v___y_2061_, v___y_2062_);
lean_dec(v___y_2062_);
lean_dec_ref(v___y_2061_);
lean_dec(v___y_2060_);
lean_dec_ref(v___y_2059_);
return v_res_2064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(lean_object* v_type_2065_, lean_object* v_k_2066_, uint8_t v_cleanupAnnotations_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_){
_start:
{
lean_object* v___f_2073_; uint8_t v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___f_2073_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2073_, 0, v_k_2066_);
v___x_2074_ = 0;
v___x_2075_ = lean_box(0);
v___x_2076_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_2074_, v___x_2075_, v_type_2065_, v___f_2073_, v_cleanupAnnotations_2067_, v___x_2074_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
if (lean_obj_tag(v___x_2076_) == 0)
{
lean_object* v_a_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2084_; 
v_a_2077_ = lean_ctor_get(v___x_2076_, 0);
v_isSharedCheck_2084_ = !lean_is_exclusive(v___x_2076_);
if (v_isSharedCheck_2084_ == 0)
{
v___x_2079_ = v___x_2076_;
v_isShared_2080_ = v_isSharedCheck_2084_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_a_2077_);
lean_dec(v___x_2076_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2084_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___x_2082_; 
if (v_isShared_2080_ == 0)
{
v___x_2082_ = v___x_2079_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v_a_2077_);
v___x_2082_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
return v___x_2082_;
}
}
}
else
{
lean_object* v_a_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2092_; 
v_a_2085_ = lean_ctor_get(v___x_2076_, 0);
v_isSharedCheck_2092_ = !lean_is_exclusive(v___x_2076_);
if (v_isSharedCheck_2092_ == 0)
{
v___x_2087_ = v___x_2076_;
v_isShared_2088_ = v_isSharedCheck_2092_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_a_2085_);
lean_dec(v___x_2076_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2092_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2090_; 
if (v_isShared_2088_ == 0)
{
v___x_2090_ = v___x_2087_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v_a_2085_);
v___x_2090_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
return v___x_2090_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg___boxed(lean_object* v_type_2093_, lean_object* v_k_2094_, lean_object* v_cleanupAnnotations_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2101_; lean_object* v_res_2102_; 
v_cleanupAnnotations_boxed_2101_ = lean_unbox(v_cleanupAnnotations_2095_);
v_res_2102_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(v_type_2093_, v_k_2094_, v_cleanupAnnotations_boxed_2101_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
return v_res_2102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1(lean_object* v_00_u03b1_2103_, lean_object* v_type_2104_, lean_object* v_k_2105_, uint8_t v_cleanupAnnotations_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_){
_start:
{
lean_object* v___x_2112_; 
v___x_2112_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(v_type_2104_, v_k_2105_, v_cleanupAnnotations_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___boxed(lean_object* v_00_u03b1_2113_, lean_object* v_type_2114_, lean_object* v_k_2115_, lean_object* v_cleanupAnnotations_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2122_; lean_object* v_res_2123_; 
v_cleanupAnnotations_boxed_2122_ = lean_unbox(v_cleanupAnnotations_2116_);
v_res_2123_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1(v_00_u03b1_2113_, v_type_2114_, v_k_2115_, v_cleanupAnnotations_boxed_2122_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_);
lean_dec(v___y_2120_);
lean_dec_ref(v___y_2119_);
lean_dec(v___y_2118_);
lean_dec_ref(v___y_2117_);
return v_res_2123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0___boxed(lean_object* v_typeNameSet_2124_, lean_object* v_x_2125_, lean_object* v_type_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_){
_start:
{
lean_object* v_res_2132_; 
v_res_2132_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0(v_typeNameSet_2124_, v_x_2125_, v_type_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec_ref(v_x_2125_);
return v_res_2132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(lean_object* v_typeNameSet_2133_, lean_object* v_type_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_){
_start:
{
lean_object* v___f_2140_; lean_object* v_a_2142_; lean_object* v___x_2192_; 
lean_inc(v_typeNameSet_2133_);
v___f_2140_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2140_, 0, v_typeNameSet_2133_);
lean_inc_ref(v_type_2134_);
v___x_2192_ = l_Lean_Meta_whnfCoreUnfoldingAnnotations(v_type_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_);
if (lean_obj_tag(v___x_2192_) == 0)
{
lean_object* v_a_2193_; 
lean_dec_ref(v_type_2134_);
v_a_2193_ = lean_ctor_get(v___x_2192_, 0);
lean_inc(v_a_2193_);
lean_dec_ref_known(v___x_2192_, 1);
v_a_2142_ = v_a_2193_;
goto v___jp_2141_;
}
else
{
lean_object* v_a_2194_; lean_object* v___x_2196_; uint8_t v_isShared_2197_; uint8_t v_isSharedCheck_2206_; 
v_a_2194_ = lean_ctor_get(v___x_2192_, 0);
v_isSharedCheck_2206_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2206_ == 0)
{
v___x_2196_ = v___x_2192_;
v_isShared_2197_ = v_isSharedCheck_2206_;
goto v_resetjp_2195_;
}
else
{
lean_inc(v_a_2194_);
lean_dec(v___x_2192_);
v___x_2196_ = lean_box(0);
v_isShared_2197_ = v_isSharedCheck_2206_;
goto v_resetjp_2195_;
}
v_resetjp_2195_:
{
uint8_t v___x_2198_; 
v___x_2198_ = l_Lean_Exception_isInterrupt(v_a_2194_);
if (v___x_2198_ == 0)
{
uint8_t v___x_2199_; 
lean_inc(v_a_2194_);
v___x_2199_ = l_Lean_Exception_isRuntime(v_a_2194_);
if (v___x_2199_ == 0)
{
lean_del_object(v___x_2196_);
lean_dec(v_a_2194_);
v_a_2142_ = v_type_2134_;
goto v___jp_2141_;
}
else
{
lean_object* v___x_2201_; 
lean_dec_ref(v___f_2140_);
lean_dec_ref(v_type_2134_);
lean_dec(v_typeNameSet_2133_);
if (v_isShared_2197_ == 0)
{
v___x_2201_ = v___x_2196_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v_a_2194_);
v___x_2201_ = v_reuseFailAlloc_2202_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
return v___x_2201_;
}
}
}
else
{
lean_object* v___x_2204_; 
lean_dec_ref(v___f_2140_);
lean_dec_ref(v_type_2134_);
lean_dec(v_typeNameSet_2133_);
if (v_isShared_2197_ == 0)
{
v___x_2204_ = v___x_2196_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2205_; 
v_reuseFailAlloc_2205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2205_, 0, v_a_2194_);
v___x_2204_ = v_reuseFailAlloc_2205_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
return v___x_2204_;
}
}
}
}
v___jp_2141_:
{
uint8_t v___x_2143_; 
v___x_2143_ = l_Lean_Expr_isForall(v_a_2142_);
if (v___x_2143_ == 0)
{
uint8_t v___x_2144_; lean_object* v___x_2145_; 
lean_dec_ref(v___f_2140_);
v___x_2144_ = 1;
v___x_2145_ = l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(v_a_2142_, v_a_2136_);
if (lean_obj_tag(v___x_2145_) == 0)
{
lean_object* v_a_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2181_; 
v_a_2146_ = lean_ctor_get(v___x_2145_, 0);
v_isSharedCheck_2181_ = !lean_is_exclusive(v___x_2145_);
if (v_isSharedCheck_2181_ == 0)
{
v___x_2148_ = v___x_2145_;
v_isShared_2149_ = v_isSharedCheck_2181_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_a_2146_);
lean_dec(v___x_2145_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2181_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2150_; 
v___x_2150_ = l_Lean_Expr_getAppFn(v_a_2146_);
if (lean_obj_tag(v___x_2150_) == 4)
{
lean_object* v_declName_2151_; uint8_t v___x_2152_; 
v_declName_2151_ = lean_ctor_get(v___x_2150_, 0);
lean_inc(v_declName_2151_);
lean_dec_ref_known(v___x_2150_, 2);
lean_inc(v_typeNameSet_2133_);
v___x_2152_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_declName_2151_, v_typeNameSet_2133_);
if (v___x_2152_ == 0)
{
lean_object* v___x_2153_; 
lean_del_object(v___x_2148_);
v___x_2153_ = l_Lean_Server_Completion_unfoldDefinitionGuarded_x3f(v_a_2146_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_);
if (lean_obj_tag(v___x_2153_) == 0)
{
lean_object* v_a_2154_; lean_object* v___x_2156_; uint8_t v_isShared_2157_; uint8_t v_isSharedCheck_2164_; 
v_a_2154_ = lean_ctor_get(v___x_2153_, 0);
v_isSharedCheck_2164_ = !lean_is_exclusive(v___x_2153_);
if (v_isSharedCheck_2164_ == 0)
{
v___x_2156_ = v___x_2153_;
v_isShared_2157_ = v_isSharedCheck_2164_;
goto v_resetjp_2155_;
}
else
{
lean_inc(v_a_2154_);
lean_dec(v___x_2153_);
v___x_2156_ = lean_box(0);
v_isShared_2157_ = v_isSharedCheck_2164_;
goto v_resetjp_2155_;
}
v_resetjp_2155_:
{
if (lean_obj_tag(v_a_2154_) == 0)
{
lean_object* v___x_2158_; lean_object* v___x_2160_; 
lean_dec(v_typeNameSet_2133_);
v___x_2158_ = lean_box(v___x_2152_);
if (v_isShared_2157_ == 0)
{
lean_ctor_set(v___x_2156_, 0, v___x_2158_);
v___x_2160_ = v___x_2156_;
goto v_reusejp_2159_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v___x_2158_);
v___x_2160_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2159_;
}
v_reusejp_2159_:
{
return v___x_2160_;
}
}
else
{
lean_object* v_val_2162_; 
lean_del_object(v___x_2156_);
v_val_2162_ = lean_ctor_get(v_a_2154_, 0);
lean_inc(v_val_2162_);
lean_dec_ref_known(v_a_2154_, 1);
v_type_2134_ = v_val_2162_;
goto _start;
}
}
}
else
{
lean_object* v_a_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2172_; 
lean_dec(v_typeNameSet_2133_);
v_a_2165_ = lean_ctor_get(v___x_2153_, 0);
v_isSharedCheck_2172_ = !lean_is_exclusive(v___x_2153_);
if (v_isSharedCheck_2172_ == 0)
{
v___x_2167_ = v___x_2153_;
v_isShared_2168_ = v_isSharedCheck_2172_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_a_2165_);
lean_dec(v___x_2153_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2172_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v___x_2170_; 
if (v_isShared_2168_ == 0)
{
v___x_2170_ = v___x_2167_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v_a_2165_);
v___x_2170_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
return v___x_2170_;
}
}
}
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2175_; 
lean_dec(v_a_2146_);
lean_dec(v_typeNameSet_2133_);
v___x_2173_ = lean_box(v___x_2144_);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 0, v___x_2173_);
v___x_2175_ = v___x_2148_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v___x_2173_);
v___x_2175_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
return v___x_2175_;
}
}
}
else
{
lean_object* v___x_2177_; lean_object* v___x_2179_; 
lean_dec_ref(v___x_2150_);
lean_dec(v_a_2146_);
lean_dec(v_typeNameSet_2133_);
v___x_2177_ = lean_box(v___x_2143_);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 0, v___x_2177_);
v___x_2179_ = v___x_2148_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v___x_2177_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
return v___x_2179_;
}
}
}
}
else
{
lean_object* v_a_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2189_; 
lean_dec(v_typeNameSet_2133_);
v_a_2182_ = lean_ctor_get(v___x_2145_, 0);
v_isSharedCheck_2189_ = !lean_is_exclusive(v___x_2145_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2184_ = v___x_2145_;
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_a_2182_);
lean_dec(v___x_2145_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2187_; 
if (v_isShared_2185_ == 0)
{
v___x_2187_ = v___x_2184_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v_a_2182_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
}
}
else
{
uint8_t v___x_2190_; lean_object* v___x_2191_; 
lean_dec(v_typeNameSet_2133_);
v___x_2190_ = 0;
v___x_2191_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(v_a_2142_, v___f_2140_, v___x_2190_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_);
return v___x_2191_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0(lean_object* v_typeNameSet_2207_, lean_object* v_x_2208_, lean_object* v_type_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_){
_start:
{
lean_object* v___x_2215_; 
v___x_2215_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(v_typeNameSet_2207_, v_type_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_);
return v___x_2215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___boxed(lean_object* v_typeNameSet_2216_, lean_object* v_type_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(v_typeNameSet_2216_, v_type_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_);
lean_dec(v_a_2221_);
lean_dec_ref(v_a_2220_);
lean_dec(v_a_2219_);
lean_dec_ref(v_a_2218_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod(lean_object* v_typeNameSet_2224_, lean_object* v_info_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_){
_start:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; 
v___x_2231_ = l_Lean_ConstantInfo_type(v_info_2225_);
v___x_2232_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(v_typeNameSet_2224_, v___x_2231_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod___boxed(lean_object* v_typeNameSet_2233_, lean_object* v_info_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_){
_start:
{
lean_object* v_res_2240_; 
v_res_2240_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod(v_typeNameSet_2233_, v_info_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
lean_dec(v_a_2238_);
lean_dec_ref(v_a_2237_);
lean_dec(v_a_2236_);
lean_dec_ref(v_a_2235_);
lean_dec_ref(v_info_2234_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias(lean_object* v_matchAlias_2241_, lean_object* v_addAlias_2242_, lean_object* v_alias_2243_, lean_object* v_declNames_2244_, lean_object* v_ns_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_){
_start:
{
lean_object* v___x_2254_; uint8_t v___x_2255_; 
lean_inc_ref(v_matchAlias_2241_);
lean_inc(v_alias_2243_);
lean_inc(v_ns_2245_);
v___x_2254_ = lean_apply_2(v_matchAlias_2241_, v_ns_2245_, v_alias_2243_);
v___x_2255_ = lean_unbox(v___x_2254_);
if (v___x_2255_ == 0)
{
if (lean_obj_tag(v_ns_2245_) == 1)
{
lean_object* v_pre_2256_; 
v_pre_2256_ = lean_ctor_get(v_ns_2245_, 0);
lean_inc(v_pre_2256_);
lean_dec_ref_known(v_ns_2245_, 2);
v_ns_2245_ = v_pre_2256_;
goto _start;
}
else
{
lean_object* v___x_2258_; lean_object* v___x_2259_; 
lean_dec(v_ns_2245_);
lean_dec(v_declNames_2244_);
lean_dec(v_alias_2243_);
lean_dec_ref(v_addAlias_2242_);
lean_dec_ref(v_matchAlias_2241_);
v___x_2258_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_2259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2258_);
return v___x_2259_;
}
}
else
{
lean_object* v___x_2260_; 
lean_dec(v_ns_2245_);
lean_dec_ref(v_matchAlias_2241_);
lean_inc(v_a_2252_);
lean_inc_ref(v_a_2251_);
lean_inc(v_a_2250_);
lean_inc_ref(v_a_2249_);
lean_inc_ref(v_a_2248_);
lean_inc(v_a_2247_);
lean_inc_ref(v_a_2246_);
v___x_2260_ = lean_apply_10(v_addAlias_2242_, v_alias_2243_, v_declNames_2244_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_, lean_box(0));
return v___x_2260_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias___boxed(lean_object* v_matchAlias_2261_, lean_object* v_addAlias_2262_, lean_object* v_alias_2263_, lean_object* v_declNames_2264_, lean_object* v_ns_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_){
_start:
{
lean_object* v_res_2274_; 
v_res_2274_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias(v_matchAlias_2261_, v_addAlias_2262_, v_alias_2263_, v_declNames_2264_, v_ns_2265_, v_a_2266_, v_a_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec_ref(v_a_2269_);
lean_dec_ref(v_a_2268_);
lean_dec(v_a_2267_);
lean_dec_ref(v_a_2266_);
return v_res_2274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(lean_object* v_a_2277_){
_start:
{
uint8_t v___x_2279_; 
v___x_2279_ = l_Lean_Server_RequestCancellationToken_wasCancelledByCancelRequest(v_a_2277_);
if (v___x_2279_ == 0)
{
lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___x_2280_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_2281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2280_);
return v___x_2281_;
}
else
{
lean_object* v___x_2282_; lean_object* v___x_2283_; 
v___x_2282_ = ((lean_object*)(l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___closed__0));
v___x_2283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2283_, 0, v___x_2282_);
return v___x_2283_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___boxed(lean_object* v_a_2284_, lean_object* v___y_2285_){
_start:
{
lean_object* v_res_2286_; 
v_res_2286_ = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(v_a_2284_);
lean_dec_ref(v_a_2284_);
return v_res_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1(lean_object* v_a_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_){
_start:
{
lean_object* v___x_2293_; 
v___x_2293_ = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(v_a_2287_);
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___boxed(lean_object* v_a_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_){
_start:
{
lean_object* v_res_2300_; 
v_res_2300_ = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1(v_a_2294_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_);
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2297_);
lean_dec(v___y_2296_);
lean_dec_ref(v___y_2295_);
lean_dec_ref(v_a_2294_);
return v_res_2300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0(lean_object* v_ctx_2301_, lean_object* v_id_2302_, uint8_t v_danglingDot_2303_, lean_object* v_declName_2304_, lean_object* v_decl_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_){
_start:
{
lean_object* v___x_2314_; 
lean_inc(v_declName_2304_);
v___x_2314_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(v_ctx_2301_, v_declName_2304_, v_id_2302_, v_danglingDot_2303_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_);
if (lean_obj_tag(v___x_2314_) == 0)
{
lean_object* v_a_2315_; lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2367_; 
v_a_2315_ = lean_ctor_get(v___x_2314_, 0);
v_isSharedCheck_2367_ = !lean_is_exclusive(v___x_2314_);
if (v_isSharedCheck_2367_ == 0)
{
v___x_2317_ = v___x_2314_;
v_isShared_2318_ = v_isSharedCheck_2367_;
goto v_resetjp_2316_;
}
else
{
lean_inc(v_a_2315_);
lean_dec(v___x_2314_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2367_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
if (lean_obj_tag(v_a_2315_) == 0)
{
lean_object* v_a_2319_; lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2329_; 
lean_dec_ref(v_decl_2305_);
lean_dec(v_declName_2304_);
v_a_2319_ = lean_ctor_get(v_a_2315_, 0);
v_isSharedCheck_2329_ = !lean_is_exclusive(v_a_2315_);
if (v_isSharedCheck_2329_ == 0)
{
v___x_2321_ = v_a_2315_;
v_isShared_2322_ = v_isSharedCheck_2329_;
goto v_resetjp_2320_;
}
else
{
lean_inc(v_a_2319_);
lean_dec(v_a_2315_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2329_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v___x_2324_; 
if (v_isShared_2322_ == 0)
{
v___x_2324_ = v___x_2321_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2328_; 
v_reuseFailAlloc_2328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2328_, 0, v_a_2319_);
v___x_2324_ = v_reuseFailAlloc_2328_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
lean_object* v___x_2326_; 
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 0, v___x_2324_);
v___x_2326_ = v___x_2317_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v___x_2324_);
v___x_2326_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
return v___x_2326_;
}
}
}
}
else
{
lean_object* v_a_2330_; 
v_a_2330_ = lean_ctor_get(v_a_2315_, 0);
lean_inc(v_a_2330_);
lean_dec_ref_known(v_a_2315_, 1);
if (lean_obj_tag(v_a_2330_) == 0)
{
lean_object* v___x_2331_; lean_object* v___x_2333_; 
lean_dec_ref(v_decl_2305_);
lean_dec(v_declName_2304_);
v___x_2331_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 0, v___x_2331_);
v___x_2333_ = v___x_2317_;
goto v_reusejp_2332_;
}
else
{
lean_object* v_reuseFailAlloc_2334_; 
v_reuseFailAlloc_2334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2334_, 0, v___x_2331_);
v___x_2333_ = v_reuseFailAlloc_2334_;
goto v_reusejp_2332_;
}
v_reusejp_2332_:
{
return v___x_2333_;
}
}
else
{
lean_object* v_val_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2366_; 
lean_del_object(v___x_2317_);
v_val_2335_ = lean_ctor_get(v_a_2330_, 0);
v_isSharedCheck_2366_ = !lean_is_exclusive(v_a_2330_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2337_ = v_a_2330_;
v_isShared_2338_ = v_isSharedCheck_2366_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_val_2335_);
lean_dec(v_a_2330_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2366_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
lean_object* v_kind_2339_; lean_object* v_tags_2340_; lean_object* v___x_2341_; 
v_kind_2339_ = lean_ctor_get(v_decl_2305_, 1);
lean_inc_ref(v_kind_2339_);
v_tags_2340_ = lean_ctor_get(v_decl_2305_, 2);
lean_inc_ref(v_tags_2340_);
lean_dec_ref(v_decl_2305_);
lean_inc(v___y_2312_);
lean_inc_ref(v___y_2311_);
lean_inc(v___y_2310_);
lean_inc_ref(v___y_2309_);
v___x_2341_ = lean_apply_5(v_kind_2339_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, lean_box(0));
if (lean_obj_tag(v___x_2341_) == 0)
{
lean_object* v_a_2342_; lean_object* v___x_2343_; 
v_a_2342_ = lean_ctor_get(v___x_2341_, 0);
lean_inc(v_a_2342_);
lean_dec_ref_known(v___x_2341_, 1);
lean_inc(v___y_2312_);
lean_inc_ref(v___y_2311_);
lean_inc(v___y_2310_);
lean_inc_ref(v___y_2309_);
v___x_2343_ = lean_apply_5(v_tags_2340_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, lean_box(0));
if (lean_obj_tag(v___x_2343_) == 0)
{
lean_object* v_a_2344_; lean_object* v___x_2346_; 
v_a_2344_ = lean_ctor_get(v___x_2343_, 0);
lean_inc(v_a_2344_);
lean_dec_ref_known(v___x_2343_, 1);
if (v_isShared_2338_ == 0)
{
lean_ctor_set_tag(v___x_2337_, 0);
lean_ctor_set(v___x_2337_, 0, v_declName_2304_);
v___x_2346_ = v___x_2337_;
goto v_reusejp_2345_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v_declName_2304_);
v___x_2346_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2345_;
}
v_reusejp_2345_:
{
uint8_t v___x_2347_; lean_object* v___x_2348_; 
v___x_2347_ = lean_unbox(v_a_2342_);
lean_dec(v_a_2342_);
v___x_2348_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_val_2335_, v___x_2346_, v___x_2347_, v_a_2344_, v___y_2306_, v___y_2307_);
return v___x_2348_;
}
}
else
{
lean_object* v_a_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2357_; 
lean_dec(v_a_2342_);
lean_del_object(v___x_2337_);
lean_dec(v_val_2335_);
lean_dec(v_declName_2304_);
v_a_2350_ = lean_ctor_get(v___x_2343_, 0);
v_isSharedCheck_2357_ = !lean_is_exclusive(v___x_2343_);
if (v_isSharedCheck_2357_ == 0)
{
v___x_2352_ = v___x_2343_;
v_isShared_2353_ = v_isSharedCheck_2357_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_a_2350_);
lean_dec(v___x_2343_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2357_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
lean_object* v___x_2355_; 
if (v_isShared_2353_ == 0)
{
v___x_2355_ = v___x_2352_;
goto v_reusejp_2354_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v_a_2350_);
v___x_2355_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2354_;
}
v_reusejp_2354_:
{
return v___x_2355_;
}
}
}
}
else
{
lean_object* v_a_2358_; lean_object* v___x_2360_; uint8_t v_isShared_2361_; uint8_t v_isSharedCheck_2365_; 
lean_dec_ref(v_tags_2340_);
lean_del_object(v___x_2337_);
lean_dec(v_val_2335_);
lean_dec(v_declName_2304_);
v_a_2358_ = lean_ctor_get(v___x_2341_, 0);
v_isSharedCheck_2365_ = !lean_is_exclusive(v___x_2341_);
if (v_isSharedCheck_2365_ == 0)
{
v___x_2360_ = v___x_2341_;
v_isShared_2361_ = v_isSharedCheck_2365_;
goto v_resetjp_2359_;
}
else
{
lean_inc(v_a_2358_);
lean_dec(v___x_2341_);
v___x_2360_ = lean_box(0);
v_isShared_2361_ = v_isSharedCheck_2365_;
goto v_resetjp_2359_;
}
v_resetjp_2359_:
{
lean_object* v___x_2363_; 
if (v_isShared_2361_ == 0)
{
v___x_2363_ = v___x_2360_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v_a_2358_);
v___x_2363_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
return v___x_2363_;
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
lean_object* v_a_2368_; lean_object* v___x_2370_; uint8_t v_isShared_2371_; uint8_t v_isSharedCheck_2375_; 
lean_dec_ref(v_decl_2305_);
lean_dec(v_declName_2304_);
v_a_2368_ = lean_ctor_get(v___x_2314_, 0);
v_isSharedCheck_2375_ = !lean_is_exclusive(v___x_2314_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2370_ = v___x_2314_;
v_isShared_2371_ = v_isSharedCheck_2375_;
goto v_resetjp_2369_;
}
else
{
lean_inc(v_a_2368_);
lean_dec(v___x_2314_);
v___x_2370_ = lean_box(0);
v_isShared_2371_ = v_isSharedCheck_2375_;
goto v_resetjp_2369_;
}
v_resetjp_2369_:
{
lean_object* v___x_2373_; 
if (v_isShared_2371_ == 0)
{
v___x_2373_ = v___x_2370_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v_a_2368_);
v___x_2373_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
return v___x_2373_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0___boxed(lean_object* v_ctx_2376_, lean_object* v_id_2377_, lean_object* v_danglingDot_2378_, lean_object* v_declName_2379_, lean_object* v_decl_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_){
_start:
{
uint8_t v_danglingDot_boxed_2389_; lean_object* v_res_2390_; 
v_danglingDot_boxed_2389_ = lean_unbox(v_danglingDot_2378_);
v_res_2390_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0(v_ctx_2376_, v_id_2377_, v_danglingDot_boxed_2389_, v_declName_2379_, v_decl_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_);
lean_dec(v___y_2387_);
lean_dec_ref(v___y_2386_);
lean_dec(v___y_2385_);
lean_dec_ref(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec(v___y_2382_);
lean_dec_ref(v___y_2381_);
return v_res_2390_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1(lean_object* v_id_2391_, uint8_t v_danglingDot_2392_, lean_object* v_ns_2393_, lean_object* v_alias_2394_){
_start:
{
uint8_t v___x_2395_; 
v___x_2395_ = l_Lean_Name_isPrefixOf(v_ns_2393_, v_alias_2394_);
if (v___x_2395_ == 0)
{
lean_dec(v_alias_2394_);
return v___x_2395_;
}
else
{
lean_object* v___x_2396_; lean_object* v___x_2397_; uint8_t v___x_2398_; 
v___x_2396_ = lean_box(0);
v___x_2397_ = l_Lean_Name_replacePrefix(v_alias_2394_, v_ns_2393_, v___x_2396_);
v___x_2398_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_2391_, v___x_2397_, v_danglingDot_2392_);
lean_dec(v___x_2397_);
return v___x_2398_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1___boxed(lean_object* v_id_2399_, lean_object* v_danglingDot_2400_, lean_object* v_ns_2401_, lean_object* v_alias_2402_){
_start:
{
uint8_t v_danglingDot_boxed_2403_; uint8_t v_res_2404_; lean_object* v_r_2405_; 
v_danglingDot_boxed_2403_ = lean_unbox(v_danglingDot_2400_);
v_res_2404_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1(v_id_2399_, v_danglingDot_boxed_2403_, v_ns_2401_, v_alias_2402_);
lean_dec(v_ns_2401_);
lean_dec(v_id_2399_);
v_r_2405_ = lean_box(v_res_2404_);
return v_r_2405_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(lean_object* v_a_2406_, lean_object* v___x_2407_, lean_object* v_alias_2408_, lean_object* v_as_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
if (lean_obj_tag(v_as_2409_) == 0)
{
lean_object* v___x_2417_; lean_object* v___x_2418_; 
lean_dec_ref(v___x_2407_);
v___x_2417_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_2418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2417_);
return v___x_2418_;
}
else
{
lean_object* v_head_2419_; lean_object* v_tail_2420_; uint8_t v___x_2421_; 
v_head_2419_ = lean_ctor_get(v_as_2409_, 0);
lean_inc_n(v_head_2419_, 2);
v_tail_2420_ = lean_ctor_get(v_as_2409_, 1);
lean_inc(v_tail_2420_);
lean_dec_ref_known(v_as_2409_, 2);
lean_inc_ref(v___x_2407_);
v___x_2421_ = l_Lean_Server_Completion_allowCompletion(v_a_2406_, v___x_2407_, v_head_2419_);
if (v___x_2421_ == 0)
{
lean_dec(v_head_2419_);
v_as_2409_ = v_tail_2420_;
goto _start;
}
else
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; 
v___x_2423_ = l_Lean_Name_getString_x21(v_alias_2408_);
v___x_2424_ = lean_box(0);
v___x_2425_ = l_Lean_Name_str___override(v___x_2424_, v___x_2423_);
v___x_2426_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v___x_2425_, v_head_2419_, v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_);
if (lean_obj_tag(v___x_2426_) == 0)
{
lean_dec_ref_known(v___x_2426_, 1);
v_as_2409_ = v_tail_2420_;
goto _start;
}
else
{
lean_dec(v_tail_2420_);
lean_dec_ref(v___x_2407_);
return v___x_2426_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg___boxed(lean_object* v_a_2428_, lean_object* v___x_2429_, lean_object* v_alias_2430_, lean_object* v_as_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
lean_object* v_res_2439_; 
v_res_2439_ = l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(v_a_2428_, v___x_2429_, v_alias_2430_, v_as_2431_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
lean_dec(v___y_2435_);
lean_dec_ref(v___y_2434_);
lean_dec(v___y_2433_);
lean_dec_ref(v___y_2432_);
lean_dec(v_alias_2430_);
lean_dec_ref(v_a_2428_);
return v_res_2439_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2(lean_object* v_a_2440_, lean_object* v_env_2441_, lean_object* v_alias_2442_, lean_object* v_declNames_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_){
_start:
{
lean_object* v___x_2452_; 
v___x_2452_ = l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(v_a_2440_, v_env_2441_, v_alias_2442_, v_declNames_2443_, v___y_2444_, v___y_2445_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_);
return v___x_2452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2___boxed(lean_object* v_a_2453_, lean_object* v_env_2454_, lean_object* v_alias_2455_, lean_object* v_declNames_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_){
_start:
{
lean_object* v_res_2465_; 
v_res_2465_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2(v_a_2453_, v_env_2454_, v_alias_2455_, v_declNames_2456_, v___y_2457_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_);
lean_dec(v___y_2463_);
lean_dec_ref(v___y_2462_);
lean_dec(v___y_2461_);
lean_dec_ref(v___y_2460_);
lean_dec_ref(v___y_2459_);
lean_dec(v___y_2458_);
lean_dec_ref(v___y_2457_);
lean_dec(v_alias_2455_);
lean_dec_ref(v_a_2453_);
return v_res_2465_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3(lean_object* v___f_2466_, lean_object* v___f_2467_, lean_object* v_currNamespace_2468_, lean_object* v_alias_2469_, lean_object* v_declNames_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_){
_start:
{
lean_object* v___x_2479_; 
v___x_2479_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias(v___f_2466_, v___f_2467_, v_alias_2469_, v_declNames_2470_, v_currNamespace_2468_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
return v___x_2479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3___boxed(lean_object* v___f_2480_, lean_object* v___f_2481_, lean_object* v_currNamespace_2482_, lean_object* v_alias_2483_, lean_object* v_declNames_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_){
_start:
{
lean_object* v_res_2493_; 
v_res_2493_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3(v___f_2480_, v___f_2481_, v_currNamespace_2482_, v_alias_2483_, v_declNames_2484_, v___y_2485_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_);
lean_dec(v___y_2491_);
lean_dec_ref(v___y_2490_);
lean_dec(v___y_2489_);
lean_dec_ref(v___y_2488_);
lean_dec_ref(v___y_2487_);
lean_dec(v___y_2486_);
lean_dec_ref(v___y_2485_);
return v_res_2493_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(lean_object* v_f_2494_, lean_object* v_x_2495_, lean_object* v_x_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_){
_start:
{
if (lean_obj_tag(v_x_2496_) == 0)
{
lean_object* v___x_2505_; lean_object* v___x_2506_; 
lean_dec_ref(v_f_2494_);
v___x_2505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2505_, 0, v_x_2495_);
v___x_2506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2506_, 0, v___x_2505_);
return v___x_2506_;
}
else
{
lean_object* v_key_2507_; lean_object* v_value_2508_; lean_object* v_tail_2509_; lean_object* v___x_2510_; 
v_key_2507_ = lean_ctor_get(v_x_2496_, 0);
lean_inc(v_key_2507_);
v_value_2508_ = lean_ctor_get(v_x_2496_, 1);
lean_inc(v_value_2508_);
v_tail_2509_ = lean_ctor_get(v_x_2496_, 2);
lean_inc(v_tail_2509_);
lean_dec_ref_known(v_x_2496_, 3);
lean_inc_ref(v_f_2494_);
lean_inc(v___y_2503_);
lean_inc_ref(v___y_2502_);
lean_inc(v___y_2501_);
lean_inc_ref(v___y_2500_);
lean_inc_ref(v___y_2499_);
lean_inc(v___y_2498_);
lean_inc_ref(v___y_2497_);
v___x_2510_ = lean_apply_10(v_f_2494_, v_key_2507_, v_value_2508_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_, lean_box(0));
if (lean_obj_tag(v___x_2510_) == 0)
{
lean_object* v_a_2511_; 
v_a_2511_ = lean_ctor_get(v___x_2510_, 0);
lean_inc(v_a_2511_);
if (lean_obj_tag(v_a_2511_) == 0)
{
lean_dec_ref_known(v_a_2511_, 1);
lean_dec(v_tail_2509_);
lean_dec_ref(v_f_2494_);
return v___x_2510_;
}
else
{
lean_object* v_a_2512_; 
lean_dec_ref_known(v___x_2510_, 1);
v_a_2512_ = lean_ctor_get(v_a_2511_, 0);
lean_inc(v_a_2512_);
lean_dec_ref_known(v_a_2511_, 1);
v_x_2495_ = v_a_2512_;
v_x_2496_ = v_tail_2509_;
goto _start;
}
}
else
{
lean_dec(v_tail_2509_);
lean_dec_ref(v_f_2494_);
return v___x_2510_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg___boxed(lean_object* v_f_2514_, lean_object* v_x_2515_, lean_object* v_x_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_){
_start:
{
lean_object* v_res_2525_; 
v_res_2525_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(v_f_2514_, v_x_2515_, v_x_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
lean_dec(v___y_2523_);
lean_dec_ref(v___y_2522_);
lean_dec(v___y_2521_);
lean_dec_ref(v___y_2520_);
lean_dec_ref(v___y_2519_);
lean_dec(v___y_2518_);
lean_dec_ref(v___y_2517_);
return v_res_2525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(lean_object* v_f_2526_, lean_object* v_as_2527_, size_t v_i_2528_, size_t v_stop_2529_, lean_object* v_b_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_){
_start:
{
uint8_t v___x_2539_; 
v___x_2539_ = lean_usize_dec_eq(v_i_2528_, v_stop_2529_);
if (v___x_2539_ == 0)
{
lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2540_ = lean_array_uget_borrowed(v_as_2527_, v_i_2528_);
v___x_2541_ = lean_box(0);
lean_inc(v___x_2540_);
lean_inc_ref(v_f_2526_);
v___x_2542_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(v_f_2526_, v___x_2541_, v___x_2540_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_, v___y_2536_, v___y_2537_);
if (lean_obj_tag(v___x_2542_) == 0)
{
lean_object* v_a_2543_; 
v_a_2543_ = lean_ctor_get(v___x_2542_, 0);
if (lean_obj_tag(v_a_2543_) == 0)
{
lean_dec_ref(v_f_2526_);
return v___x_2542_;
}
else
{
lean_object* v_a_2544_; size_t v___x_2545_; size_t v___x_2546_; 
lean_inc_ref(v_a_2543_);
lean_dec_ref_known(v___x_2542_, 1);
v_a_2544_ = lean_ctor_get(v_a_2543_, 0);
lean_inc(v_a_2544_);
lean_dec_ref_known(v_a_2543_, 1);
v___x_2545_ = ((size_t)1ULL);
v___x_2546_ = lean_usize_add(v_i_2528_, v___x_2545_);
v_i_2528_ = v___x_2546_;
v_b_2530_ = v_a_2544_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_2526_);
return v___x_2542_;
}
}
else
{
lean_object* v___x_2548_; lean_object* v___x_2549_; 
lean_dec_ref(v_f_2526_);
v___x_2548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2548_, 0, v_b_2530_);
v___x_2549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2548_);
return v___x_2549_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg___boxed(lean_object* v_f_2550_, lean_object* v_as_2551_, lean_object* v_i_2552_, lean_object* v_stop_2553_, lean_object* v_b_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
size_t v_i_boxed_2563_; size_t v_stop_boxed_2564_; lean_object* v_res_2565_; 
v_i_boxed_2563_ = lean_unbox_usize(v_i_2552_);
lean_dec(v_i_2552_);
v_stop_boxed_2564_ = lean_unbox_usize(v_stop_2553_);
lean_dec(v_stop_2553_);
v_res_2565_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(v_f_2550_, v_as_2551_, v_i_boxed_2563_, v_stop_boxed_2564_, v_b_2554_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_);
lean_dec(v___y_2561_);
lean_dec_ref(v___y_2560_);
lean_dec(v___y_2559_);
lean_dec_ref(v___y_2558_);
lean_dec_ref(v___y_2557_);
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec_ref(v_as_2551_);
return v_res_2565_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0(lean_object* v_f_2566_, lean_object* v_x_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_){
_start:
{
lean_object* v___x_2578_; 
lean_inc(v___y_2576_);
lean_inc_ref(v___y_2575_);
lean_inc(v___y_2574_);
lean_inc_ref(v___y_2573_);
lean_inc_ref(v___y_2572_);
lean_inc(v___y_2571_);
lean_inc_ref(v___y_2570_);
v___x_2578_ = lean_apply_10(v_f_2566_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, lean_box(0));
return v___x_2578_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0___boxed(lean_object* v_f_2579_, lean_object* v_x_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_){
_start:
{
lean_object* v_res_2591_; 
v_res_2591_ = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0(v_f_2579_, v_x_2580_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_);
lean_dec(v___y_2589_);
lean_dec_ref(v___y_2588_);
lean_dec(v___y_2587_);
lean_dec_ref(v___y_2586_);
lean_dec_ref(v___y_2585_);
lean_dec(v___y_2584_);
lean_dec_ref(v___y_2583_);
return v_res_2591_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(lean_object* v_f_2592_, lean_object* v_keys_2593_, lean_object* v_vals_2594_, lean_object* v_i_2595_, lean_object* v_acc_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_){
_start:
{
lean_object* v___x_2605_; uint8_t v___x_2606_; 
v___x_2605_ = lean_array_get_size(v_keys_2593_);
v___x_2606_ = lean_nat_dec_lt(v_i_2595_, v___x_2605_);
if (v___x_2606_ == 0)
{
lean_object* v___x_2607_; lean_object* v___x_2608_; 
lean_dec(v_i_2595_);
lean_dec_ref(v_f_2592_);
v___x_2607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2607_, 0, v_acc_2596_);
v___x_2608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2608_, 0, v___x_2607_);
return v___x_2608_;
}
else
{
lean_object* v_k_2609_; lean_object* v_v_2610_; lean_object* v___x_2611_; 
v_k_2609_ = lean_array_fget_borrowed(v_keys_2593_, v_i_2595_);
v_v_2610_ = lean_array_fget_borrowed(v_vals_2594_, v_i_2595_);
lean_inc_ref(v_f_2592_);
lean_inc(v___y_2603_);
lean_inc_ref(v___y_2602_);
lean_inc(v___y_2601_);
lean_inc_ref(v___y_2600_);
lean_inc_ref(v___y_2599_);
lean_inc(v___y_2598_);
lean_inc_ref(v___y_2597_);
lean_inc(v_v_2610_);
lean_inc(v_k_2609_);
v___x_2611_ = lean_apply_11(v_f_2592_, v_acc_2596_, v_k_2609_, v_v_2610_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_, v___y_2602_, v___y_2603_, lean_box(0));
if (lean_obj_tag(v___x_2611_) == 0)
{
lean_object* v_a_2612_; 
v_a_2612_ = lean_ctor_get(v___x_2611_, 0);
lean_inc(v_a_2612_);
if (lean_obj_tag(v_a_2612_) == 0)
{
lean_dec_ref_known(v_a_2612_, 1);
lean_dec(v_i_2595_);
lean_dec_ref(v_f_2592_);
return v___x_2611_;
}
else
{
lean_object* v_a_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
lean_dec_ref_known(v___x_2611_, 1);
v_a_2613_ = lean_ctor_get(v_a_2612_, 0);
lean_inc(v_a_2613_);
lean_dec_ref_known(v_a_2612_, 1);
v___x_2614_ = lean_unsigned_to_nat(1u);
v___x_2615_ = lean_nat_add(v_i_2595_, v___x_2614_);
lean_dec(v_i_2595_);
v_i_2595_ = v___x_2615_;
v_acc_2596_ = v_a_2613_;
goto _start;
}
}
else
{
lean_dec(v_i_2595_);
lean_dec_ref(v_f_2592_);
return v___x_2611_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg___boxed(lean_object* v_f_2617_, lean_object* v_keys_2618_, lean_object* v_vals_2619_, lean_object* v_i_2620_, lean_object* v_acc_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_){
_start:
{
lean_object* v_res_2630_; 
v_res_2630_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(v_f_2617_, v_keys_2618_, v_vals_2619_, v_i_2620_, v_acc_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_, v___y_2628_);
lean_dec(v___y_2628_);
lean_dec_ref(v___y_2627_);
lean_dec(v___y_2626_);
lean_dec_ref(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec(v___y_2623_);
lean_dec_ref(v___y_2622_);
lean_dec_ref(v_vals_2619_);
lean_dec_ref(v_keys_2618_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(lean_object* v_f_2631_, lean_object* v_as_2632_, size_t v_i_2633_, size_t v_stop_2634_, lean_object* v_b_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_){
_start:
{
lean_object* v_a_2645_; lean_object* v___y_2650_; uint8_t v___x_2653_; 
v___x_2653_ = lean_usize_dec_eq(v_i_2633_, v_stop_2634_);
if (v___x_2653_ == 0)
{
lean_object* v___x_2654_; 
v___x_2654_ = lean_array_uget_borrowed(v_as_2632_, v_i_2633_);
switch(lean_obj_tag(v___x_2654_))
{
case 0:
{
lean_object* v_key_2655_; lean_object* v_val_2656_; lean_object* v___x_2657_; 
v_key_2655_ = lean_ctor_get(v___x_2654_, 0);
v_val_2656_ = lean_ctor_get(v___x_2654_, 1);
lean_inc_ref(v_f_2631_);
lean_inc(v___y_2642_);
lean_inc_ref(v___y_2641_);
lean_inc(v___y_2640_);
lean_inc_ref(v___y_2639_);
lean_inc_ref(v___y_2638_);
lean_inc(v___y_2637_);
lean_inc_ref(v___y_2636_);
lean_inc(v_val_2656_);
lean_inc(v_key_2655_);
v___x_2657_ = lean_apply_11(v_f_2631_, v_b_2635_, v_key_2655_, v_val_2656_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, lean_box(0));
v___y_2650_ = v___x_2657_;
goto v___jp_2649_;
}
case 1:
{
lean_object* v_node_2658_; lean_object* v___x_2659_; 
v_node_2658_ = lean_ctor_get(v___x_2654_, 0);
lean_inc(v_node_2658_);
lean_inc_ref(v_f_2631_);
v___x_2659_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_2631_, v_node_2658_, v_b_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
v___y_2650_ = v___x_2659_;
goto v___jp_2649_;
}
default: 
{
v_a_2645_ = v_b_2635_;
goto v___jp_2644_;
}
}
}
else
{
lean_object* v___x_2660_; lean_object* v___x_2661_; 
lean_dec_ref(v_f_2631_);
v___x_2660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2660_, 0, v_b_2635_);
v___x_2661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2661_, 0, v___x_2660_);
return v___x_2661_;
}
v___jp_2644_:
{
size_t v___x_2646_; size_t v___x_2647_; 
v___x_2646_ = ((size_t)1ULL);
v___x_2647_ = lean_usize_add(v_i_2633_, v___x_2646_);
v_i_2633_ = v___x_2647_;
v_b_2635_ = v_a_2645_;
goto _start;
}
v___jp_2649_:
{
if (lean_obj_tag(v___y_2650_) == 0)
{
lean_object* v_a_2651_; 
v_a_2651_ = lean_ctor_get(v___y_2650_, 0);
if (lean_obj_tag(v_a_2651_) == 0)
{
lean_dec_ref(v_f_2631_);
return v___y_2650_;
}
else
{
lean_object* v_a_2652_; 
lean_inc_ref(v_a_2651_);
lean_dec_ref_known(v___y_2650_, 1);
v_a_2652_ = lean_ctor_get(v_a_2651_, 0);
lean_inc(v_a_2652_);
lean_dec_ref_known(v_a_2651_, 1);
v_a_2645_ = v_a_2652_;
goto v___jp_2644_;
}
}
else
{
lean_dec_ref(v_f_2631_);
return v___y_2650_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(lean_object* v_f_2662_, lean_object* v_x_2663_, lean_object* v_x_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_){
_start:
{
if (lean_obj_tag(v_x_2663_) == 0)
{
lean_object* v_es_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2687_; 
v_es_2673_ = lean_ctor_get(v_x_2663_, 0);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_x_2663_);
if (v_isSharedCheck_2687_ == 0)
{
v___x_2675_ = v_x_2663_;
v_isShared_2676_ = v_isSharedCheck_2687_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_es_2673_);
lean_dec(v_x_2663_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2687_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v___x_2677_; lean_object* v___x_2678_; uint8_t v___x_2679_; 
v___x_2677_ = lean_unsigned_to_nat(0u);
v___x_2678_ = lean_array_get_size(v_es_2673_);
v___x_2679_ = lean_nat_dec_lt(v___x_2677_, v___x_2678_);
if (v___x_2679_ == 0)
{
lean_object* v___x_2681_; 
lean_dec_ref(v_es_2673_);
lean_dec_ref(v_f_2662_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set_tag(v___x_2675_, 1);
lean_ctor_set(v___x_2675_, 0, v_x_2664_);
v___x_2681_ = v___x_2675_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v_x_2664_);
v___x_2681_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
lean_object* v___x_2682_; 
v___x_2682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2682_, 0, v___x_2681_);
return v___x_2682_;
}
}
else
{
size_t v___x_2684_; size_t v___x_2685_; lean_object* v___x_2686_; 
lean_del_object(v___x_2675_);
v___x_2684_ = ((size_t)0ULL);
v___x_2685_ = lean_usize_of_nat(v___x_2678_);
v___x_2686_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(v_f_2662_, v_es_2673_, v___x_2684_, v___x_2685_, v_x_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_);
lean_dec_ref(v_es_2673_);
return v___x_2686_;
}
}
}
else
{
lean_object* v_ks_2688_; lean_object* v_vs_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; 
v_ks_2688_ = lean_ctor_get(v_x_2663_, 0);
lean_inc_ref(v_ks_2688_);
v_vs_2689_ = lean_ctor_get(v_x_2663_, 1);
lean_inc_ref(v_vs_2689_);
lean_dec_ref_known(v_x_2663_, 2);
v___x_2690_ = lean_unsigned_to_nat(0u);
v___x_2691_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(v_f_2662_, v_ks_2688_, v_vs_2689_, v___x_2690_, v_x_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_);
lean_dec_ref(v_vs_2689_);
lean_dec_ref(v_ks_2688_);
return v___x_2691_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg___boxed(lean_object* v_f_2692_, lean_object* v_x_2693_, lean_object* v_x_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_){
_start:
{
lean_object* v_res_2703_; 
v_res_2703_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_2692_, v_x_2693_, v_x_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_);
lean_dec(v___y_2701_);
lean_dec_ref(v___y_2700_);
lean_dec(v___y_2699_);
lean_dec_ref(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg___boxed(lean_object* v_f_2704_, lean_object* v_as_2705_, lean_object* v_i_2706_, lean_object* v_stop_2707_, lean_object* v_b_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
size_t v_i_boxed_2717_; size_t v_stop_boxed_2718_; lean_object* v_res_2719_; 
v_i_boxed_2717_ = lean_unbox_usize(v_i_2706_);
lean_dec(v_i_2706_);
v_stop_boxed_2718_ = lean_unbox_usize(v_stop_2707_);
lean_dec(v_stop_2707_);
v_res_2719_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(v_f_2704_, v_as_2705_, v_i_boxed_2717_, v_stop_boxed_2718_, v_b_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
lean_dec(v___y_2715_);
lean_dec_ref(v___y_2714_);
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec_ref(v___y_2711_);
lean_dec(v___y_2710_);
lean_dec_ref(v___y_2709_);
lean_dec_ref(v_as_2705_);
return v_res_2719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(lean_object* v_map_2720_, lean_object* v_f_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_){
_start:
{
lean_object* v___f_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___f_2730_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_2730_, 0, v_f_2721_);
v___x_2731_ = lean_box(0);
v___x_2732_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v___f_2730_, v_map_2720_, v___x_2731_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_, v___y_2728_);
return v___x_2732_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___boxed(lean_object* v_map_2733_, lean_object* v_f_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_){
_start:
{
lean_object* v_res_2743_; 
v_res_2743_ = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(v_map_2733_, v_f_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
lean_dec(v___y_2741_);
lean_dec_ref(v___y_2740_);
lean_dec(v___y_2739_);
lean_dec_ref(v___y_2738_);
lean_dec_ref(v___y_2737_);
lean_dec(v___y_2736_);
lean_dec_ref(v___y_2735_);
return v_res_2743_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(lean_object* v_s_2744_, lean_object* v_f_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_){
_start:
{
lean_object* v_map_u2081_2754_; lean_object* v_map_u2082_2755_; lean_object* v_buckets_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; uint8_t v___x_2759_; 
v_map_u2081_2754_ = lean_ctor_get(v_s_2744_, 0);
lean_inc_ref(v_map_u2081_2754_);
v_map_u2082_2755_ = lean_ctor_get(v_s_2744_, 1);
lean_inc_ref(v_map_u2082_2755_);
lean_dec_ref(v_s_2744_);
v_buckets_2756_ = lean_ctor_get(v_map_u2081_2754_, 1);
lean_inc_ref(v_buckets_2756_);
lean_dec_ref(v_map_u2081_2754_);
v___x_2757_ = lean_unsigned_to_nat(0u);
v___x_2758_ = lean_array_get_size(v_buckets_2756_);
v___x_2759_ = lean_nat_dec_lt(v___x_2757_, v___x_2758_);
if (v___x_2759_ == 0)
{
lean_object* v___x_2760_; 
lean_dec_ref(v_buckets_2756_);
v___x_2760_ = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(v_map_u2082_2755_, v_f_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_);
return v___x_2760_;
}
else
{
lean_object* v___x_2761_; size_t v___x_2762_; size_t v___x_2763_; lean_object* v___x_2764_; 
v___x_2761_ = lean_box(0);
v___x_2762_ = ((size_t)0ULL);
v___x_2763_ = lean_usize_of_nat(v___x_2758_);
lean_inc_ref(v_f_2745_);
v___x_2764_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(v_f_2745_, v_buckets_2756_, v___x_2762_, v___x_2763_, v___x_2761_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_);
lean_dec_ref(v_buckets_2756_);
if (lean_obj_tag(v___x_2764_) == 0)
{
lean_object* v_a_2765_; 
v_a_2765_ = lean_ctor_get(v___x_2764_, 0);
if (lean_obj_tag(v_a_2765_) == 0)
{
lean_dec_ref(v_map_u2082_2755_);
lean_dec_ref(v_f_2745_);
return v___x_2764_;
}
else
{
lean_object* v___x_2766_; 
lean_dec_ref_known(v___x_2764_, 1);
v___x_2766_ = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(v_map_u2082_2755_, v_f_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_);
return v___x_2766_;
}
}
else
{
lean_dec_ref(v_map_u2082_2755_);
lean_dec_ref(v_f_2745_);
return v___x_2764_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg___boxed(lean_object* v_s_2767_, lean_object* v_f_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v_s_2767_, v_f_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_);
lean_dec(v___y_2775_);
lean_dec_ref(v___y_2774_);
lean_dec(v___y_2773_);
lean_dec_ref(v___y_2772_);
lean_dec_ref(v___y_2771_);
lean_dec(v___y_2770_);
lean_dec_ref(v___y_2769_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0(lean_object* v_f_2778_, lean_object* v_decl_2779_, lean_object* v_ci_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_){
_start:
{
lean_object* v___y_2791_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; uint8_t v___x_2832_; 
v___x_2829_ = lean_unsigned_to_nat(1u);
v___x_2830_ = lean_nat_add(v___y_2781_, v___x_2829_);
v___x_2831_ = lean_unsigned_to_nat(10000u);
v___x_2832_ = lean_nat_dec_le(v___x_2831_, v___x_2830_);
if (v___x_2832_ == 0)
{
v___y_2791_ = v___x_2830_;
goto v___jp_2790_;
}
else
{
lean_object* v___x_2833_; lean_object* v_a_2834_; lean_object* v___x_2836_; uint8_t v_isShared_2837_; uint8_t v_isSharedCheck_2850_; 
lean_dec(v___x_2830_);
v___x_2833_ = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(v___y_2784_);
v_a_2834_ = lean_ctor_get(v___x_2833_, 0);
v_isSharedCheck_2850_ = !lean_is_exclusive(v___x_2833_);
if (v_isSharedCheck_2850_ == 0)
{
v___x_2836_ = v___x_2833_;
v_isShared_2837_ = v_isSharedCheck_2850_;
goto v_resetjp_2835_;
}
else
{
lean_inc(v_a_2834_);
lean_dec(v___x_2833_);
v___x_2836_ = lean_box(0);
v_isShared_2837_ = v_isSharedCheck_2850_;
goto v_resetjp_2835_;
}
v_resetjp_2835_:
{
if (lean_obj_tag(v_a_2834_) == 0)
{
lean_object* v_a_2838_; lean_object* v___x_2840_; uint8_t v_isShared_2841_; uint8_t v_isSharedCheck_2848_; 
lean_dec_ref(v_ci_2780_);
lean_dec(v_decl_2779_);
lean_dec_ref(v_f_2778_);
v_a_2838_ = lean_ctor_get(v_a_2834_, 0);
v_isSharedCheck_2848_ = !lean_is_exclusive(v_a_2834_);
if (v_isSharedCheck_2848_ == 0)
{
v___x_2840_ = v_a_2834_;
v_isShared_2841_ = v_isSharedCheck_2848_;
goto v_resetjp_2839_;
}
else
{
lean_inc(v_a_2838_);
lean_dec(v_a_2834_);
v___x_2840_ = lean_box(0);
v_isShared_2841_ = v_isSharedCheck_2848_;
goto v_resetjp_2839_;
}
v_resetjp_2839_:
{
lean_object* v___x_2843_; 
if (v_isShared_2841_ == 0)
{
v___x_2843_ = v___x_2840_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v_a_2838_);
v___x_2843_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
lean_object* v___x_2845_; 
if (v_isShared_2837_ == 0)
{
lean_ctor_set(v___x_2836_, 0, v___x_2843_);
v___x_2845_ = v___x_2836_;
goto v_reusejp_2844_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v___x_2843_);
v___x_2845_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2844_;
}
v_reusejp_2844_:
{
return v___x_2845_;
}
}
}
}
else
{
lean_object* v___x_2849_; 
lean_dec_ref_known(v_a_2834_, 1);
lean_del_object(v___x_2836_);
v___x_2849_ = lean_unsigned_to_nat(0u);
v___y_2791_ = v___x_2849_;
goto v___jp_2790_;
}
}
}
v___jp_2790_:
{
lean_object* v___x_2792_; 
lean_inc(v___y_2788_);
lean_inc_ref(v___y_2787_);
lean_inc(v___y_2786_);
lean_inc_ref(v___y_2785_);
lean_inc_ref(v___y_2784_);
lean_inc(v___y_2783_);
lean_inc_ref(v___y_2782_);
v___x_2792_ = lean_apply_10(v_f_2778_, v_decl_2779_, v_ci_2780_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_, lean_box(0));
if (lean_obj_tag(v___x_2792_) == 0)
{
lean_object* v_a_2793_; lean_object* v___x_2795_; uint8_t v_isShared_2796_; uint8_t v_isSharedCheck_2820_; 
v_a_2793_ = lean_ctor_get(v___x_2792_, 0);
v_isSharedCheck_2820_ = !lean_is_exclusive(v___x_2792_);
if (v_isSharedCheck_2820_ == 0)
{
v___x_2795_ = v___x_2792_;
v_isShared_2796_ = v_isSharedCheck_2820_;
goto v_resetjp_2794_;
}
else
{
lean_inc(v_a_2793_);
lean_dec(v___x_2792_);
v___x_2795_ = lean_box(0);
v_isShared_2796_ = v_isSharedCheck_2820_;
goto v_resetjp_2794_;
}
v_resetjp_2794_:
{
if (lean_obj_tag(v_a_2793_) == 0)
{
lean_object* v_a_2797_; lean_object* v___x_2799_; uint8_t v_isShared_2800_; uint8_t v_isSharedCheck_2807_; 
lean_dec(v___y_2791_);
v_a_2797_ = lean_ctor_get(v_a_2793_, 0);
v_isSharedCheck_2807_ = !lean_is_exclusive(v_a_2793_);
if (v_isSharedCheck_2807_ == 0)
{
v___x_2799_ = v_a_2793_;
v_isShared_2800_ = v_isSharedCheck_2807_;
goto v_resetjp_2798_;
}
else
{
lean_inc(v_a_2797_);
lean_dec(v_a_2793_);
v___x_2799_ = lean_box(0);
v_isShared_2800_ = v_isSharedCheck_2807_;
goto v_resetjp_2798_;
}
v_resetjp_2798_:
{
lean_object* v___x_2802_; 
if (v_isShared_2800_ == 0)
{
v___x_2802_ = v___x_2799_;
goto v_reusejp_2801_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v_a_2797_);
v___x_2802_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2801_;
}
v_reusejp_2801_:
{
lean_object* v___x_2804_; 
if (v_isShared_2796_ == 0)
{
lean_ctor_set(v___x_2795_, 0, v___x_2802_);
v___x_2804_ = v___x_2795_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v___x_2802_);
v___x_2804_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
return v___x_2804_;
}
}
}
}
else
{
lean_object* v_a_2808_; lean_object* v___x_2810_; uint8_t v_isShared_2811_; uint8_t v_isSharedCheck_2819_; 
v_a_2808_ = lean_ctor_get(v_a_2793_, 0);
v_isSharedCheck_2819_ = !lean_is_exclusive(v_a_2793_);
if (v_isSharedCheck_2819_ == 0)
{
v___x_2810_ = v_a_2793_;
v_isShared_2811_ = v_isSharedCheck_2819_;
goto v_resetjp_2809_;
}
else
{
lean_inc(v_a_2808_);
lean_dec(v_a_2793_);
v___x_2810_ = lean_box(0);
v_isShared_2811_ = v_isSharedCheck_2819_;
goto v_resetjp_2809_;
}
v_resetjp_2809_:
{
lean_object* v___x_2812_; lean_object* v___x_2814_; 
v___x_2812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2812_, 0, v_a_2808_);
lean_ctor_set(v___x_2812_, 1, v___y_2791_);
if (v_isShared_2811_ == 0)
{
lean_ctor_set(v___x_2810_, 0, v___x_2812_);
v___x_2814_ = v___x_2810_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2818_; 
v_reuseFailAlloc_2818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2818_, 0, v___x_2812_);
v___x_2814_ = v_reuseFailAlloc_2818_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
lean_object* v___x_2816_; 
if (v_isShared_2796_ == 0)
{
lean_ctor_set(v___x_2795_, 0, v___x_2814_);
v___x_2816_ = v___x_2795_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2817_; 
v_reuseFailAlloc_2817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2817_, 0, v___x_2814_);
v___x_2816_ = v_reuseFailAlloc_2817_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
return v___x_2816_;
}
}
}
}
}
}
else
{
lean_object* v_a_2821_; lean_object* v___x_2823_; uint8_t v_isShared_2824_; uint8_t v_isSharedCheck_2828_; 
lean_dec(v___y_2791_);
v_a_2821_ = lean_ctor_get(v___x_2792_, 0);
v_isSharedCheck_2828_ = !lean_is_exclusive(v___x_2792_);
if (v_isSharedCheck_2828_ == 0)
{
v___x_2823_ = v___x_2792_;
v_isShared_2824_ = v_isSharedCheck_2828_;
goto v_resetjp_2822_;
}
else
{
lean_inc(v_a_2821_);
lean_dec(v___x_2792_);
v___x_2823_ = lean_box(0);
v_isShared_2824_ = v_isSharedCheck_2828_;
goto v_resetjp_2822_;
}
v_resetjp_2822_:
{
lean_object* v___x_2826_; 
if (v_isShared_2824_ == 0)
{
v___x_2826_ = v___x_2823_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v_a_2821_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
return v___x_2826_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0___boxed(lean_object* v_f_2851_, lean_object* v_decl_2852_, lean_object* v_ci_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_){
_start:
{
lean_object* v_res_2863_; 
v_res_2863_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0(v_f_2851_, v_decl_2852_, v_ci_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
lean_dec(v___y_2861_);
lean_dec_ref(v___y_2860_);
lean_dec(v___y_2859_);
lean_dec_ref(v___y_2858_);
lean_dec_ref(v___y_2857_);
lean_dec(v___y_2856_);
lean_dec_ref(v___y_2855_);
lean_dec(v___y_2854_);
return v_res_2863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(lean_object* v_f_2864_, lean_object* v_keys_2865_, lean_object* v_vals_2866_, lean_object* v_i_2867_, lean_object* v_acc_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_){
_start:
{
lean_object* v___x_2878_; uint8_t v___x_2879_; 
v___x_2878_ = lean_array_get_size(v_keys_2865_);
v___x_2879_ = lean_nat_dec_lt(v_i_2867_, v___x_2878_);
if (v___x_2879_ == 0)
{
lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; 
lean_dec(v_i_2867_);
lean_dec_ref(v_f_2864_);
v___x_2880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2880_, 0, v_acc_2868_);
lean_ctor_set(v___x_2880_, 1, v___y_2869_);
v___x_2881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2881_, 0, v___x_2880_);
v___x_2882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2882_, 0, v___x_2881_);
return v___x_2882_;
}
else
{
lean_object* v_k_2883_; lean_object* v_v_2884_; lean_object* v___x_2885_; 
v_k_2883_ = lean_array_fget_borrowed(v_keys_2865_, v_i_2867_);
v_v_2884_ = lean_array_fget_borrowed(v_vals_2866_, v_i_2867_);
lean_inc_ref(v_f_2864_);
lean_inc(v___y_2876_);
lean_inc_ref(v___y_2875_);
lean_inc(v___y_2874_);
lean_inc_ref(v___y_2873_);
lean_inc_ref(v___y_2872_);
lean_inc(v___y_2871_);
lean_inc_ref(v___y_2870_);
lean_inc(v_v_2884_);
lean_inc(v_k_2883_);
v___x_2885_ = lean_apply_12(v_f_2864_, v_acc_2868_, v_k_2883_, v_v_2884_, v___y_2869_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, lean_box(0));
if (lean_obj_tag(v___x_2885_) == 0)
{
lean_object* v_a_2886_; 
v_a_2886_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_a_2886_);
if (lean_obj_tag(v_a_2886_) == 0)
{
lean_dec_ref_known(v_a_2886_, 1);
lean_dec(v_i_2867_);
lean_dec_ref(v_f_2864_);
return v___x_2885_;
}
else
{
lean_object* v_a_2887_; lean_object* v_fst_2888_; lean_object* v_snd_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; 
lean_dec_ref_known(v___x_2885_, 1);
v_a_2887_ = lean_ctor_get(v_a_2886_, 0);
lean_inc(v_a_2887_);
lean_dec_ref_known(v_a_2886_, 1);
v_fst_2888_ = lean_ctor_get(v_a_2887_, 0);
lean_inc(v_fst_2888_);
v_snd_2889_ = lean_ctor_get(v_a_2887_, 1);
lean_inc(v_snd_2889_);
lean_dec(v_a_2887_);
v___x_2890_ = lean_unsigned_to_nat(1u);
v___x_2891_ = lean_nat_add(v_i_2867_, v___x_2890_);
lean_dec(v_i_2867_);
v_i_2867_ = v___x_2891_;
v_acc_2868_ = v_fst_2888_;
v___y_2869_ = v_snd_2889_;
goto _start;
}
}
else
{
lean_dec(v_i_2867_);
lean_dec_ref(v_f_2864_);
return v___x_2885_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg___boxed(lean_object* v_f_2893_, lean_object* v_keys_2894_, lean_object* v_vals_2895_, lean_object* v_i_2896_, lean_object* v_acc_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_){
_start:
{
lean_object* v_res_2907_; 
v_res_2907_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(v_f_2893_, v_keys_2894_, v_vals_2895_, v_i_2896_, v_acc_2897_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
lean_dec(v___y_2905_);
lean_dec_ref(v___y_2904_);
lean_dec(v___y_2903_);
lean_dec_ref(v___y_2902_);
lean_dec_ref(v___y_2901_);
lean_dec(v___y_2900_);
lean_dec_ref(v___y_2899_);
lean_dec_ref(v_vals_2895_);
lean_dec_ref(v_keys_2894_);
return v_res_2907_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(lean_object* v_f_2908_, lean_object* v_as_2909_, size_t v_i_2910_, size_t v_stop_2911_, lean_object* v_b_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_){
_start:
{
lean_object* v_fst_2923_; lean_object* v_snd_2924_; lean_object* v___y_2929_; uint8_t v___x_2934_; 
v___x_2934_ = lean_usize_dec_eq(v_i_2910_, v_stop_2911_);
if (v___x_2934_ == 0)
{
lean_object* v___x_2935_; 
v___x_2935_ = lean_array_uget_borrowed(v_as_2909_, v_i_2910_);
switch(lean_obj_tag(v___x_2935_))
{
case 0:
{
lean_object* v_key_2936_; lean_object* v_val_2937_; lean_object* v___x_2938_; 
v_key_2936_ = lean_ctor_get(v___x_2935_, 0);
v_val_2937_ = lean_ctor_get(v___x_2935_, 1);
lean_inc_ref(v_f_2908_);
lean_inc(v___y_2920_);
lean_inc_ref(v___y_2919_);
lean_inc(v___y_2918_);
lean_inc_ref(v___y_2917_);
lean_inc_ref(v___y_2916_);
lean_inc(v___y_2915_);
lean_inc_ref(v___y_2914_);
lean_inc(v_val_2937_);
lean_inc(v_key_2936_);
v___x_2938_ = lean_apply_12(v_f_2908_, v_b_2912_, v_key_2936_, v_val_2937_, v___y_2913_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, lean_box(0));
v___y_2929_ = v___x_2938_;
goto v___jp_2928_;
}
case 1:
{
lean_object* v_node_2939_; lean_object* v___x_2940_; 
v_node_2939_ = lean_ctor_get(v___x_2935_, 0);
lean_inc(v_node_2939_);
lean_inc_ref(v_f_2908_);
v___x_2940_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_2908_, v_node_2939_, v_b_2912_, v___y_2913_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
v___y_2929_ = v___x_2940_;
goto v___jp_2928_;
}
default: 
{
v_fst_2923_ = v_b_2912_;
v_snd_2924_ = v___y_2913_;
goto v___jp_2922_;
}
}
}
else
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; 
lean_dec_ref(v_f_2908_);
v___x_2941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2941_, 0, v_b_2912_);
lean_ctor_set(v___x_2941_, 1, v___y_2913_);
v___x_2942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2941_);
v___x_2943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2942_);
return v___x_2943_;
}
v___jp_2922_:
{
size_t v___x_2925_; size_t v___x_2926_; 
v___x_2925_ = ((size_t)1ULL);
v___x_2926_ = lean_usize_add(v_i_2910_, v___x_2925_);
v_i_2910_ = v___x_2926_;
v_b_2912_ = v_fst_2923_;
v___y_2913_ = v_snd_2924_;
goto _start;
}
v___jp_2928_:
{
if (lean_obj_tag(v___y_2929_) == 0)
{
lean_object* v_a_2930_; 
v_a_2930_ = lean_ctor_get(v___y_2929_, 0);
if (lean_obj_tag(v_a_2930_) == 0)
{
lean_dec_ref(v_f_2908_);
return v___y_2929_;
}
else
{
lean_object* v_a_2931_; lean_object* v_fst_2932_; lean_object* v_snd_2933_; 
lean_inc_ref(v_a_2930_);
lean_dec_ref_known(v___y_2929_, 1);
v_a_2931_ = lean_ctor_get(v_a_2930_, 0);
lean_inc(v_a_2931_);
lean_dec_ref_known(v_a_2930_, 1);
v_fst_2932_ = lean_ctor_get(v_a_2931_, 0);
lean_inc(v_fst_2932_);
v_snd_2933_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_snd_2933_);
lean_dec(v_a_2931_);
v_fst_2923_ = v_fst_2932_;
v_snd_2924_ = v_snd_2933_;
goto v___jp_2922_;
}
}
else
{
lean_dec_ref(v_f_2908_);
return v___y_2929_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(lean_object* v_f_2944_, lean_object* v_x_2945_, lean_object* v_x_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_){
_start:
{
if (lean_obj_tag(v_x_2945_) == 0)
{
lean_object* v_es_2956_; lean_object* v___x_2958_; uint8_t v_isShared_2959_; uint8_t v_isSharedCheck_2971_; 
v_es_2956_ = lean_ctor_get(v_x_2945_, 0);
v_isSharedCheck_2971_ = !lean_is_exclusive(v_x_2945_);
if (v_isSharedCheck_2971_ == 0)
{
v___x_2958_ = v_x_2945_;
v_isShared_2959_ = v_isSharedCheck_2971_;
goto v_resetjp_2957_;
}
else
{
lean_inc(v_es_2956_);
lean_dec(v_x_2945_);
v___x_2958_ = lean_box(0);
v_isShared_2959_ = v_isSharedCheck_2971_;
goto v_resetjp_2957_;
}
v_resetjp_2957_:
{
lean_object* v___x_2960_; lean_object* v___x_2961_; uint8_t v___x_2962_; 
v___x_2960_ = lean_unsigned_to_nat(0u);
v___x_2961_ = lean_array_get_size(v_es_2956_);
v___x_2962_ = lean_nat_dec_lt(v___x_2960_, v___x_2961_);
if (v___x_2962_ == 0)
{
lean_object* v___x_2963_; lean_object* v___x_2965_; 
lean_dec_ref(v_es_2956_);
lean_dec_ref(v_f_2944_);
v___x_2963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2963_, 0, v_x_2946_);
lean_ctor_set(v___x_2963_, 1, v___y_2947_);
if (v_isShared_2959_ == 0)
{
lean_ctor_set_tag(v___x_2958_, 1);
lean_ctor_set(v___x_2958_, 0, v___x_2963_);
v___x_2965_ = v___x_2958_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2967_; 
v_reuseFailAlloc_2967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2967_, 0, v___x_2963_);
v___x_2965_ = v_reuseFailAlloc_2967_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
lean_object* v___x_2966_; 
v___x_2966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2965_);
return v___x_2966_;
}
}
else
{
size_t v___x_2968_; size_t v___x_2969_; lean_object* v___x_2970_; 
lean_del_object(v___x_2958_);
v___x_2968_ = ((size_t)0ULL);
v___x_2969_ = lean_usize_of_nat(v___x_2961_);
v___x_2970_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(v_f_2944_, v_es_2956_, v___x_2968_, v___x_2969_, v_x_2946_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_, v___y_2953_, v___y_2954_);
lean_dec_ref(v_es_2956_);
return v___x_2970_;
}
}
}
else
{
lean_object* v_ks_2972_; lean_object* v_vs_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; 
v_ks_2972_ = lean_ctor_get(v_x_2945_, 0);
lean_inc_ref(v_ks_2972_);
v_vs_2973_ = lean_ctor_get(v_x_2945_, 1);
lean_inc_ref(v_vs_2973_);
lean_dec_ref_known(v_x_2945_, 2);
v___x_2974_ = lean_unsigned_to_nat(0u);
v___x_2975_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(v_f_2944_, v_ks_2972_, v_vs_2973_, v___x_2974_, v_x_2946_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_, v___y_2953_, v___y_2954_);
lean_dec_ref(v_vs_2973_);
lean_dec_ref(v_ks_2972_);
return v___x_2975_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg___boxed(lean_object* v_f_2976_, lean_object* v_x_2977_, lean_object* v_x_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_){
_start:
{
lean_object* v_res_2988_; 
v_res_2988_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_2976_, v_x_2977_, v_x_2978_, v___y_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_);
lean_dec(v___y_2986_);
lean_dec_ref(v___y_2985_);
lean_dec(v___y_2984_);
lean_dec_ref(v___y_2983_);
lean_dec_ref(v___y_2982_);
lean_dec(v___y_2981_);
lean_dec_ref(v___y_2980_);
return v_res_2988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg___boxed(lean_object* v_f_2989_, lean_object* v_as_2990_, lean_object* v_i_2991_, lean_object* v_stop_2992_, lean_object* v_b_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_){
_start:
{
size_t v_i_boxed_3003_; size_t v_stop_boxed_3004_; lean_object* v_res_3005_; 
v_i_boxed_3003_ = lean_unbox_usize(v_i_2991_);
lean_dec(v_i_2991_);
v_stop_boxed_3004_ = lean_unbox_usize(v_stop_2992_);
lean_dec(v_stop_2992_);
v_res_3005_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(v_f_2989_, v_as_2990_, v_i_boxed_3003_, v_stop_boxed_3004_, v_b_2993_, v___y_2994_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_);
lean_dec(v___y_3001_);
lean_dec_ref(v___y_3000_);
lean_dec(v___y_2999_);
lean_dec_ref(v___y_2998_);
lean_dec_ref(v___y_2997_);
lean_dec(v___y_2996_);
lean_dec_ref(v___y_2995_);
lean_dec_ref(v_as_2990_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0(lean_object* v_f_3006_, lean_object* v_x_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_){
_start:
{
lean_object* v___x_3019_; 
lean_inc(v___y_3017_);
lean_inc_ref(v___y_3016_);
lean_inc(v___y_3015_);
lean_inc_ref(v___y_3014_);
lean_inc_ref(v___y_3013_);
lean_inc(v___y_3012_);
lean_inc_ref(v___y_3011_);
v___x_3019_ = lean_apply_11(v_f_3006_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_, v___y_3017_, lean_box(0));
return v___x_3019_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0___boxed(lean_object* v_f_3020_, lean_object* v_x_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_){
_start:
{
lean_object* v_res_3033_; 
v_res_3033_ = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0(v_f_3020_, v_x_3021_, v___y_3022_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_, v___y_3029_, v___y_3030_, v___y_3031_);
lean_dec(v___y_3031_);
lean_dec_ref(v___y_3030_);
lean_dec(v___y_3029_);
lean_dec_ref(v___y_3028_);
lean_dec_ref(v___y_3027_);
lean_dec(v___y_3026_);
lean_dec_ref(v___y_3025_);
return v_res_3033_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(lean_object* v_map_3034_, lean_object* v_f_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_){
_start:
{
lean_object* v___f_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___f_3045_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0___boxed), 13, 1);
lean_closure_set(v___f_3045_, 0, v_f_3035_);
v___x_3046_ = lean_box(0);
v___x_3047_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v___f_3045_, v_map_3034_, v___x_3046_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_map_3048_, lean_object* v_f_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_){
_start:
{
lean_object* v_res_3059_; 
v_res_3059_ = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(v_map_3048_, v_f_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_);
lean_dec(v___y_3057_);
lean_dec_ref(v___y_3056_);
lean_dec(v___y_3055_);
lean_dec_ref(v___y_3054_);
lean_dec_ref(v___y_3053_);
lean_dec(v___y_3052_);
lean_dec_ref(v___y_3051_);
return v_res_3059_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2(lean_object* v_f_3060_, lean_object* v_x_3061_, lean_object* v_x_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_){
_start:
{
if (lean_obj_tag(v_x_3062_) == 0)
{
lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; 
lean_dec_ref(v_f_3060_);
v___x_3072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3072_, 0, v_x_3061_);
lean_ctor_set(v___x_3072_, 1, v___y_3063_);
v___x_3073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3073_, 0, v___x_3072_);
v___x_3074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3074_, 0, v___x_3073_);
return v___x_3074_;
}
else
{
lean_object* v_key_3075_; lean_object* v_value_3076_; lean_object* v_tail_3077_; lean_object* v___x_3078_; 
v_key_3075_ = lean_ctor_get(v_x_3062_, 0);
lean_inc(v_key_3075_);
v_value_3076_ = lean_ctor_get(v_x_3062_, 1);
lean_inc(v_value_3076_);
v_tail_3077_ = lean_ctor_get(v_x_3062_, 2);
lean_inc(v_tail_3077_);
lean_dec_ref_known(v_x_3062_, 3);
lean_inc_ref(v_f_3060_);
lean_inc(v___y_3070_);
lean_inc_ref(v___y_3069_);
lean_inc(v___y_3068_);
lean_inc_ref(v___y_3067_);
lean_inc_ref(v___y_3066_);
lean_inc(v___y_3065_);
lean_inc_ref(v___y_3064_);
v___x_3078_ = lean_apply_11(v_f_3060_, v_key_3075_, v_value_3076_, v___y_3063_, v___y_3064_, v___y_3065_, v___y_3066_, v___y_3067_, v___y_3068_, v___y_3069_, v___y_3070_, lean_box(0));
if (lean_obj_tag(v___x_3078_) == 0)
{
lean_object* v_a_3079_; 
v_a_3079_ = lean_ctor_get(v___x_3078_, 0);
lean_inc(v_a_3079_);
if (lean_obj_tag(v_a_3079_) == 0)
{
lean_dec_ref_known(v_a_3079_, 1);
lean_dec(v_tail_3077_);
lean_dec_ref(v_f_3060_);
return v___x_3078_;
}
else
{
lean_object* v_a_3080_; lean_object* v_fst_3081_; lean_object* v_snd_3082_; 
lean_dec_ref_known(v___x_3078_, 1);
v_a_3080_ = lean_ctor_get(v_a_3079_, 0);
lean_inc(v_a_3080_);
lean_dec_ref_known(v_a_3079_, 1);
v_fst_3081_ = lean_ctor_get(v_a_3080_, 0);
lean_inc(v_fst_3081_);
v_snd_3082_ = lean_ctor_get(v_a_3080_, 1);
lean_inc(v_snd_3082_);
lean_dec(v_a_3080_);
v_x_3061_ = v_fst_3081_;
v_x_3062_ = v_tail_3077_;
v___y_3063_ = v_snd_3082_;
goto _start;
}
}
else
{
lean_dec(v_tail_3077_);
lean_dec_ref(v_f_3060_);
return v___x_3078_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2___boxed(lean_object* v_f_3084_, lean_object* v_x_3085_, lean_object* v_x_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_){
_start:
{
lean_object* v_res_3096_; 
v_res_3096_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2(v_f_3084_, v_x_3085_, v_x_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_, v___y_3093_, v___y_3094_);
lean_dec(v___y_3094_);
lean_dec_ref(v___y_3093_);
lean_dec(v___y_3092_);
lean_dec_ref(v___y_3091_);
lean_dec_ref(v___y_3090_);
lean_dec(v___y_3089_);
lean_dec_ref(v___y_3088_);
return v_res_3096_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4(lean_object* v_f_3097_, lean_object* v_as_3098_, size_t v_i_3099_, size_t v_stop_3100_, lean_object* v_b_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_){
_start:
{
uint8_t v___x_3111_; 
v___x_3111_ = lean_usize_dec_eq(v_i_3099_, v_stop_3100_);
if (v___x_3111_ == 0)
{
lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; 
v___x_3112_ = lean_array_uget_borrowed(v_as_3098_, v_i_3099_);
v___x_3113_ = lean_box(0);
lean_inc(v___x_3112_);
lean_inc_ref(v_f_3097_);
v___x_3114_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2(v_f_3097_, v___x_3113_, v___x_3112_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_, v___y_3109_);
if (lean_obj_tag(v___x_3114_) == 0)
{
lean_object* v_a_3115_; 
v_a_3115_ = lean_ctor_get(v___x_3114_, 0);
if (lean_obj_tag(v_a_3115_) == 0)
{
lean_dec_ref(v_f_3097_);
return v___x_3114_;
}
else
{
lean_object* v_a_3116_; lean_object* v_fst_3117_; lean_object* v_snd_3118_; size_t v___x_3119_; size_t v___x_3120_; 
lean_inc_ref(v_a_3115_);
lean_dec_ref_known(v___x_3114_, 1);
v_a_3116_ = lean_ctor_get(v_a_3115_, 0);
lean_inc(v_a_3116_);
lean_dec_ref_known(v_a_3115_, 1);
v_fst_3117_ = lean_ctor_get(v_a_3116_, 0);
lean_inc(v_fst_3117_);
v_snd_3118_ = lean_ctor_get(v_a_3116_, 1);
lean_inc(v_snd_3118_);
lean_dec(v_a_3116_);
v___x_3119_ = ((size_t)1ULL);
v___x_3120_ = lean_usize_add(v_i_3099_, v___x_3119_);
v_i_3099_ = v___x_3120_;
v_b_3101_ = v_fst_3117_;
v___y_3102_ = v_snd_3118_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_3097_);
return v___x_3114_;
}
}
else
{
lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; 
lean_dec_ref(v_f_3097_);
v___x_3122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3122_, 0, v_b_3101_);
lean_ctor_set(v___x_3122_, 1, v___y_3102_);
v___x_3123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3123_, 0, v___x_3122_);
v___x_3124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3124_, 0, v___x_3123_);
return v___x_3124_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4___boxed(lean_object* v_f_3125_, lean_object* v_as_3126_, lean_object* v_i_3127_, lean_object* v_stop_3128_, lean_object* v_b_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_){
_start:
{
size_t v_i_boxed_3139_; size_t v_stop_boxed_3140_; lean_object* v_res_3141_; 
v_i_boxed_3139_ = lean_unbox_usize(v_i_3127_);
lean_dec(v_i_3127_);
v_stop_boxed_3140_ = lean_unbox_usize(v_stop_3128_);
lean_dec(v_stop_3128_);
v_res_3141_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4(v_f_3125_, v_as_3126_, v_i_boxed_3139_, v_stop_boxed_3140_, v_b_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_);
lean_dec(v___y_3137_);
lean_dec_ref(v___y_3136_);
lean_dec(v___y_3135_);
lean_dec_ref(v___y_3134_);
lean_dec_ref(v___y_3133_);
lean_dec(v___y_3132_);
lean_dec_ref(v___y_3131_);
lean_dec_ref(v_as_3126_);
return v_res_3141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0(lean_object* v_env_3142_, lean_object* v_f_3143_, lean_object* v_name_3144_, lean_object* v_c_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_){
_start:
{
uint8_t v___x_3155_; 
lean_inc(v_name_3144_);
v___x_3155_ = l_Lean_Meta_allowCompletion(v_env_3142_, v_name_3144_);
if (v___x_3155_ == 0)
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; 
lean_dec_ref(v_c_3145_);
lean_dec(v_name_3144_);
lean_dec_ref(v_f_3143_);
v___x_3156_ = lean_box(0);
v___x_3157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3156_);
lean_ctor_set(v___x_3157_, 1, v___y_3146_);
v___x_3158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3158_, 0, v___x_3157_);
v___x_3159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3159_, 0, v___x_3158_);
return v___x_3159_;
}
else
{
lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; 
lean_inc_ref(v_c_3145_);
v___x_3160_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_getCompletionKindForDecl___boxed), 6, 1);
lean_closure_set(v___x_3160_, 0, v_c_3145_);
lean_inc(v_name_3144_);
v___x_3161_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_getCompletionTagsForDecl___boxed), 6, 1);
lean_closure_set(v___x_3161_, 0, v_name_3144_);
v___x_3162_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3162_, 0, v_c_3145_);
lean_ctor_set(v___x_3162_, 1, v___x_3160_);
lean_ctor_set(v___x_3162_, 2, v___x_3161_);
lean_inc(v___y_3153_);
lean_inc_ref(v___y_3152_);
lean_inc(v___y_3151_);
lean_inc_ref(v___y_3150_);
lean_inc_ref(v___y_3149_);
lean_inc(v___y_3148_);
lean_inc_ref(v___y_3147_);
v___x_3163_ = lean_apply_11(v_f_3143_, v_name_3144_, v___x_3162_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, lean_box(0));
return v___x_3163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0___boxed(lean_object* v_env_3164_, lean_object* v_f_3165_, lean_object* v_name_3166_, lean_object* v_c_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_){
_start:
{
lean_object* v_res_3177_; 
v_res_3177_ = l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0(v_env_3164_, v_f_3165_, v_name_3166_, v_c_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
lean_dec(v___y_3175_);
lean_dec_ref(v___y_3174_);
lean_dec(v___y_3173_);
lean_dec_ref(v___y_3172_);
lean_dec_ref(v___y_3171_);
lean_dec(v___y_3170_);
lean_dec_ref(v___y_3169_);
return v_res_3177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0(lean_object* v_f_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_){
_start:
{
lean_object* v___x_3188_; lean_object* v_env_3189_; lean_object* v___f_3190_; lean_object* v___x_3191_; 
v___x_3188_ = lean_st_ref_get(v___y_3186_);
v_env_3189_ = lean_ctor_get(v___x_3188_, 0);
lean_inc_ref_n(v_env_3189_, 3);
lean_dec(v___x_3188_);
lean_inc_ref(v_f_3178_);
v___f_3190_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0___boxed), 13, 2);
lean_closure_set(v___f_3190_, 0, v_env_3189_);
lean_closure_set(v___f_3190_, 1, v_f_3178_);
v___x_3191_ = l_Lean_Server_Completion_getEligibleHeaderDecls(v_env_3189_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_);
if (lean_obj_tag(v___x_3191_) == 0)
{
lean_object* v_a_3192_; lean_object* v_buckets_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; uint8_t v___x_3196_; 
v_a_3192_ = lean_ctor_get(v___x_3191_, 0);
lean_inc(v_a_3192_);
lean_dec_ref_known(v___x_3191_, 1);
v_buckets_3193_ = lean_ctor_get(v_a_3192_, 1);
lean_inc_ref(v_buckets_3193_);
lean_dec(v_a_3192_);
v___x_3194_ = lean_unsigned_to_nat(0u);
v___x_3195_ = lean_array_get_size(v_buckets_3193_);
v___x_3196_ = lean_nat_dec_lt(v___x_3194_, v___x_3195_);
if (v___x_3196_ == 0)
{
lean_object* v___x_3197_; lean_object* v_map_u2082_3198_; lean_object* v___x_3199_; 
lean_dec_ref(v_buckets_3193_);
lean_dec_ref(v_f_3178_);
v___x_3197_ = l_Lean_Environment_constants(v_env_3189_);
v_map_u2082_3198_ = lean_ctor_get(v___x_3197_, 1);
lean_inc_ref(v_map_u2082_3198_);
lean_dec_ref(v___x_3197_);
v___x_3199_ = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(v_map_u2082_3198_, v___f_3190_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_);
return v___x_3199_;
}
else
{
lean_object* v___x_3200_; size_t v___x_3201_; size_t v___x_3202_; lean_object* v___x_3203_; 
v___x_3200_ = lean_box(0);
v___x_3201_ = ((size_t)0ULL);
v___x_3202_ = lean_usize_of_nat(v___x_3195_);
v___x_3203_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4(v_f_3178_, v_buckets_3193_, v___x_3201_, v___x_3202_, v___x_3200_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_);
lean_dec_ref(v_buckets_3193_);
if (lean_obj_tag(v___x_3203_) == 0)
{
lean_object* v_a_3204_; 
v_a_3204_ = lean_ctor_get(v___x_3203_, 0);
if (lean_obj_tag(v_a_3204_) == 0)
{
lean_dec_ref(v___f_3190_);
lean_dec_ref(v_env_3189_);
return v___x_3203_;
}
else
{
lean_object* v_a_3205_; lean_object* v_snd_3206_; lean_object* v___x_3207_; lean_object* v_map_u2082_3208_; lean_object* v___x_3209_; 
lean_inc_ref(v_a_3204_);
lean_dec_ref_known(v___x_3203_, 1);
v_a_3205_ = lean_ctor_get(v_a_3204_, 0);
lean_inc(v_a_3205_);
lean_dec_ref_known(v_a_3204_, 1);
v_snd_3206_ = lean_ctor_get(v_a_3205_, 1);
lean_inc(v_snd_3206_);
lean_dec(v_a_3205_);
v___x_3207_ = l_Lean_Environment_constants(v_env_3189_);
v_map_u2082_3208_ = lean_ctor_get(v___x_3207_, 1);
lean_inc_ref(v_map_u2082_3208_);
lean_dec_ref(v___x_3207_);
v___x_3209_ = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(v_map_u2082_3208_, v___f_3190_, v_snd_3206_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_);
return v___x_3209_;
}
}
else
{
lean_dec_ref(v___f_3190_);
lean_dec_ref(v_env_3189_);
return v___x_3203_;
}
}
}
else
{
lean_object* v_a_3210_; lean_object* v___x_3212_; uint8_t v_isShared_3213_; uint8_t v_isSharedCheck_3217_; 
lean_dec_ref(v___f_3190_);
lean_dec_ref(v_env_3189_);
lean_dec(v___y_3179_);
lean_dec_ref(v_f_3178_);
v_a_3210_ = lean_ctor_get(v___x_3191_, 0);
v_isSharedCheck_3217_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3217_ == 0)
{
v___x_3212_ = v___x_3191_;
v_isShared_3213_ = v_isSharedCheck_3217_;
goto v_resetjp_3211_;
}
else
{
lean_inc(v_a_3210_);
lean_dec(v___x_3191_);
v___x_3212_ = lean_box(0);
v_isShared_3213_ = v_isSharedCheck_3217_;
goto v_resetjp_3211_;
}
v_resetjp_3211_:
{
lean_object* v___x_3215_; 
if (v_isShared_3213_ == 0)
{
v___x_3215_ = v___x_3212_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3216_; 
v_reuseFailAlloc_3216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3216_, 0, v_a_3210_);
v___x_3215_ = v_reuseFailAlloc_3216_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
return v___x_3215_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___boxed(lean_object* v_f_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_){
_start:
{
lean_object* v_res_3228_; 
v_res_3228_ = l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0(v_f_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
lean_dec(v___y_3226_);
lean_dec_ref(v___y_3225_);
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_dec_ref(v___y_3222_);
lean_dec(v___y_3221_);
lean_dec_ref(v___y_3220_);
return v_res_3228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(lean_object* v_f_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_){
_start:
{
lean_object* v___f_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; 
v___f_3238_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0___boxed), 12, 1);
lean_closure_set(v___f_3238_, 0, v_f_3229_);
v___x_3239_ = lean_unsigned_to_nat(0u);
v___x_3240_ = l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0(v___f_3238_, v___x_3239_, v___y_3230_, v___y_3231_, v___y_3232_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_);
if (lean_obj_tag(v___x_3240_) == 0)
{
lean_object* v_a_3241_; lean_object* v___x_3243_; uint8_t v_isShared_3244_; uint8_t v_isSharedCheck_3260_; 
v_a_3241_ = lean_ctor_get(v___x_3240_, 0);
v_isSharedCheck_3260_ = !lean_is_exclusive(v___x_3240_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3243_ = v___x_3240_;
v_isShared_3244_ = v_isSharedCheck_3260_;
goto v_resetjp_3242_;
}
else
{
lean_inc(v_a_3241_);
lean_dec(v___x_3240_);
v___x_3243_ = lean_box(0);
v_isShared_3244_ = v_isSharedCheck_3260_;
goto v_resetjp_3242_;
}
v_resetjp_3242_:
{
if (lean_obj_tag(v_a_3241_) == 0)
{
lean_object* v_a_3245_; lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3255_; 
v_a_3245_ = lean_ctor_get(v_a_3241_, 0);
v_isSharedCheck_3255_ = !lean_is_exclusive(v_a_3241_);
if (v_isSharedCheck_3255_ == 0)
{
v___x_3247_ = v_a_3241_;
v_isShared_3248_ = v_isSharedCheck_3255_;
goto v_resetjp_3246_;
}
else
{
lean_inc(v_a_3245_);
lean_dec(v_a_3241_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3255_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v___x_3250_; 
if (v_isShared_3248_ == 0)
{
v___x_3250_ = v___x_3247_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3254_; 
v_reuseFailAlloc_3254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3254_, 0, v_a_3245_);
v___x_3250_ = v_reuseFailAlloc_3254_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
lean_object* v___x_3252_; 
if (v_isShared_3244_ == 0)
{
lean_ctor_set(v___x_3243_, 0, v___x_3250_);
v___x_3252_ = v___x_3243_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3253_; 
v_reuseFailAlloc_3253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3253_, 0, v___x_3250_);
v___x_3252_ = v_reuseFailAlloc_3253_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
return v___x_3252_;
}
}
}
}
else
{
lean_object* v___x_3256_; lean_object* v___x_3258_; 
lean_dec_ref_known(v_a_3241_, 1);
v___x_3256_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_3244_ == 0)
{
lean_ctor_set(v___x_3243_, 0, v___x_3256_);
v___x_3258_ = v___x_3243_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v___x_3256_);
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
else
{
lean_object* v_a_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3268_; 
v_a_3261_ = lean_ctor_get(v___x_3240_, 0);
v_isSharedCheck_3268_ = !lean_is_exclusive(v___x_3240_);
if (v_isSharedCheck_3268_ == 0)
{
v___x_3263_ = v___x_3240_;
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_a_3261_);
lean_dec(v___x_3240_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v___x_3266_; 
if (v_isShared_3264_ == 0)
{
v___x_3266_ = v___x_3263_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v_a_3261_);
v___x_3266_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
return v___x_3266_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___boxed(lean_object* v_f_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_){
_start:
{
lean_object* v_res_3278_; 
v_res_3278_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(v_f_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_);
lean_dec(v___y_3276_);
lean_dec_ref(v___y_3275_);
lean_dec(v___y_3274_);
lean_dec_ref(v___y_3273_);
lean_dec_ref(v___y_3272_);
lean_dec(v___y_3271_);
lean_dec_ref(v___y_3270_);
return v_res_3278_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(lean_object* v_id_3281_, uint8_t v_danglingDot_3282_, lean_object* v_as_3283_, size_t v_sz_3284_, size_t v_i_3285_, lean_object* v_b_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_){
_start:
{
uint8_t v___x_3290_; 
v___x_3290_ = lean_usize_dec_lt(v_i_3285_, v_sz_3284_);
if (v___x_3290_ == 0)
{
lean_object* v___x_3291_; lean_object* v___x_3292_; 
v___x_3291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3291_, 0, v_b_3286_);
v___x_3292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3292_, 0, v___x_3291_);
return v___x_3292_;
}
else
{
lean_object* v_snd_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3346_; 
v_snd_3293_ = lean_ctor_get(v_b_3286_, 1);
v_isSharedCheck_3346_ = !lean_is_exclusive(v_b_3286_);
if (v_isSharedCheck_3346_ == 0)
{
lean_object* v_unused_3347_; 
v_unused_3347_ = lean_ctor_get(v_b_3286_, 0);
lean_dec(v_unused_3347_);
v___x_3295_ = v_b_3286_;
v_isShared_3296_ = v_isSharedCheck_3346_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_snd_3293_);
lean_dec(v_b_3286_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3346_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v___x_3297_; lean_object* v_a_3299_; lean_object* v_a_3306_; 
v___x_3297_ = lean_box(0);
v_a_3306_ = lean_array_uget(v_as_3283_, v_i_3285_);
if (lean_obj_tag(v_a_3306_) == 0)
{
v_a_3299_ = v_snd_3293_;
goto v___jp_3298_;
}
else
{
lean_object* v_val_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3345_; 
lean_dec(v_snd_3293_);
v_val_3307_ = lean_ctor_get(v_a_3306_, 0);
v_isSharedCheck_3345_ = !lean_is_exclusive(v_a_3306_);
if (v_isSharedCheck_3345_ == 0)
{
v___x_3309_ = v_a_3306_;
v_isShared_3310_ = v_isSharedCheck_3345_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_val_3307_);
lean_dec(v_a_3306_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3345_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v___x_3311_; lean_object* v___x_3312_; uint8_t v___x_3313_; 
v___x_3311_ = lean_box(0);
v___x_3312_ = l_Lean_LocalDecl_userName(v_val_3307_);
v___x_3313_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3281_, v___x_3312_, v_danglingDot_3282_);
if (v___x_3313_ == 0)
{
lean_dec(v___x_3312_);
lean_del_object(v___x_3309_);
lean_dec(v_val_3307_);
v_a_3299_ = v___x_3311_;
goto v___jp_3298_;
}
else
{
lean_object* v___x_3314_; lean_object* v___x_3316_; 
v___x_3314_ = l_Lean_LocalDecl_fvarId(v_val_3307_);
lean_dec(v_val_3307_);
if (v_isShared_3310_ == 0)
{
lean_ctor_set(v___x_3309_, 0, v___x_3314_);
v___x_3316_ = v___x_3309_;
goto v_reusejp_3315_;
}
else
{
lean_object* v_reuseFailAlloc_3344_; 
v_reuseFailAlloc_3344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3344_, 0, v___x_3314_);
v___x_3316_ = v_reuseFailAlloc_3344_;
goto v_reusejp_3315_;
}
v_reusejp_3315_:
{
uint8_t v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; 
v___x_3317_ = 5;
v___x_3318_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0));
v___x_3319_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_3312_, v___x_3316_, v___x_3317_, v___x_3318_, v___y_3287_, v___y_3288_);
if (lean_obj_tag(v___x_3319_) == 0)
{
lean_object* v_a_3320_; lean_object* v___x_3322_; uint8_t v_isShared_3323_; uint8_t v_isSharedCheck_3335_; 
v_a_3320_ = lean_ctor_get(v___x_3319_, 0);
v_isSharedCheck_3335_ = !lean_is_exclusive(v___x_3319_);
if (v_isSharedCheck_3335_ == 0)
{
v___x_3322_ = v___x_3319_;
v_isShared_3323_ = v_isSharedCheck_3335_;
goto v_resetjp_3321_;
}
else
{
lean_inc(v_a_3320_);
lean_dec(v___x_3319_);
v___x_3322_ = lean_box(0);
v_isShared_3323_ = v_isSharedCheck_3335_;
goto v_resetjp_3321_;
}
v_resetjp_3321_:
{
if (lean_obj_tag(v_a_3320_) == 0)
{
lean_object* v_a_3324_; lean_object* v___x_3326_; uint8_t v_isShared_3327_; uint8_t v_isSharedCheck_3334_; 
lean_del_object(v___x_3295_);
v_a_3324_ = lean_ctor_get(v_a_3320_, 0);
v_isSharedCheck_3334_ = !lean_is_exclusive(v_a_3320_);
if (v_isSharedCheck_3334_ == 0)
{
v___x_3326_ = v_a_3320_;
v_isShared_3327_ = v_isSharedCheck_3334_;
goto v_resetjp_3325_;
}
else
{
lean_inc(v_a_3324_);
lean_dec(v_a_3320_);
v___x_3326_ = lean_box(0);
v_isShared_3327_ = v_isSharedCheck_3334_;
goto v_resetjp_3325_;
}
v_resetjp_3325_:
{
lean_object* v___x_3329_; 
if (v_isShared_3327_ == 0)
{
v___x_3329_ = v___x_3326_;
goto v_reusejp_3328_;
}
else
{
lean_object* v_reuseFailAlloc_3333_; 
v_reuseFailAlloc_3333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3333_, 0, v_a_3324_);
v___x_3329_ = v_reuseFailAlloc_3333_;
goto v_reusejp_3328_;
}
v_reusejp_3328_:
{
lean_object* v___x_3331_; 
if (v_isShared_3323_ == 0)
{
lean_ctor_set(v___x_3322_, 0, v___x_3329_);
v___x_3331_ = v___x_3322_;
goto v_reusejp_3330_;
}
else
{
lean_object* v_reuseFailAlloc_3332_; 
v_reuseFailAlloc_3332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3332_, 0, v___x_3329_);
v___x_3331_ = v_reuseFailAlloc_3332_;
goto v_reusejp_3330_;
}
v_reusejp_3330_:
{
return v___x_3331_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_3320_, 1);
lean_del_object(v___x_3322_);
v_a_3299_ = v___x_3311_;
goto v___jp_3298_;
}
}
}
else
{
lean_object* v_a_3336_; lean_object* v___x_3338_; uint8_t v_isShared_3339_; uint8_t v_isSharedCheck_3343_; 
lean_del_object(v___x_3295_);
v_a_3336_ = lean_ctor_get(v___x_3319_, 0);
v_isSharedCheck_3343_ = !lean_is_exclusive(v___x_3319_);
if (v_isSharedCheck_3343_ == 0)
{
v___x_3338_ = v___x_3319_;
v_isShared_3339_ = v_isSharedCheck_3343_;
goto v_resetjp_3337_;
}
else
{
lean_inc(v_a_3336_);
lean_dec(v___x_3319_);
v___x_3338_ = lean_box(0);
v_isShared_3339_ = v_isSharedCheck_3343_;
goto v_resetjp_3337_;
}
v_resetjp_3337_:
{
lean_object* v___x_3341_; 
if (v_isShared_3339_ == 0)
{
v___x_3341_ = v___x_3338_;
goto v_reusejp_3340_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v_a_3336_);
v___x_3341_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3340_;
}
v_reusejp_3340_:
{
return v___x_3341_;
}
}
}
}
}
}
}
v___jp_3298_:
{
lean_object* v___x_3301_; 
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 1, v_a_3299_);
lean_ctor_set(v___x_3295_, 0, v___x_3297_);
v___x_3301_ = v___x_3295_;
goto v_reusejp_3300_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v___x_3297_);
lean_ctor_set(v_reuseFailAlloc_3305_, 1, v_a_3299_);
v___x_3301_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3300_;
}
v_reusejp_3300_:
{
size_t v___x_3302_; size_t v___x_3303_; 
v___x_3302_ = ((size_t)1ULL);
v___x_3303_ = lean_usize_add(v_i_3285_, v___x_3302_);
v_i_3285_ = v___x_3303_;
v_b_3286_ = v___x_3301_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___boxed(lean_object* v_id_3348_, lean_object* v_danglingDot_3349_, lean_object* v_as_3350_, lean_object* v_sz_3351_, lean_object* v_i_3352_, lean_object* v_b_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_){
_start:
{
uint8_t v_danglingDot_boxed_3357_; size_t v_sz_boxed_3358_; size_t v_i_boxed_3359_; lean_object* v_res_3360_; 
v_danglingDot_boxed_3357_ = lean_unbox(v_danglingDot_3349_);
v_sz_boxed_3358_ = lean_unbox_usize(v_sz_3351_);
lean_dec(v_sz_3351_);
v_i_boxed_3359_ = lean_unbox_usize(v_i_3352_);
lean_dec(v_i_3352_);
v_res_3360_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(v_id_3348_, v_danglingDot_boxed_3357_, v_as_3350_, v_sz_boxed_3358_, v_i_boxed_3359_, v_b_3353_, v___y_3354_, v___y_3355_);
lean_dec(v___y_3355_);
lean_dec_ref(v___y_3354_);
lean_dec_ref(v_as_3350_);
lean_dec(v_id_3348_);
return v_res_3360_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17(lean_object* v_id_3361_, uint8_t v_danglingDot_3362_, lean_object* v_as_3363_, size_t v_sz_3364_, size_t v_i_3365_, lean_object* v_b_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_){
_start:
{
uint8_t v___x_3375_; 
v___x_3375_ = lean_usize_dec_lt(v_i_3365_, v_sz_3364_);
if (v___x_3375_ == 0)
{
lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3376_, 0, v_b_3366_);
v___x_3377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3377_, 0, v___x_3376_);
return v___x_3377_;
}
else
{
lean_object* v_snd_3378_; lean_object* v___x_3380_; uint8_t v_isShared_3381_; uint8_t v_isSharedCheck_3431_; 
v_snd_3378_ = lean_ctor_get(v_b_3366_, 1);
v_isSharedCheck_3431_ = !lean_is_exclusive(v_b_3366_);
if (v_isSharedCheck_3431_ == 0)
{
lean_object* v_unused_3432_; 
v_unused_3432_ = lean_ctor_get(v_b_3366_, 0);
lean_dec(v_unused_3432_);
v___x_3380_ = v_b_3366_;
v_isShared_3381_ = v_isSharedCheck_3431_;
goto v_resetjp_3379_;
}
else
{
lean_inc(v_snd_3378_);
lean_dec(v_b_3366_);
v___x_3380_ = lean_box(0);
v_isShared_3381_ = v_isSharedCheck_3431_;
goto v_resetjp_3379_;
}
v_resetjp_3379_:
{
lean_object* v___x_3382_; lean_object* v_a_3384_; lean_object* v_a_3391_; 
v___x_3382_ = lean_box(0);
v_a_3391_ = lean_array_uget(v_as_3363_, v_i_3365_);
if (lean_obj_tag(v_a_3391_) == 0)
{
v_a_3384_ = v_snd_3378_;
goto v___jp_3383_;
}
else
{
lean_object* v_val_3392_; lean_object* v___x_3394_; uint8_t v_isShared_3395_; uint8_t v_isSharedCheck_3430_; 
lean_dec(v_snd_3378_);
v_val_3392_ = lean_ctor_get(v_a_3391_, 0);
v_isSharedCheck_3430_ = !lean_is_exclusive(v_a_3391_);
if (v_isSharedCheck_3430_ == 0)
{
v___x_3394_ = v_a_3391_;
v_isShared_3395_ = v_isSharedCheck_3430_;
goto v_resetjp_3393_;
}
else
{
lean_inc(v_val_3392_);
lean_dec(v_a_3391_);
v___x_3394_ = lean_box(0);
v_isShared_3395_ = v_isSharedCheck_3430_;
goto v_resetjp_3393_;
}
v_resetjp_3393_:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; uint8_t v___x_3398_; 
v___x_3396_ = lean_box(0);
v___x_3397_ = l_Lean_LocalDecl_userName(v_val_3392_);
v___x_3398_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3361_, v___x_3397_, v_danglingDot_3362_);
if (v___x_3398_ == 0)
{
lean_dec(v___x_3397_);
lean_del_object(v___x_3394_);
lean_dec(v_val_3392_);
v_a_3384_ = v___x_3396_;
goto v___jp_3383_;
}
else
{
lean_object* v___x_3399_; lean_object* v___x_3401_; 
v___x_3399_ = l_Lean_LocalDecl_fvarId(v_val_3392_);
lean_dec(v_val_3392_);
if (v_isShared_3395_ == 0)
{
lean_ctor_set(v___x_3394_, 0, v___x_3399_);
v___x_3401_ = v___x_3394_;
goto v_reusejp_3400_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v___x_3399_);
v___x_3401_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3400_;
}
v_reusejp_3400_:
{
uint8_t v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; 
v___x_3402_ = 5;
v___x_3403_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0));
v___x_3404_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_3397_, v___x_3401_, v___x_3402_, v___x_3403_, v___y_3367_, v___y_3368_);
if (lean_obj_tag(v___x_3404_) == 0)
{
lean_object* v_a_3405_; lean_object* v___x_3407_; uint8_t v_isShared_3408_; uint8_t v_isSharedCheck_3420_; 
v_a_3405_ = lean_ctor_get(v___x_3404_, 0);
v_isSharedCheck_3420_ = !lean_is_exclusive(v___x_3404_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3407_ = v___x_3404_;
v_isShared_3408_ = v_isSharedCheck_3420_;
goto v_resetjp_3406_;
}
else
{
lean_inc(v_a_3405_);
lean_dec(v___x_3404_);
v___x_3407_ = lean_box(0);
v_isShared_3408_ = v_isSharedCheck_3420_;
goto v_resetjp_3406_;
}
v_resetjp_3406_:
{
if (lean_obj_tag(v_a_3405_) == 0)
{
lean_object* v_a_3409_; lean_object* v___x_3411_; uint8_t v_isShared_3412_; uint8_t v_isSharedCheck_3419_; 
lean_del_object(v___x_3380_);
v_a_3409_ = lean_ctor_get(v_a_3405_, 0);
v_isSharedCheck_3419_ = !lean_is_exclusive(v_a_3405_);
if (v_isSharedCheck_3419_ == 0)
{
v___x_3411_ = v_a_3405_;
v_isShared_3412_ = v_isSharedCheck_3419_;
goto v_resetjp_3410_;
}
else
{
lean_inc(v_a_3409_);
lean_dec(v_a_3405_);
v___x_3411_ = lean_box(0);
v_isShared_3412_ = v_isSharedCheck_3419_;
goto v_resetjp_3410_;
}
v_resetjp_3410_:
{
lean_object* v___x_3414_; 
if (v_isShared_3412_ == 0)
{
v___x_3414_ = v___x_3411_;
goto v_reusejp_3413_;
}
else
{
lean_object* v_reuseFailAlloc_3418_; 
v_reuseFailAlloc_3418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3418_, 0, v_a_3409_);
v___x_3414_ = v_reuseFailAlloc_3418_;
goto v_reusejp_3413_;
}
v_reusejp_3413_:
{
lean_object* v___x_3416_; 
if (v_isShared_3408_ == 0)
{
lean_ctor_set(v___x_3407_, 0, v___x_3414_);
v___x_3416_ = v___x_3407_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3417_; 
v_reuseFailAlloc_3417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3417_, 0, v___x_3414_);
v___x_3416_ = v_reuseFailAlloc_3417_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
return v___x_3416_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_3405_, 1);
lean_del_object(v___x_3407_);
v_a_3384_ = v___x_3396_;
goto v___jp_3383_;
}
}
}
else
{
lean_object* v_a_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3428_; 
lean_del_object(v___x_3380_);
v_a_3421_ = lean_ctor_get(v___x_3404_, 0);
v_isSharedCheck_3428_ = !lean_is_exclusive(v___x_3404_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3423_ = v___x_3404_;
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_a_3421_);
lean_dec(v___x_3404_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3426_; 
if (v_isShared_3424_ == 0)
{
v___x_3426_ = v___x_3423_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v_a_3421_);
v___x_3426_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
return v___x_3426_;
}
}
}
}
}
}
}
v___jp_3383_:
{
lean_object* v___x_3386_; 
if (v_isShared_3381_ == 0)
{
lean_ctor_set(v___x_3380_, 1, v_a_3384_);
lean_ctor_set(v___x_3380_, 0, v___x_3382_);
v___x_3386_ = v___x_3380_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3390_; 
v_reuseFailAlloc_3390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3390_, 0, v___x_3382_);
lean_ctor_set(v_reuseFailAlloc_3390_, 1, v_a_3384_);
v___x_3386_ = v_reuseFailAlloc_3390_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
size_t v___x_3387_; size_t v___x_3388_; lean_object* v___x_3389_; 
v___x_3387_ = ((size_t)1ULL);
v___x_3388_ = lean_usize_add(v_i_3365_, v___x_3387_);
v___x_3389_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(v_id_3361_, v_danglingDot_3362_, v_as_3363_, v_sz_3364_, v___x_3388_, v___x_3386_, v___y_3367_, v___y_3368_);
return v___x_3389_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17___boxed(lean_object* v_id_3433_, lean_object* v_danglingDot_3434_, lean_object* v_as_3435_, lean_object* v_sz_3436_, lean_object* v_i_3437_, lean_object* v_b_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_){
_start:
{
uint8_t v_danglingDot_boxed_3447_; size_t v_sz_boxed_3448_; size_t v_i_boxed_3449_; lean_object* v_res_3450_; 
v_danglingDot_boxed_3447_ = lean_unbox(v_danglingDot_3434_);
v_sz_boxed_3448_ = lean_unbox_usize(v_sz_3436_);
lean_dec(v_sz_3436_);
v_i_boxed_3449_ = lean_unbox_usize(v_i_3437_);
lean_dec(v_i_3437_);
v_res_3450_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17(v_id_3433_, v_danglingDot_boxed_3447_, v_as_3435_, v_sz_boxed_3448_, v_i_boxed_3449_, v_b_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_);
lean_dec(v___y_3445_);
lean_dec_ref(v___y_3444_);
lean_dec(v___y_3443_);
lean_dec_ref(v___y_3442_);
lean_dec_ref(v___y_3441_);
lean_dec(v___y_3440_);
lean_dec_ref(v___y_3439_);
lean_dec_ref(v_as_3435_);
lean_dec(v_id_3433_);
return v_res_3450_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(lean_object* v_init_3451_, lean_object* v_id_3452_, uint8_t v_danglingDot_3453_, lean_object* v_n_3454_, lean_object* v_b_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_){
_start:
{
if (lean_obj_tag(v_n_3454_) == 0)
{
lean_object* v_cs_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; size_t v_sz_3467_; size_t v___x_3468_; lean_object* v___x_3469_; 
v_cs_3464_ = lean_ctor_get(v_n_3454_, 0);
v___x_3465_ = lean_box(0);
v___x_3466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3466_, 0, v___x_3465_);
lean_ctor_set(v___x_3466_, 1, v_b_3455_);
v_sz_3467_ = lean_array_size(v_cs_3464_);
v___x_3468_ = ((size_t)0ULL);
v___x_3469_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16(v_init_3451_, v_id_3452_, v_danglingDot_3453_, v_cs_3464_, v_sz_3467_, v___x_3468_, v___x_3466_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_);
if (lean_obj_tag(v___x_3469_) == 0)
{
lean_object* v_a_3470_; lean_object* v___x_3472_; uint8_t v_isShared_3473_; uint8_t v_isSharedCheck_3506_; 
v_a_3470_ = lean_ctor_get(v___x_3469_, 0);
v_isSharedCheck_3506_ = !lean_is_exclusive(v___x_3469_);
if (v_isSharedCheck_3506_ == 0)
{
v___x_3472_ = v___x_3469_;
v_isShared_3473_ = v_isSharedCheck_3506_;
goto v_resetjp_3471_;
}
else
{
lean_inc(v_a_3470_);
lean_dec(v___x_3469_);
v___x_3472_ = lean_box(0);
v_isShared_3473_ = v_isSharedCheck_3506_;
goto v_resetjp_3471_;
}
v_resetjp_3471_:
{
if (lean_obj_tag(v_a_3470_) == 0)
{
lean_object* v_a_3474_; lean_object* v___x_3476_; uint8_t v_isShared_3477_; uint8_t v_isSharedCheck_3484_; 
v_a_3474_ = lean_ctor_get(v_a_3470_, 0);
v_isSharedCheck_3484_ = !lean_is_exclusive(v_a_3470_);
if (v_isSharedCheck_3484_ == 0)
{
v___x_3476_ = v_a_3470_;
v_isShared_3477_ = v_isSharedCheck_3484_;
goto v_resetjp_3475_;
}
else
{
lean_inc(v_a_3474_);
lean_dec(v_a_3470_);
v___x_3476_ = lean_box(0);
v_isShared_3477_ = v_isSharedCheck_3484_;
goto v_resetjp_3475_;
}
v_resetjp_3475_:
{
lean_object* v___x_3479_; 
if (v_isShared_3477_ == 0)
{
v___x_3479_ = v___x_3476_;
goto v_reusejp_3478_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v_a_3474_);
v___x_3479_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3478_;
}
v_reusejp_3478_:
{
lean_object* v___x_3481_; 
if (v_isShared_3473_ == 0)
{
lean_ctor_set(v___x_3472_, 0, v___x_3479_);
v___x_3481_ = v___x_3472_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v___x_3479_);
v___x_3481_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
return v___x_3481_;
}
}
}
}
else
{
lean_object* v_a_3485_; lean_object* v___x_3487_; uint8_t v_isShared_3488_; uint8_t v_isSharedCheck_3505_; 
v_a_3485_ = lean_ctor_get(v_a_3470_, 0);
v_isSharedCheck_3505_ = !lean_is_exclusive(v_a_3470_);
if (v_isSharedCheck_3505_ == 0)
{
v___x_3487_ = v_a_3470_;
v_isShared_3488_ = v_isSharedCheck_3505_;
goto v_resetjp_3486_;
}
else
{
lean_inc(v_a_3485_);
lean_dec(v_a_3470_);
v___x_3487_ = lean_box(0);
v_isShared_3488_ = v_isSharedCheck_3505_;
goto v_resetjp_3486_;
}
v_resetjp_3486_:
{
lean_object* v_fst_3489_; 
v_fst_3489_ = lean_ctor_get(v_a_3485_, 0);
if (lean_obj_tag(v_fst_3489_) == 0)
{
lean_object* v_snd_3490_; lean_object* v___x_3491_; lean_object* v___x_3493_; 
v_snd_3490_ = lean_ctor_get(v_a_3485_, 1);
lean_inc(v_snd_3490_);
lean_dec(v_a_3485_);
v___x_3491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3491_, 0, v_snd_3490_);
if (v_isShared_3488_ == 0)
{
lean_ctor_set(v___x_3487_, 0, v___x_3491_);
v___x_3493_ = v___x_3487_;
goto v_reusejp_3492_;
}
else
{
lean_object* v_reuseFailAlloc_3497_; 
v_reuseFailAlloc_3497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3497_, 0, v___x_3491_);
v___x_3493_ = v_reuseFailAlloc_3497_;
goto v_reusejp_3492_;
}
v_reusejp_3492_:
{
lean_object* v___x_3495_; 
if (v_isShared_3473_ == 0)
{
lean_ctor_set(v___x_3472_, 0, v___x_3493_);
v___x_3495_ = v___x_3472_;
goto v_reusejp_3494_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v___x_3493_);
v___x_3495_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3494_;
}
v_reusejp_3494_:
{
return v___x_3495_;
}
}
}
else
{
lean_object* v_val_3498_; lean_object* v___x_3500_; 
lean_inc_ref(v_fst_3489_);
lean_dec(v_a_3485_);
v_val_3498_ = lean_ctor_get(v_fst_3489_, 0);
lean_inc(v_val_3498_);
lean_dec_ref_known(v_fst_3489_, 1);
if (v_isShared_3488_ == 0)
{
lean_ctor_set(v___x_3487_, 0, v_val_3498_);
v___x_3500_ = v___x_3487_;
goto v_reusejp_3499_;
}
else
{
lean_object* v_reuseFailAlloc_3504_; 
v_reuseFailAlloc_3504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3504_, 0, v_val_3498_);
v___x_3500_ = v_reuseFailAlloc_3504_;
goto v_reusejp_3499_;
}
v_reusejp_3499_:
{
lean_object* v___x_3502_; 
if (v_isShared_3473_ == 0)
{
lean_ctor_set(v___x_3472_, 0, v___x_3500_);
v___x_3502_ = v___x_3472_;
goto v_reusejp_3501_;
}
else
{
lean_object* v_reuseFailAlloc_3503_; 
v_reuseFailAlloc_3503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3503_, 0, v___x_3500_);
v___x_3502_ = v_reuseFailAlloc_3503_;
goto v_reusejp_3501_;
}
v_reusejp_3501_:
{
return v___x_3502_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3507_; lean_object* v___x_3509_; uint8_t v_isShared_3510_; uint8_t v_isSharedCheck_3514_; 
v_a_3507_ = lean_ctor_get(v___x_3469_, 0);
v_isSharedCheck_3514_ = !lean_is_exclusive(v___x_3469_);
if (v_isSharedCheck_3514_ == 0)
{
v___x_3509_ = v___x_3469_;
v_isShared_3510_ = v_isSharedCheck_3514_;
goto v_resetjp_3508_;
}
else
{
lean_inc(v_a_3507_);
lean_dec(v___x_3469_);
v___x_3509_ = lean_box(0);
v_isShared_3510_ = v_isSharedCheck_3514_;
goto v_resetjp_3508_;
}
v_resetjp_3508_:
{
lean_object* v___x_3512_; 
if (v_isShared_3510_ == 0)
{
v___x_3512_ = v___x_3509_;
goto v_reusejp_3511_;
}
else
{
lean_object* v_reuseFailAlloc_3513_; 
v_reuseFailAlloc_3513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3513_, 0, v_a_3507_);
v___x_3512_ = v_reuseFailAlloc_3513_;
goto v_reusejp_3511_;
}
v_reusejp_3511_:
{
return v___x_3512_;
}
}
}
}
else
{
lean_object* v_vs_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; size_t v_sz_3518_; size_t v___x_3519_; lean_object* v___x_3520_; 
v_vs_3515_ = lean_ctor_get(v_n_3454_, 0);
v___x_3516_ = lean_box(0);
v___x_3517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3517_, 0, v___x_3516_);
lean_ctor_set(v___x_3517_, 1, v_b_3455_);
v_sz_3518_ = lean_array_size(v_vs_3515_);
v___x_3519_ = ((size_t)0ULL);
v___x_3520_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17(v_id_3452_, v_danglingDot_3453_, v_vs_3515_, v_sz_3518_, v___x_3519_, v___x_3517_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_);
if (lean_obj_tag(v___x_3520_) == 0)
{
lean_object* v_a_3521_; lean_object* v___x_3523_; uint8_t v_isShared_3524_; uint8_t v_isSharedCheck_3557_; 
v_a_3521_ = lean_ctor_get(v___x_3520_, 0);
v_isSharedCheck_3557_ = !lean_is_exclusive(v___x_3520_);
if (v_isSharedCheck_3557_ == 0)
{
v___x_3523_ = v___x_3520_;
v_isShared_3524_ = v_isSharedCheck_3557_;
goto v_resetjp_3522_;
}
else
{
lean_inc(v_a_3521_);
lean_dec(v___x_3520_);
v___x_3523_ = lean_box(0);
v_isShared_3524_ = v_isSharedCheck_3557_;
goto v_resetjp_3522_;
}
v_resetjp_3522_:
{
if (lean_obj_tag(v_a_3521_) == 0)
{
lean_object* v_a_3525_; lean_object* v___x_3527_; uint8_t v_isShared_3528_; uint8_t v_isSharedCheck_3535_; 
v_a_3525_ = lean_ctor_get(v_a_3521_, 0);
v_isSharedCheck_3535_ = !lean_is_exclusive(v_a_3521_);
if (v_isSharedCheck_3535_ == 0)
{
v___x_3527_ = v_a_3521_;
v_isShared_3528_ = v_isSharedCheck_3535_;
goto v_resetjp_3526_;
}
else
{
lean_inc(v_a_3525_);
lean_dec(v_a_3521_);
v___x_3527_ = lean_box(0);
v_isShared_3528_ = v_isSharedCheck_3535_;
goto v_resetjp_3526_;
}
v_resetjp_3526_:
{
lean_object* v___x_3530_; 
if (v_isShared_3528_ == 0)
{
v___x_3530_ = v___x_3527_;
goto v_reusejp_3529_;
}
else
{
lean_object* v_reuseFailAlloc_3534_; 
v_reuseFailAlloc_3534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3534_, 0, v_a_3525_);
v___x_3530_ = v_reuseFailAlloc_3534_;
goto v_reusejp_3529_;
}
v_reusejp_3529_:
{
lean_object* v___x_3532_; 
if (v_isShared_3524_ == 0)
{
lean_ctor_set(v___x_3523_, 0, v___x_3530_);
v___x_3532_ = v___x_3523_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3533_; 
v_reuseFailAlloc_3533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3533_, 0, v___x_3530_);
v___x_3532_ = v_reuseFailAlloc_3533_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
return v___x_3532_;
}
}
}
}
else
{
lean_object* v_a_3536_; lean_object* v___x_3538_; uint8_t v_isShared_3539_; uint8_t v_isSharedCheck_3556_; 
v_a_3536_ = lean_ctor_get(v_a_3521_, 0);
v_isSharedCheck_3556_ = !lean_is_exclusive(v_a_3521_);
if (v_isSharedCheck_3556_ == 0)
{
v___x_3538_ = v_a_3521_;
v_isShared_3539_ = v_isSharedCheck_3556_;
goto v_resetjp_3537_;
}
else
{
lean_inc(v_a_3536_);
lean_dec(v_a_3521_);
v___x_3538_ = lean_box(0);
v_isShared_3539_ = v_isSharedCheck_3556_;
goto v_resetjp_3537_;
}
v_resetjp_3537_:
{
lean_object* v_fst_3540_; 
v_fst_3540_ = lean_ctor_get(v_a_3536_, 0);
if (lean_obj_tag(v_fst_3540_) == 0)
{
lean_object* v_snd_3541_; lean_object* v___x_3542_; lean_object* v___x_3544_; 
v_snd_3541_ = lean_ctor_get(v_a_3536_, 1);
lean_inc(v_snd_3541_);
lean_dec(v_a_3536_);
v___x_3542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3542_, 0, v_snd_3541_);
if (v_isShared_3539_ == 0)
{
lean_ctor_set(v___x_3538_, 0, v___x_3542_);
v___x_3544_ = v___x_3538_;
goto v_reusejp_3543_;
}
else
{
lean_object* v_reuseFailAlloc_3548_; 
v_reuseFailAlloc_3548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3548_, 0, v___x_3542_);
v___x_3544_ = v_reuseFailAlloc_3548_;
goto v_reusejp_3543_;
}
v_reusejp_3543_:
{
lean_object* v___x_3546_; 
if (v_isShared_3524_ == 0)
{
lean_ctor_set(v___x_3523_, 0, v___x_3544_);
v___x_3546_ = v___x_3523_;
goto v_reusejp_3545_;
}
else
{
lean_object* v_reuseFailAlloc_3547_; 
v_reuseFailAlloc_3547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3547_, 0, v___x_3544_);
v___x_3546_ = v_reuseFailAlloc_3547_;
goto v_reusejp_3545_;
}
v_reusejp_3545_:
{
return v___x_3546_;
}
}
}
else
{
lean_object* v_val_3549_; lean_object* v___x_3551_; 
lean_inc_ref(v_fst_3540_);
lean_dec(v_a_3536_);
v_val_3549_ = lean_ctor_get(v_fst_3540_, 0);
lean_inc(v_val_3549_);
lean_dec_ref_known(v_fst_3540_, 1);
if (v_isShared_3539_ == 0)
{
lean_ctor_set(v___x_3538_, 0, v_val_3549_);
v___x_3551_ = v___x_3538_;
goto v_reusejp_3550_;
}
else
{
lean_object* v_reuseFailAlloc_3555_; 
v_reuseFailAlloc_3555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3555_, 0, v_val_3549_);
v___x_3551_ = v_reuseFailAlloc_3555_;
goto v_reusejp_3550_;
}
v_reusejp_3550_:
{
lean_object* v___x_3553_; 
if (v_isShared_3524_ == 0)
{
lean_ctor_set(v___x_3523_, 0, v___x_3551_);
v___x_3553_ = v___x_3523_;
goto v_reusejp_3552_;
}
else
{
lean_object* v_reuseFailAlloc_3554_; 
v_reuseFailAlloc_3554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3554_, 0, v___x_3551_);
v___x_3553_ = v_reuseFailAlloc_3554_;
goto v_reusejp_3552_;
}
v_reusejp_3552_:
{
return v___x_3553_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3558_; lean_object* v___x_3560_; uint8_t v_isShared_3561_; uint8_t v_isSharedCheck_3565_; 
v_a_3558_ = lean_ctor_get(v___x_3520_, 0);
v_isSharedCheck_3565_ = !lean_is_exclusive(v___x_3520_);
if (v_isSharedCheck_3565_ == 0)
{
v___x_3560_ = v___x_3520_;
v_isShared_3561_ = v_isSharedCheck_3565_;
goto v_resetjp_3559_;
}
else
{
lean_inc(v_a_3558_);
lean_dec(v___x_3520_);
v___x_3560_ = lean_box(0);
v_isShared_3561_ = v_isSharedCheck_3565_;
goto v_resetjp_3559_;
}
v_resetjp_3559_:
{
lean_object* v___x_3563_; 
if (v_isShared_3561_ == 0)
{
v___x_3563_ = v___x_3560_;
goto v_reusejp_3562_;
}
else
{
lean_object* v_reuseFailAlloc_3564_; 
v_reuseFailAlloc_3564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3564_, 0, v_a_3558_);
v___x_3563_ = v_reuseFailAlloc_3564_;
goto v_reusejp_3562_;
}
v_reusejp_3562_:
{
return v___x_3563_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16(lean_object* v_init_3566_, lean_object* v_id_3567_, uint8_t v_danglingDot_3568_, lean_object* v_as_3569_, size_t v_sz_3570_, size_t v_i_3571_, lean_object* v_b_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_){
_start:
{
uint8_t v___x_3581_; 
v___x_3581_ = lean_usize_dec_lt(v_i_3571_, v_sz_3570_);
if (v___x_3581_ == 0)
{
lean_object* v___x_3582_; lean_object* v___x_3583_; 
v___x_3582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3582_, 0, v_b_3572_);
v___x_3583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3583_, 0, v___x_3582_);
return v___x_3583_;
}
else
{
lean_object* v_snd_3584_; lean_object* v___x_3586_; uint8_t v_isShared_3587_; uint8_t v_isSharedCheck_3637_; 
v_snd_3584_ = lean_ctor_get(v_b_3572_, 1);
v_isSharedCheck_3637_ = !lean_is_exclusive(v_b_3572_);
if (v_isSharedCheck_3637_ == 0)
{
lean_object* v_unused_3638_; 
v_unused_3638_ = lean_ctor_get(v_b_3572_, 0);
lean_dec(v_unused_3638_);
v___x_3586_ = v_b_3572_;
v_isShared_3587_ = v_isSharedCheck_3637_;
goto v_resetjp_3585_;
}
else
{
lean_inc(v_snd_3584_);
lean_dec(v_b_3572_);
v___x_3586_ = lean_box(0);
v_isShared_3587_ = v_isSharedCheck_3637_;
goto v_resetjp_3585_;
}
v_resetjp_3585_:
{
lean_object* v___x_3588_; lean_object* v_a_3589_; lean_object* v___x_3590_; 
v___x_3588_ = lean_box(0);
v_a_3589_ = lean_array_uget_borrowed(v_as_3569_, v_i_3571_);
lean_inc(v_snd_3584_);
v___x_3590_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(v_init_3566_, v_id_3567_, v_danglingDot_3568_, v_a_3589_, v_snd_3584_, v___y_3573_, v___y_3574_, v___y_3575_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_);
if (lean_obj_tag(v___x_3590_) == 0)
{
lean_object* v_a_3591_; lean_object* v___x_3593_; uint8_t v_isShared_3594_; uint8_t v_isSharedCheck_3628_; 
v_a_3591_ = lean_ctor_get(v___x_3590_, 0);
v_isSharedCheck_3628_ = !lean_is_exclusive(v___x_3590_);
if (v_isSharedCheck_3628_ == 0)
{
v___x_3593_ = v___x_3590_;
v_isShared_3594_ = v_isSharedCheck_3628_;
goto v_resetjp_3592_;
}
else
{
lean_inc(v_a_3591_);
lean_dec(v___x_3590_);
v___x_3593_ = lean_box(0);
v_isShared_3594_ = v_isSharedCheck_3628_;
goto v_resetjp_3592_;
}
v_resetjp_3592_:
{
if (lean_obj_tag(v_a_3591_) == 0)
{
lean_object* v_a_3595_; lean_object* v___x_3597_; uint8_t v_isShared_3598_; uint8_t v_isSharedCheck_3605_; 
lean_del_object(v___x_3586_);
lean_dec(v_snd_3584_);
v_a_3595_ = lean_ctor_get(v_a_3591_, 0);
v_isSharedCheck_3605_ = !lean_is_exclusive(v_a_3591_);
if (v_isSharedCheck_3605_ == 0)
{
v___x_3597_ = v_a_3591_;
v_isShared_3598_ = v_isSharedCheck_3605_;
goto v_resetjp_3596_;
}
else
{
lean_inc(v_a_3595_);
lean_dec(v_a_3591_);
v___x_3597_ = lean_box(0);
v_isShared_3598_ = v_isSharedCheck_3605_;
goto v_resetjp_3596_;
}
v_resetjp_3596_:
{
lean_object* v___x_3600_; 
if (v_isShared_3598_ == 0)
{
v___x_3600_ = v___x_3597_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3604_; 
v_reuseFailAlloc_3604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3604_, 0, v_a_3595_);
v___x_3600_ = v_reuseFailAlloc_3604_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
lean_object* v___x_3602_; 
if (v_isShared_3594_ == 0)
{
lean_ctor_set(v___x_3593_, 0, v___x_3600_);
v___x_3602_ = v___x_3593_;
goto v_reusejp_3601_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v___x_3600_);
v___x_3602_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3601_;
}
v_reusejp_3601_:
{
return v___x_3602_;
}
}
}
}
else
{
lean_object* v_a_3606_; lean_object* v___x_3608_; uint8_t v_isShared_3609_; uint8_t v_isSharedCheck_3627_; 
v_a_3606_ = lean_ctor_get(v_a_3591_, 0);
v_isSharedCheck_3627_ = !lean_is_exclusive(v_a_3591_);
if (v_isSharedCheck_3627_ == 0)
{
v___x_3608_ = v_a_3591_;
v_isShared_3609_ = v_isSharedCheck_3627_;
goto v_resetjp_3607_;
}
else
{
lean_inc(v_a_3606_);
lean_dec(v_a_3591_);
v___x_3608_ = lean_box(0);
v_isShared_3609_ = v_isSharedCheck_3627_;
goto v_resetjp_3607_;
}
v_resetjp_3607_:
{
if (lean_obj_tag(v_a_3606_) == 0)
{
lean_object* v___x_3610_; lean_object* v___x_3612_; 
v___x_3610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3610_, 0, v_a_3606_);
if (v_isShared_3587_ == 0)
{
lean_ctor_set(v___x_3586_, 0, v___x_3610_);
v___x_3612_ = v___x_3586_;
goto v_reusejp_3611_;
}
else
{
lean_object* v_reuseFailAlloc_3619_; 
v_reuseFailAlloc_3619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3619_, 0, v___x_3610_);
lean_ctor_set(v_reuseFailAlloc_3619_, 1, v_snd_3584_);
v___x_3612_ = v_reuseFailAlloc_3619_;
goto v_reusejp_3611_;
}
v_reusejp_3611_:
{
lean_object* v___x_3614_; 
if (v_isShared_3609_ == 0)
{
lean_ctor_set(v___x_3608_, 0, v___x_3612_);
v___x_3614_ = v___x_3608_;
goto v_reusejp_3613_;
}
else
{
lean_object* v_reuseFailAlloc_3618_; 
v_reuseFailAlloc_3618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3618_, 0, v___x_3612_);
v___x_3614_ = v_reuseFailAlloc_3618_;
goto v_reusejp_3613_;
}
v_reusejp_3613_:
{
lean_object* v___x_3616_; 
if (v_isShared_3594_ == 0)
{
lean_ctor_set(v___x_3593_, 0, v___x_3614_);
v___x_3616_ = v___x_3593_;
goto v_reusejp_3615_;
}
else
{
lean_object* v_reuseFailAlloc_3617_; 
v_reuseFailAlloc_3617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3617_, 0, v___x_3614_);
v___x_3616_ = v_reuseFailAlloc_3617_;
goto v_reusejp_3615_;
}
v_reusejp_3615_:
{
return v___x_3616_;
}
}
}
}
else
{
lean_object* v_a_3620_; lean_object* v___x_3622_; 
lean_del_object(v___x_3608_);
lean_del_object(v___x_3593_);
lean_dec(v_snd_3584_);
v_a_3620_ = lean_ctor_get(v_a_3606_, 0);
lean_inc(v_a_3620_);
lean_dec_ref_known(v_a_3606_, 1);
if (v_isShared_3587_ == 0)
{
lean_ctor_set(v___x_3586_, 1, v_a_3620_);
lean_ctor_set(v___x_3586_, 0, v___x_3588_);
v___x_3622_ = v___x_3586_;
goto v_reusejp_3621_;
}
else
{
lean_object* v_reuseFailAlloc_3626_; 
v_reuseFailAlloc_3626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3626_, 0, v___x_3588_);
lean_ctor_set(v_reuseFailAlloc_3626_, 1, v_a_3620_);
v___x_3622_ = v_reuseFailAlloc_3626_;
goto v_reusejp_3621_;
}
v_reusejp_3621_:
{
size_t v___x_3623_; size_t v___x_3624_; 
v___x_3623_ = ((size_t)1ULL);
v___x_3624_ = lean_usize_add(v_i_3571_, v___x_3623_);
v_i_3571_ = v___x_3624_;
v_b_3572_ = v___x_3622_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_a_3629_; lean_object* v___x_3631_; uint8_t v_isShared_3632_; uint8_t v_isSharedCheck_3636_; 
lean_del_object(v___x_3586_);
lean_dec(v_snd_3584_);
v_a_3629_ = lean_ctor_get(v___x_3590_, 0);
v_isSharedCheck_3636_ = !lean_is_exclusive(v___x_3590_);
if (v_isSharedCheck_3636_ == 0)
{
v___x_3631_ = v___x_3590_;
v_isShared_3632_ = v_isSharedCheck_3636_;
goto v_resetjp_3630_;
}
else
{
lean_inc(v_a_3629_);
lean_dec(v___x_3590_);
v___x_3631_ = lean_box(0);
v_isShared_3632_ = v_isSharedCheck_3636_;
goto v_resetjp_3630_;
}
v_resetjp_3630_:
{
lean_object* v___x_3634_; 
if (v_isShared_3632_ == 0)
{
v___x_3634_ = v___x_3631_;
goto v_reusejp_3633_;
}
else
{
lean_object* v_reuseFailAlloc_3635_; 
v_reuseFailAlloc_3635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3635_, 0, v_a_3629_);
v___x_3634_ = v_reuseFailAlloc_3635_;
goto v_reusejp_3633_;
}
v_reusejp_3633_:
{
return v___x_3634_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16___boxed(lean_object* v_init_3639_, lean_object* v_id_3640_, lean_object* v_danglingDot_3641_, lean_object* v_as_3642_, lean_object* v_sz_3643_, lean_object* v_i_3644_, lean_object* v_b_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_){
_start:
{
uint8_t v_danglingDot_boxed_3654_; size_t v_sz_boxed_3655_; size_t v_i_boxed_3656_; lean_object* v_res_3657_; 
v_danglingDot_boxed_3654_ = lean_unbox(v_danglingDot_3641_);
v_sz_boxed_3655_ = lean_unbox_usize(v_sz_3643_);
lean_dec(v_sz_3643_);
v_i_boxed_3656_ = lean_unbox_usize(v_i_3644_);
lean_dec(v_i_3644_);
v_res_3657_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16(v_init_3639_, v_id_3640_, v_danglingDot_boxed_3654_, v_as_3642_, v_sz_boxed_3655_, v_i_boxed_3656_, v_b_3645_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_, v___y_3650_, v___y_3651_, v___y_3652_);
lean_dec(v___y_3652_);
lean_dec_ref(v___y_3651_);
lean_dec(v___y_3650_);
lean_dec_ref(v___y_3649_);
lean_dec_ref(v___y_3648_);
lean_dec(v___y_3647_);
lean_dec_ref(v___y_3646_);
lean_dec_ref(v_as_3642_);
lean_dec(v_id_3640_);
return v_res_3657_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11___boxed(lean_object* v_init_3658_, lean_object* v_id_3659_, lean_object* v_danglingDot_3660_, lean_object* v_n_3661_, lean_object* v_b_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_){
_start:
{
uint8_t v_danglingDot_boxed_3671_; lean_object* v_res_3672_; 
v_danglingDot_boxed_3671_ = lean_unbox(v_danglingDot_3660_);
v_res_3672_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(v_init_3658_, v_id_3659_, v_danglingDot_boxed_3671_, v_n_3661_, v_b_3662_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
lean_dec(v___y_3669_);
lean_dec_ref(v___y_3668_);
lean_dec(v___y_3667_);
lean_dec_ref(v___y_3666_);
lean_dec_ref(v___y_3665_);
lean_dec(v___y_3664_);
lean_dec_ref(v___y_3663_);
lean_dec_ref(v_n_3661_);
lean_dec(v_id_3659_);
return v_res_3672_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(lean_object* v_id_3673_, uint8_t v_danglingDot_3674_, lean_object* v_as_3675_, size_t v_sz_3676_, size_t v_i_3677_, lean_object* v_b_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_){
_start:
{
uint8_t v___x_3682_; 
v___x_3682_ = lean_usize_dec_lt(v_i_3677_, v_sz_3676_);
if (v___x_3682_ == 0)
{
lean_object* v___x_3683_; lean_object* v___x_3684_; 
v___x_3683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3683_, 0, v_b_3678_);
v___x_3684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3684_, 0, v___x_3683_);
return v___x_3684_;
}
else
{
lean_object* v_snd_3685_; lean_object* v___x_3687_; uint8_t v_isShared_3688_; uint8_t v_isSharedCheck_3738_; 
v_snd_3685_ = lean_ctor_get(v_b_3678_, 1);
v_isSharedCheck_3738_ = !lean_is_exclusive(v_b_3678_);
if (v_isSharedCheck_3738_ == 0)
{
lean_object* v_unused_3739_; 
v_unused_3739_ = lean_ctor_get(v_b_3678_, 0);
lean_dec(v_unused_3739_);
v___x_3687_ = v_b_3678_;
v_isShared_3688_ = v_isSharedCheck_3738_;
goto v_resetjp_3686_;
}
else
{
lean_inc(v_snd_3685_);
lean_dec(v_b_3678_);
v___x_3687_ = lean_box(0);
v_isShared_3688_ = v_isSharedCheck_3738_;
goto v_resetjp_3686_;
}
v_resetjp_3686_:
{
lean_object* v___x_3689_; lean_object* v_a_3691_; lean_object* v_a_3698_; 
v___x_3689_ = lean_box(0);
v_a_3698_ = lean_array_uget(v_as_3675_, v_i_3677_);
if (lean_obj_tag(v_a_3698_) == 0)
{
v_a_3691_ = v_snd_3685_;
goto v___jp_3690_;
}
else
{
lean_object* v_val_3699_; lean_object* v___x_3701_; uint8_t v_isShared_3702_; uint8_t v_isSharedCheck_3737_; 
lean_dec(v_snd_3685_);
v_val_3699_ = lean_ctor_get(v_a_3698_, 0);
v_isSharedCheck_3737_ = !lean_is_exclusive(v_a_3698_);
if (v_isSharedCheck_3737_ == 0)
{
v___x_3701_ = v_a_3698_;
v_isShared_3702_ = v_isSharedCheck_3737_;
goto v_resetjp_3700_;
}
else
{
lean_inc(v_val_3699_);
lean_dec(v_a_3698_);
v___x_3701_ = lean_box(0);
v_isShared_3702_ = v_isSharedCheck_3737_;
goto v_resetjp_3700_;
}
v_resetjp_3700_:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; uint8_t v___x_3705_; 
v___x_3703_ = lean_box(0);
v___x_3704_ = l_Lean_LocalDecl_userName(v_val_3699_);
v___x_3705_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3673_, v___x_3704_, v_danglingDot_3674_);
if (v___x_3705_ == 0)
{
lean_dec(v___x_3704_);
lean_del_object(v___x_3701_);
lean_dec(v_val_3699_);
v_a_3691_ = v___x_3703_;
goto v___jp_3690_;
}
else
{
lean_object* v___x_3706_; lean_object* v___x_3708_; 
v___x_3706_ = l_Lean_LocalDecl_fvarId(v_val_3699_);
lean_dec(v_val_3699_);
if (v_isShared_3702_ == 0)
{
lean_ctor_set(v___x_3701_, 0, v___x_3706_);
v___x_3708_ = v___x_3701_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3736_; 
v_reuseFailAlloc_3736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3736_, 0, v___x_3706_);
v___x_3708_ = v_reuseFailAlloc_3736_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
uint8_t v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; 
v___x_3709_ = 5;
v___x_3710_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0));
v___x_3711_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_3704_, v___x_3708_, v___x_3709_, v___x_3710_, v___y_3679_, v___y_3680_);
if (lean_obj_tag(v___x_3711_) == 0)
{
lean_object* v_a_3712_; lean_object* v___x_3714_; uint8_t v_isShared_3715_; uint8_t v_isSharedCheck_3727_; 
v_a_3712_ = lean_ctor_get(v___x_3711_, 0);
v_isSharedCheck_3727_ = !lean_is_exclusive(v___x_3711_);
if (v_isSharedCheck_3727_ == 0)
{
v___x_3714_ = v___x_3711_;
v_isShared_3715_ = v_isSharedCheck_3727_;
goto v_resetjp_3713_;
}
else
{
lean_inc(v_a_3712_);
lean_dec(v___x_3711_);
v___x_3714_ = lean_box(0);
v_isShared_3715_ = v_isSharedCheck_3727_;
goto v_resetjp_3713_;
}
v_resetjp_3713_:
{
if (lean_obj_tag(v_a_3712_) == 0)
{
lean_object* v_a_3716_; lean_object* v___x_3718_; uint8_t v_isShared_3719_; uint8_t v_isSharedCheck_3726_; 
lean_del_object(v___x_3687_);
v_a_3716_ = lean_ctor_get(v_a_3712_, 0);
v_isSharedCheck_3726_ = !lean_is_exclusive(v_a_3712_);
if (v_isSharedCheck_3726_ == 0)
{
v___x_3718_ = v_a_3712_;
v_isShared_3719_ = v_isSharedCheck_3726_;
goto v_resetjp_3717_;
}
else
{
lean_inc(v_a_3716_);
lean_dec(v_a_3712_);
v___x_3718_ = lean_box(0);
v_isShared_3719_ = v_isSharedCheck_3726_;
goto v_resetjp_3717_;
}
v_resetjp_3717_:
{
lean_object* v___x_3721_; 
if (v_isShared_3719_ == 0)
{
v___x_3721_ = v___x_3718_;
goto v_reusejp_3720_;
}
else
{
lean_object* v_reuseFailAlloc_3725_; 
v_reuseFailAlloc_3725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3725_, 0, v_a_3716_);
v___x_3721_ = v_reuseFailAlloc_3725_;
goto v_reusejp_3720_;
}
v_reusejp_3720_:
{
lean_object* v___x_3723_; 
if (v_isShared_3715_ == 0)
{
lean_ctor_set(v___x_3714_, 0, v___x_3721_);
v___x_3723_ = v___x_3714_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3724_; 
v_reuseFailAlloc_3724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3724_, 0, v___x_3721_);
v___x_3723_ = v_reuseFailAlloc_3724_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
return v___x_3723_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_3712_, 1);
lean_del_object(v___x_3714_);
v_a_3691_ = v___x_3703_;
goto v___jp_3690_;
}
}
}
else
{
lean_object* v_a_3728_; lean_object* v___x_3730_; uint8_t v_isShared_3731_; uint8_t v_isSharedCheck_3735_; 
lean_del_object(v___x_3687_);
v_a_3728_ = lean_ctor_get(v___x_3711_, 0);
v_isSharedCheck_3735_ = !lean_is_exclusive(v___x_3711_);
if (v_isSharedCheck_3735_ == 0)
{
v___x_3730_ = v___x_3711_;
v_isShared_3731_ = v_isSharedCheck_3735_;
goto v_resetjp_3729_;
}
else
{
lean_inc(v_a_3728_);
lean_dec(v___x_3711_);
v___x_3730_ = lean_box(0);
v_isShared_3731_ = v_isSharedCheck_3735_;
goto v_resetjp_3729_;
}
v_resetjp_3729_:
{
lean_object* v___x_3733_; 
if (v_isShared_3731_ == 0)
{
v___x_3733_ = v___x_3730_;
goto v_reusejp_3732_;
}
else
{
lean_object* v_reuseFailAlloc_3734_; 
v_reuseFailAlloc_3734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3734_, 0, v_a_3728_);
v___x_3733_ = v_reuseFailAlloc_3734_;
goto v_reusejp_3732_;
}
v_reusejp_3732_:
{
return v___x_3733_;
}
}
}
}
}
}
}
v___jp_3690_:
{
lean_object* v___x_3693_; 
if (v_isShared_3688_ == 0)
{
lean_ctor_set(v___x_3687_, 1, v_a_3691_);
lean_ctor_set(v___x_3687_, 0, v___x_3689_);
v___x_3693_ = v___x_3687_;
goto v_reusejp_3692_;
}
else
{
lean_object* v_reuseFailAlloc_3697_; 
v_reuseFailAlloc_3697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3697_, 0, v___x_3689_);
lean_ctor_set(v_reuseFailAlloc_3697_, 1, v_a_3691_);
v___x_3693_ = v_reuseFailAlloc_3697_;
goto v_reusejp_3692_;
}
v_reusejp_3692_:
{
size_t v___x_3694_; size_t v___x_3695_; 
v___x_3694_ = ((size_t)1ULL);
v___x_3695_ = lean_usize_add(v_i_3677_, v___x_3694_);
v_i_3677_ = v___x_3695_;
v_b_3678_ = v___x_3693_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg___boxed(lean_object* v_id_3740_, lean_object* v_danglingDot_3741_, lean_object* v_as_3742_, lean_object* v_sz_3743_, lean_object* v_i_3744_, lean_object* v_b_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_){
_start:
{
uint8_t v_danglingDot_boxed_3749_; size_t v_sz_boxed_3750_; size_t v_i_boxed_3751_; lean_object* v_res_3752_; 
v_danglingDot_boxed_3749_ = lean_unbox(v_danglingDot_3741_);
v_sz_boxed_3750_ = lean_unbox_usize(v_sz_3743_);
lean_dec(v_sz_3743_);
v_i_boxed_3751_ = lean_unbox_usize(v_i_3744_);
lean_dec(v_i_3744_);
v_res_3752_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(v_id_3740_, v_danglingDot_boxed_3749_, v_as_3742_, v_sz_boxed_3750_, v_i_boxed_3751_, v_b_3745_, v___y_3746_, v___y_3747_);
lean_dec(v___y_3747_);
lean_dec_ref(v___y_3746_);
lean_dec_ref(v_as_3742_);
lean_dec(v_id_3740_);
return v_res_3752_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12(lean_object* v_id_3753_, uint8_t v_danglingDot_3754_, lean_object* v_as_3755_, size_t v_sz_3756_, size_t v_i_3757_, lean_object* v_b_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_){
_start:
{
uint8_t v___x_3767_; 
v___x_3767_ = lean_usize_dec_lt(v_i_3757_, v_sz_3756_);
if (v___x_3767_ == 0)
{
lean_object* v___x_3768_; lean_object* v___x_3769_; 
v___x_3768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3768_, 0, v_b_3758_);
v___x_3769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3769_, 0, v___x_3768_);
return v___x_3769_;
}
else
{
lean_object* v_snd_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3823_; 
v_snd_3770_ = lean_ctor_get(v_b_3758_, 1);
v_isSharedCheck_3823_ = !lean_is_exclusive(v_b_3758_);
if (v_isSharedCheck_3823_ == 0)
{
lean_object* v_unused_3824_; 
v_unused_3824_ = lean_ctor_get(v_b_3758_, 0);
lean_dec(v_unused_3824_);
v___x_3772_ = v_b_3758_;
v_isShared_3773_ = v_isSharedCheck_3823_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_snd_3770_);
lean_dec(v_b_3758_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3823_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3774_; lean_object* v_a_3776_; lean_object* v_a_3783_; 
v___x_3774_ = lean_box(0);
v_a_3783_ = lean_array_uget(v_as_3755_, v_i_3757_);
if (lean_obj_tag(v_a_3783_) == 0)
{
v_a_3776_ = v_snd_3770_;
goto v___jp_3775_;
}
else
{
lean_object* v_val_3784_; lean_object* v___x_3786_; uint8_t v_isShared_3787_; uint8_t v_isSharedCheck_3822_; 
lean_dec(v_snd_3770_);
v_val_3784_ = lean_ctor_get(v_a_3783_, 0);
v_isSharedCheck_3822_ = !lean_is_exclusive(v_a_3783_);
if (v_isSharedCheck_3822_ == 0)
{
v___x_3786_ = v_a_3783_;
v_isShared_3787_ = v_isSharedCheck_3822_;
goto v_resetjp_3785_;
}
else
{
lean_inc(v_val_3784_);
lean_dec(v_a_3783_);
v___x_3786_ = lean_box(0);
v_isShared_3787_ = v_isSharedCheck_3822_;
goto v_resetjp_3785_;
}
v_resetjp_3785_:
{
lean_object* v___x_3788_; lean_object* v___x_3789_; uint8_t v___x_3790_; 
v___x_3788_ = lean_box(0);
v___x_3789_ = l_Lean_LocalDecl_userName(v_val_3784_);
v___x_3790_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3753_, v___x_3789_, v_danglingDot_3754_);
if (v___x_3790_ == 0)
{
lean_dec(v___x_3789_);
lean_del_object(v___x_3786_);
lean_dec(v_val_3784_);
v_a_3776_ = v___x_3788_;
goto v___jp_3775_;
}
else
{
lean_object* v___x_3791_; lean_object* v___x_3793_; 
v___x_3791_ = l_Lean_LocalDecl_fvarId(v_val_3784_);
lean_dec(v_val_3784_);
if (v_isShared_3787_ == 0)
{
lean_ctor_set(v___x_3786_, 0, v___x_3791_);
v___x_3793_ = v___x_3786_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v___x_3791_);
v___x_3793_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
uint8_t v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; 
v___x_3794_ = 5;
v___x_3795_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0));
v___x_3796_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_3789_, v___x_3793_, v___x_3794_, v___x_3795_, v___y_3759_, v___y_3760_);
if (lean_obj_tag(v___x_3796_) == 0)
{
lean_object* v_a_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3812_; 
v_a_3797_ = lean_ctor_get(v___x_3796_, 0);
v_isSharedCheck_3812_ = !lean_is_exclusive(v___x_3796_);
if (v_isSharedCheck_3812_ == 0)
{
v___x_3799_ = v___x_3796_;
v_isShared_3800_ = v_isSharedCheck_3812_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_a_3797_);
lean_dec(v___x_3796_);
v___x_3799_ = lean_box(0);
v_isShared_3800_ = v_isSharedCheck_3812_;
goto v_resetjp_3798_;
}
v_resetjp_3798_:
{
if (lean_obj_tag(v_a_3797_) == 0)
{
lean_object* v_a_3801_; lean_object* v___x_3803_; uint8_t v_isShared_3804_; uint8_t v_isSharedCheck_3811_; 
lean_del_object(v___x_3772_);
v_a_3801_ = lean_ctor_get(v_a_3797_, 0);
v_isSharedCheck_3811_ = !lean_is_exclusive(v_a_3797_);
if (v_isSharedCheck_3811_ == 0)
{
v___x_3803_ = v_a_3797_;
v_isShared_3804_ = v_isSharedCheck_3811_;
goto v_resetjp_3802_;
}
else
{
lean_inc(v_a_3801_);
lean_dec(v_a_3797_);
v___x_3803_ = lean_box(0);
v_isShared_3804_ = v_isSharedCheck_3811_;
goto v_resetjp_3802_;
}
v_resetjp_3802_:
{
lean_object* v___x_3806_; 
if (v_isShared_3804_ == 0)
{
v___x_3806_ = v___x_3803_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3810_; 
v_reuseFailAlloc_3810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3810_, 0, v_a_3801_);
v___x_3806_ = v_reuseFailAlloc_3810_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
lean_object* v___x_3808_; 
if (v_isShared_3800_ == 0)
{
lean_ctor_set(v___x_3799_, 0, v___x_3806_);
v___x_3808_ = v___x_3799_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3809_; 
v_reuseFailAlloc_3809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3809_, 0, v___x_3806_);
v___x_3808_ = v_reuseFailAlloc_3809_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
return v___x_3808_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_3797_, 1);
lean_del_object(v___x_3799_);
v_a_3776_ = v___x_3788_;
goto v___jp_3775_;
}
}
}
else
{
lean_object* v_a_3813_; lean_object* v___x_3815_; uint8_t v_isShared_3816_; uint8_t v_isSharedCheck_3820_; 
lean_del_object(v___x_3772_);
v_a_3813_ = lean_ctor_get(v___x_3796_, 0);
v_isSharedCheck_3820_ = !lean_is_exclusive(v___x_3796_);
if (v_isSharedCheck_3820_ == 0)
{
v___x_3815_ = v___x_3796_;
v_isShared_3816_ = v_isSharedCheck_3820_;
goto v_resetjp_3814_;
}
else
{
lean_inc(v_a_3813_);
lean_dec(v___x_3796_);
v___x_3815_ = lean_box(0);
v_isShared_3816_ = v_isSharedCheck_3820_;
goto v_resetjp_3814_;
}
v_resetjp_3814_:
{
lean_object* v___x_3818_; 
if (v_isShared_3816_ == 0)
{
v___x_3818_ = v___x_3815_;
goto v_reusejp_3817_;
}
else
{
lean_object* v_reuseFailAlloc_3819_; 
v_reuseFailAlloc_3819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3819_, 0, v_a_3813_);
v___x_3818_ = v_reuseFailAlloc_3819_;
goto v_reusejp_3817_;
}
v_reusejp_3817_:
{
return v___x_3818_;
}
}
}
}
}
}
}
v___jp_3775_:
{
lean_object* v___x_3778_; 
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 1, v_a_3776_);
lean_ctor_set(v___x_3772_, 0, v___x_3774_);
v___x_3778_ = v___x_3772_;
goto v_reusejp_3777_;
}
else
{
lean_object* v_reuseFailAlloc_3782_; 
v_reuseFailAlloc_3782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3782_, 0, v___x_3774_);
lean_ctor_set(v_reuseFailAlloc_3782_, 1, v_a_3776_);
v___x_3778_ = v_reuseFailAlloc_3782_;
goto v_reusejp_3777_;
}
v_reusejp_3777_:
{
size_t v___x_3779_; size_t v___x_3780_; lean_object* v___x_3781_; 
v___x_3779_ = ((size_t)1ULL);
v___x_3780_ = lean_usize_add(v_i_3757_, v___x_3779_);
v___x_3781_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(v_id_3753_, v_danglingDot_3754_, v_as_3755_, v_sz_3756_, v___x_3780_, v___x_3778_, v___y_3759_, v___y_3760_);
return v___x_3781_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12___boxed(lean_object* v_id_3825_, lean_object* v_danglingDot_3826_, lean_object* v_as_3827_, lean_object* v_sz_3828_, lean_object* v_i_3829_, lean_object* v_b_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_){
_start:
{
uint8_t v_danglingDot_boxed_3839_; size_t v_sz_boxed_3840_; size_t v_i_boxed_3841_; lean_object* v_res_3842_; 
v_danglingDot_boxed_3839_ = lean_unbox(v_danglingDot_3826_);
v_sz_boxed_3840_ = lean_unbox_usize(v_sz_3828_);
lean_dec(v_sz_3828_);
v_i_boxed_3841_ = lean_unbox_usize(v_i_3829_);
lean_dec(v_i_3829_);
v_res_3842_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12(v_id_3825_, v_danglingDot_boxed_3839_, v_as_3827_, v_sz_boxed_3840_, v_i_boxed_3841_, v_b_3830_, v___y_3831_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_, v___y_3836_, v___y_3837_);
lean_dec(v___y_3837_);
lean_dec_ref(v___y_3836_);
lean_dec(v___y_3835_);
lean_dec_ref(v___y_3834_);
lean_dec_ref(v___y_3833_);
lean_dec(v___y_3832_);
lean_dec_ref(v___y_3831_);
lean_dec_ref(v_as_3827_);
lean_dec(v_id_3825_);
return v_res_3842_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6(lean_object* v_id_3843_, uint8_t v_danglingDot_3844_, lean_object* v_t_3845_, lean_object* v_init_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_){
_start:
{
lean_object* v_b_3856_; lean_object* v_root_3859_; lean_object* v_tail_3860_; lean_object* v___x_3861_; 
v_root_3859_ = lean_ctor_get(v_t_3845_, 0);
v_tail_3860_ = lean_ctor_get(v_t_3845_, 1);
v___x_3861_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(v_init_3846_, v_id_3843_, v_danglingDot_3844_, v_root_3859_, v_init_3846_, v___y_3847_, v___y_3848_, v___y_3849_, v___y_3850_, v___y_3851_, v___y_3852_, v___y_3853_);
if (lean_obj_tag(v___x_3861_) == 0)
{
lean_object* v_a_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3923_; 
v_a_3862_ = lean_ctor_get(v___x_3861_, 0);
v_isSharedCheck_3923_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3923_ == 0)
{
v___x_3864_ = v___x_3861_;
v_isShared_3865_ = v_isSharedCheck_3923_;
goto v_resetjp_3863_;
}
else
{
lean_inc(v_a_3862_);
lean_dec(v___x_3861_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3923_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
if (lean_obj_tag(v_a_3862_) == 0)
{
lean_object* v_a_3866_; lean_object* v___x_3868_; uint8_t v_isShared_3869_; uint8_t v_isSharedCheck_3876_; 
v_a_3866_ = lean_ctor_get(v_a_3862_, 0);
v_isSharedCheck_3876_ = !lean_is_exclusive(v_a_3862_);
if (v_isSharedCheck_3876_ == 0)
{
v___x_3868_ = v_a_3862_;
v_isShared_3869_ = v_isSharedCheck_3876_;
goto v_resetjp_3867_;
}
else
{
lean_inc(v_a_3866_);
lean_dec(v_a_3862_);
v___x_3868_ = lean_box(0);
v_isShared_3869_ = v_isSharedCheck_3876_;
goto v_resetjp_3867_;
}
v_resetjp_3867_:
{
lean_object* v___x_3871_; 
if (v_isShared_3869_ == 0)
{
v___x_3871_ = v___x_3868_;
goto v_reusejp_3870_;
}
else
{
lean_object* v_reuseFailAlloc_3875_; 
v_reuseFailAlloc_3875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3875_, 0, v_a_3866_);
v___x_3871_ = v_reuseFailAlloc_3875_;
goto v_reusejp_3870_;
}
v_reusejp_3870_:
{
lean_object* v___x_3873_; 
if (v_isShared_3865_ == 0)
{
lean_ctor_set(v___x_3864_, 0, v___x_3871_);
v___x_3873_ = v___x_3864_;
goto v_reusejp_3872_;
}
else
{
lean_object* v_reuseFailAlloc_3874_; 
v_reuseFailAlloc_3874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3874_, 0, v___x_3871_);
v___x_3873_ = v_reuseFailAlloc_3874_;
goto v_reusejp_3872_;
}
v_reusejp_3872_:
{
return v___x_3873_;
}
}
}
}
else
{
lean_object* v_a_3877_; 
lean_del_object(v___x_3864_);
v_a_3877_ = lean_ctor_get(v_a_3862_, 0);
lean_inc(v_a_3877_);
lean_dec_ref_known(v_a_3862_, 1);
if (lean_obj_tag(v_a_3877_) == 0)
{
lean_object* v_a_3878_; 
v_a_3878_ = lean_ctor_get(v_a_3877_, 0);
lean_inc(v_a_3878_);
lean_dec_ref_known(v_a_3877_, 1);
v_b_3856_ = v_a_3878_;
goto v___jp_3855_;
}
else
{
lean_object* v_a_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; size_t v_sz_3882_; size_t v___x_3883_; lean_object* v___x_3884_; 
v_a_3879_ = lean_ctor_get(v_a_3877_, 0);
lean_inc(v_a_3879_);
lean_dec_ref_known(v_a_3877_, 1);
v___x_3880_ = lean_box(0);
v___x_3881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3881_, 0, v___x_3880_);
lean_ctor_set(v___x_3881_, 1, v_a_3879_);
v_sz_3882_ = lean_array_size(v_tail_3860_);
v___x_3883_ = ((size_t)0ULL);
v___x_3884_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12(v_id_3843_, v_danglingDot_3844_, v_tail_3860_, v_sz_3882_, v___x_3883_, v___x_3881_, v___y_3847_, v___y_3848_, v___y_3849_, v___y_3850_, v___y_3851_, v___y_3852_, v___y_3853_);
if (lean_obj_tag(v___x_3884_) == 0)
{
lean_object* v_a_3885_; lean_object* v___x_3887_; uint8_t v_isShared_3888_; uint8_t v_isSharedCheck_3914_; 
v_a_3885_ = lean_ctor_get(v___x_3884_, 0);
v_isSharedCheck_3914_ = !lean_is_exclusive(v___x_3884_);
if (v_isSharedCheck_3914_ == 0)
{
v___x_3887_ = v___x_3884_;
v_isShared_3888_ = v_isSharedCheck_3914_;
goto v_resetjp_3886_;
}
else
{
lean_inc(v_a_3885_);
lean_dec(v___x_3884_);
v___x_3887_ = lean_box(0);
v_isShared_3888_ = v_isSharedCheck_3914_;
goto v_resetjp_3886_;
}
v_resetjp_3886_:
{
if (lean_obj_tag(v_a_3885_) == 0)
{
lean_object* v_a_3889_; lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_3899_; 
v_a_3889_ = lean_ctor_get(v_a_3885_, 0);
v_isSharedCheck_3899_ = !lean_is_exclusive(v_a_3885_);
if (v_isSharedCheck_3899_ == 0)
{
v___x_3891_ = v_a_3885_;
v_isShared_3892_ = v_isSharedCheck_3899_;
goto v_resetjp_3890_;
}
else
{
lean_inc(v_a_3889_);
lean_dec(v_a_3885_);
v___x_3891_ = lean_box(0);
v_isShared_3892_ = v_isSharedCheck_3899_;
goto v_resetjp_3890_;
}
v_resetjp_3890_:
{
lean_object* v___x_3894_; 
if (v_isShared_3892_ == 0)
{
v___x_3894_ = v___x_3891_;
goto v_reusejp_3893_;
}
else
{
lean_object* v_reuseFailAlloc_3898_; 
v_reuseFailAlloc_3898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3898_, 0, v_a_3889_);
v___x_3894_ = v_reuseFailAlloc_3898_;
goto v_reusejp_3893_;
}
v_reusejp_3893_:
{
lean_object* v___x_3896_; 
if (v_isShared_3888_ == 0)
{
lean_ctor_set(v___x_3887_, 0, v___x_3894_);
v___x_3896_ = v___x_3887_;
goto v_reusejp_3895_;
}
else
{
lean_object* v_reuseFailAlloc_3897_; 
v_reuseFailAlloc_3897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3897_, 0, v___x_3894_);
v___x_3896_ = v_reuseFailAlloc_3897_;
goto v_reusejp_3895_;
}
v_reusejp_3895_:
{
return v___x_3896_;
}
}
}
}
else
{
lean_object* v_a_3900_; lean_object* v___x_3902_; uint8_t v_isShared_3903_; uint8_t v_isSharedCheck_3913_; 
v_a_3900_ = lean_ctor_get(v_a_3885_, 0);
v_isSharedCheck_3913_ = !lean_is_exclusive(v_a_3885_);
if (v_isSharedCheck_3913_ == 0)
{
v___x_3902_ = v_a_3885_;
v_isShared_3903_ = v_isSharedCheck_3913_;
goto v_resetjp_3901_;
}
else
{
lean_inc(v_a_3900_);
lean_dec(v_a_3885_);
v___x_3902_ = lean_box(0);
v_isShared_3903_ = v_isSharedCheck_3913_;
goto v_resetjp_3901_;
}
v_resetjp_3901_:
{
lean_object* v_fst_3904_; 
v_fst_3904_ = lean_ctor_get(v_a_3900_, 0);
if (lean_obj_tag(v_fst_3904_) == 0)
{
lean_object* v_snd_3905_; lean_object* v___x_3907_; 
v_snd_3905_ = lean_ctor_get(v_a_3900_, 1);
lean_inc(v_snd_3905_);
lean_dec(v_a_3900_);
if (v_isShared_3903_ == 0)
{
lean_ctor_set(v___x_3902_, 0, v_snd_3905_);
v___x_3907_ = v___x_3902_;
goto v_reusejp_3906_;
}
else
{
lean_object* v_reuseFailAlloc_3911_; 
v_reuseFailAlloc_3911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3911_, 0, v_snd_3905_);
v___x_3907_ = v_reuseFailAlloc_3911_;
goto v_reusejp_3906_;
}
v_reusejp_3906_:
{
lean_object* v___x_3909_; 
if (v_isShared_3888_ == 0)
{
lean_ctor_set(v___x_3887_, 0, v___x_3907_);
v___x_3909_ = v___x_3887_;
goto v_reusejp_3908_;
}
else
{
lean_object* v_reuseFailAlloc_3910_; 
v_reuseFailAlloc_3910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3910_, 0, v___x_3907_);
v___x_3909_ = v_reuseFailAlloc_3910_;
goto v_reusejp_3908_;
}
v_reusejp_3908_:
{
return v___x_3909_;
}
}
}
else
{
lean_object* v_val_3912_; 
lean_inc_ref(v_fst_3904_);
lean_del_object(v___x_3902_);
lean_dec(v_a_3900_);
lean_del_object(v___x_3887_);
v_val_3912_ = lean_ctor_get(v_fst_3904_, 0);
lean_inc(v_val_3912_);
lean_dec_ref_known(v_fst_3904_, 1);
v_b_3856_ = v_val_3912_;
goto v___jp_3855_;
}
}
}
}
}
else
{
lean_object* v_a_3915_; lean_object* v___x_3917_; uint8_t v_isShared_3918_; uint8_t v_isSharedCheck_3922_; 
v_a_3915_ = lean_ctor_get(v___x_3884_, 0);
v_isSharedCheck_3922_ = !lean_is_exclusive(v___x_3884_);
if (v_isSharedCheck_3922_ == 0)
{
v___x_3917_ = v___x_3884_;
v_isShared_3918_ = v_isSharedCheck_3922_;
goto v_resetjp_3916_;
}
else
{
lean_inc(v_a_3915_);
lean_dec(v___x_3884_);
v___x_3917_ = lean_box(0);
v_isShared_3918_ = v_isSharedCheck_3922_;
goto v_resetjp_3916_;
}
v_resetjp_3916_:
{
lean_object* v___x_3920_; 
if (v_isShared_3918_ == 0)
{
v___x_3920_ = v___x_3917_;
goto v_reusejp_3919_;
}
else
{
lean_object* v_reuseFailAlloc_3921_; 
v_reuseFailAlloc_3921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3921_, 0, v_a_3915_);
v___x_3920_ = v_reuseFailAlloc_3921_;
goto v_reusejp_3919_;
}
v_reusejp_3919_:
{
return v___x_3920_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3924_; lean_object* v___x_3926_; uint8_t v_isShared_3927_; uint8_t v_isSharedCheck_3931_; 
v_a_3924_ = lean_ctor_get(v___x_3861_, 0);
v_isSharedCheck_3931_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3931_ == 0)
{
v___x_3926_ = v___x_3861_;
v_isShared_3927_ = v_isSharedCheck_3931_;
goto v_resetjp_3925_;
}
else
{
lean_inc(v_a_3924_);
lean_dec(v___x_3861_);
v___x_3926_ = lean_box(0);
v_isShared_3927_ = v_isSharedCheck_3931_;
goto v_resetjp_3925_;
}
v_resetjp_3925_:
{
lean_object* v___x_3929_; 
if (v_isShared_3927_ == 0)
{
v___x_3929_ = v___x_3926_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3930_; 
v_reuseFailAlloc_3930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3930_, 0, v_a_3924_);
v___x_3929_ = v_reuseFailAlloc_3930_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
return v___x_3929_;
}
}
}
v___jp_3855_:
{
lean_object* v___x_3857_; lean_object* v___x_3858_; 
v___x_3857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3857_, 0, v_b_3856_);
v___x_3858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3858_, 0, v___x_3857_);
return v___x_3858_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6___boxed(lean_object* v_id_3932_, lean_object* v_danglingDot_3933_, lean_object* v_t_3934_, lean_object* v_init_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_){
_start:
{
uint8_t v_danglingDot_boxed_3944_; lean_object* v_res_3945_; 
v_danglingDot_boxed_3944_ = lean_unbox(v_danglingDot_3933_);
v_res_3945_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6(v_id_3932_, v_danglingDot_boxed_3944_, v_t_3934_, v_init_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_);
lean_dec(v___y_3942_);
lean_dec_ref(v___y_3941_);
lean_dec(v___y_3940_);
lean_dec_ref(v___y_3939_);
lean_dec_ref(v___y_3938_);
lean_dec(v___y_3937_);
lean_dec_ref(v___y_3936_);
lean_dec_ref(v_t_3934_);
lean_dec(v_id_3932_);
return v_res_3945_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(lean_object* v_as_3946_, size_t v_sz_3947_, size_t v_i_3948_, lean_object* v_b_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_){
_start:
{
uint8_t v___x_3953_; 
v___x_3953_ = lean_usize_dec_lt(v_i_3948_, v_sz_3947_);
if (v___x_3953_ == 0)
{
lean_object* v___x_3954_; lean_object* v___x_3955_; 
v___x_3954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3954_, 0, v_b_3949_);
v___x_3955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3954_);
return v___x_3955_;
}
else
{
lean_object* v___x_3956_; lean_object* v_a_3957_; lean_object* v___x_3958_; 
v___x_3956_ = lean_box(0);
v_a_3957_ = lean_array_uget_borrowed(v_as_3946_, v_i_3948_);
lean_inc(v_a_3957_);
v___x_3958_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(v_a_3957_, v___y_3950_, v___y_3951_);
if (lean_obj_tag(v___x_3958_) == 0)
{
lean_object* v_a_3959_; 
v_a_3959_ = lean_ctor_get(v___x_3958_, 0);
if (lean_obj_tag(v_a_3959_) == 0)
{
return v___x_3958_;
}
else
{
size_t v___x_3960_; size_t v___x_3961_; 
lean_dec_ref_known(v___x_3958_, 1);
v___x_3960_ = ((size_t)1ULL);
v___x_3961_ = lean_usize_add(v_i_3948_, v___x_3960_);
v_i_3948_ = v___x_3961_;
v_b_3949_ = v___x_3956_;
goto _start;
}
}
else
{
return v___x_3958_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg___boxed(lean_object* v_as_3963_, lean_object* v_sz_3964_, lean_object* v_i_3965_, lean_object* v_b_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_){
_start:
{
size_t v_sz_boxed_3970_; size_t v_i_boxed_3971_; lean_object* v_res_3972_; 
v_sz_boxed_3970_ = lean_unbox_usize(v_sz_3964_);
lean_dec(v_sz_3964_);
v_i_boxed_3971_ = lean_unbox_usize(v_i_3965_);
lean_dec(v_i_3965_);
v_res_3972_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(v_as_3963_, v_sz_boxed_3970_, v_i_boxed_3971_, v_b_3966_, v___y_3967_, v___y_3968_);
lean_dec(v___y_3968_);
lean_dec_ref(v___y_3967_);
lean_dec_ref(v_as_3963_);
return v_res_3972_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0(lean_object* v___x_3973_, lean_object* v_ns_3974_, lean_object* v_id_3975_, uint8_t v_danglingDot_3976_, lean_object* v_a_3977_, lean_object* v___x_3978_, lean_object* v_alias_3979_, lean_object* v_declNames_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_){
_start:
{
uint8_t v___x_3992_; 
v___x_3992_ = l_Lean_Name_isPrefixOf(v_ns_3974_, v_alias_3979_);
if (v___x_3992_ == 0)
{
lean_dec(v_declNames_3980_);
lean_dec(v_alias_3979_);
lean_dec_ref(v___x_3978_);
goto v___jp_3989_;
}
else
{
lean_object* v___x_3993_; lean_object* v___x_3994_; uint8_t v___x_3995_; 
v___x_3993_ = lean_box(0);
lean_inc(v_alias_3979_);
v___x_3994_ = l_Lean_Name_replacePrefix(v_alias_3979_, v_ns_3974_, v___x_3993_);
v___x_3995_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3975_, v___x_3994_, v_danglingDot_3976_);
lean_dec(v___x_3994_);
if (v___x_3995_ == 0)
{
lean_dec(v_declNames_3980_);
lean_dec(v_alias_3979_);
lean_dec_ref(v___x_3978_);
goto v___jp_3989_;
}
else
{
lean_object* v___x_3996_; 
v___x_3996_ = l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(v_a_3977_, v___x_3978_, v_alias_3979_, v_declNames_3980_, v___y_3981_, v___y_3982_, v___y_3984_, v___y_3985_, v___y_3986_, v___y_3987_);
lean_dec(v_alias_3979_);
return v___x_3996_;
}
}
v___jp_3989_:
{
lean_object* v___x_3990_; lean_object* v___x_3991_; 
v___x_3990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3990_, 0, v___x_3973_);
v___x_3991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3991_, 0, v___x_3990_);
return v___x_3991_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0___boxed(lean_object* v___x_3997_, lean_object* v_ns_3998_, lean_object* v_id_3999_, lean_object* v_danglingDot_4000_, lean_object* v_a_4001_, lean_object* v___x_4002_, lean_object* v_alias_4003_, lean_object* v_declNames_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_){
_start:
{
uint8_t v_danglingDot_boxed_4013_; lean_object* v_res_4014_; 
v_danglingDot_boxed_4013_ = lean_unbox(v_danglingDot_4000_);
v_res_4014_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0(v___x_3997_, v_ns_3998_, v_id_3999_, v_danglingDot_boxed_4013_, v_a_4001_, v___x_4002_, v_alias_4003_, v_declNames_4004_, v___y_4005_, v___y_4006_, v___y_4007_, v___y_4008_, v___y_4009_, v___y_4010_, v___y_4011_);
lean_dec(v___y_4011_);
lean_dec_ref(v___y_4010_);
lean_dec(v___y_4009_);
lean_dec_ref(v___y_4008_);
lean_dec_ref(v___y_4007_);
lean_dec(v___y_4006_);
lean_dec_ref(v___y_4005_);
lean_dec_ref(v_a_4001_);
lean_dec(v_id_3999_);
lean_dec(v_ns_3998_);
return v_res_4014_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(lean_object* v_id_4015_, uint8_t v_danglingDot_4016_, lean_object* v_a_4017_, lean_object* v___x_4018_, lean_object* v_as_x27_4019_, lean_object* v_b_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_){
_start:
{
lean_object* v_a_4030_; 
if (lean_obj_tag(v_as_x27_4019_) == 0)
{
lean_object* v___x_4033_; lean_object* v___x_4034_; 
lean_dec_ref(v___x_4018_);
lean_dec_ref(v_a_4017_);
lean_dec(v_id_4015_);
v___x_4033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4033_, 0, v_b_4020_);
v___x_4034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4034_, 0, v___x_4033_);
return v___x_4034_;
}
else
{
lean_object* v_head_4035_; lean_object* v_tail_4036_; lean_object* v___x_4037_; 
v_head_4035_ = lean_ctor_get(v_as_x27_4019_, 0);
v_tail_4036_ = lean_ctor_get(v_as_x27_4019_, 1);
v___x_4037_ = lean_box(0);
if (lean_obj_tag(v_head_4035_) == 0)
{
lean_object* v_ns_4038_; lean_object* v___x_4039_; lean_object* v___f_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; 
v_ns_4038_ = lean_ctor_get(v_head_4035_, 0);
v___x_4039_ = lean_box(v_danglingDot_4016_);
lean_inc_ref_n(v___x_4018_, 2);
lean_inc_ref(v_a_4017_);
lean_inc(v_id_4015_);
lean_inc(v_ns_4038_);
v___f_4040_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0___boxed), 16, 6);
lean_closure_set(v___f_4040_, 0, v___x_4037_);
lean_closure_set(v___f_4040_, 1, v_ns_4038_);
lean_closure_set(v___f_4040_, 2, v_id_4015_);
lean_closure_set(v___f_4040_, 3, v___x_4039_);
lean_closure_set(v___f_4040_, 4, v_a_4017_);
lean_closure_set(v___f_4040_, 5, v___x_4018_);
v___x_4041_ = l_Lean_getAliasState(v___x_4018_);
v___x_4042_ = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v___x_4041_, v___f_4040_, v___y_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_);
if (lean_obj_tag(v___x_4042_) == 0)
{
lean_object* v_a_4043_; 
v_a_4043_ = lean_ctor_get(v___x_4042_, 0);
lean_inc(v_a_4043_);
lean_dec_ref_known(v___x_4042_, 1);
if (lean_obj_tag(v_a_4043_) == 0)
{
lean_object* v_a_4044_; 
lean_dec_ref(v___x_4018_);
lean_dec_ref(v_a_4017_);
lean_dec(v_id_4015_);
v_a_4044_ = lean_ctor_get(v_a_4043_, 0);
lean_inc(v_a_4044_);
lean_dec_ref_known(v_a_4043_, 1);
v_a_4030_ = v_a_4044_;
goto v___jp_4029_;
}
else
{
lean_dec_ref_known(v_a_4043_, 1);
v_as_x27_4019_ = v_tail_4036_;
v_b_4020_ = v___x_4037_;
goto _start;
}
}
else
{
lean_dec_ref(v___x_4018_);
lean_dec_ref(v_a_4017_);
lean_dec(v_id_4015_);
return v___x_4042_;
}
}
else
{
lean_object* v_id_4046_; lean_object* v_declName_4047_; uint8_t v___x_4048_; 
v_id_4046_ = lean_ctor_get(v_head_4035_, 0);
v_declName_4047_ = lean_ctor_get(v_head_4035_, 1);
lean_inc(v_declName_4047_);
lean_inc_ref(v___x_4018_);
v___x_4048_ = l_Lean_Server_Completion_allowCompletion(v_a_4017_, v___x_4018_, v_declName_4047_);
if (v___x_4048_ == 0)
{
v_as_x27_4019_ = v_tail_4036_;
v_b_4020_ = v___x_4037_;
goto _start;
}
else
{
uint8_t v___x_4050_; 
v___x_4050_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_4015_, v_id_4046_, v_danglingDot_4016_);
if (v___x_4050_ == 0)
{
v_as_x27_4019_ = v_tail_4036_;
v_b_4020_ = v___x_4037_;
goto _start;
}
else
{
lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; 
v___x_4052_ = l_Lean_Name_getString_x21(v_id_4046_);
v___x_4053_ = lean_box(0);
v___x_4054_ = l_Lean_Name_str___override(v___x_4053_, v___x_4052_);
lean_inc(v_declName_4047_);
v___x_4055_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v___x_4054_, v_declName_4047_, v___y_4021_, v___y_4022_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_);
if (lean_obj_tag(v___x_4055_) == 0)
{
lean_dec_ref_known(v___x_4055_, 1);
v_as_x27_4019_ = v_tail_4036_;
v_b_4020_ = v___x_4037_;
goto _start;
}
else
{
lean_dec_ref(v___x_4018_);
lean_dec_ref(v_a_4017_);
lean_dec(v_id_4015_);
return v___x_4055_;
}
}
}
}
}
v___jp_4029_:
{
lean_object* v___x_4031_; lean_object* v___x_4032_; 
v___x_4031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4031_, 0, v_a_4030_);
v___x_4032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4032_, 0, v___x_4031_);
return v___x_4032_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg___boxed(lean_object* v_id_4057_, lean_object* v_danglingDot_4058_, lean_object* v_a_4059_, lean_object* v___x_4060_, lean_object* v_as_x27_4061_, lean_object* v_b_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_, lean_object* v___y_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_){
_start:
{
uint8_t v_danglingDot_boxed_4071_; lean_object* v_res_4072_; 
v_danglingDot_boxed_4071_ = lean_unbox(v_danglingDot_4058_);
v_res_4072_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_4057_, v_danglingDot_boxed_4071_, v_a_4059_, v___x_4060_, v_as_x27_4061_, v_b_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
lean_dec(v___y_4069_);
lean_dec_ref(v___y_4068_);
lean_dec(v___y_4067_);
lean_dec_ref(v___y_4066_);
lean_dec_ref(v___y_4065_);
lean_dec(v___y_4064_);
lean_dec_ref(v___y_4063_);
lean_dec(v_as_x27_4061_);
return v_res_4072_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(lean_object* v_id_4073_, uint8_t v_danglingDot_4074_, lean_object* v_a_4075_, lean_object* v___x_4076_, lean_object* v_as_4077_, lean_object* v_as_x27_4078_, lean_object* v_b_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_){
_start:
{
lean_object* v_a_4089_; 
if (lean_obj_tag(v_as_x27_4078_) == 0)
{
lean_object* v___x_4092_; lean_object* v___x_4093_; 
lean_dec_ref(v___x_4076_);
lean_dec_ref(v_a_4075_);
lean_dec(v_id_4073_);
v___x_4092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4092_, 0, v_b_4079_);
v___x_4093_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4093_, 0, v___x_4092_);
return v___x_4093_;
}
else
{
lean_object* v_head_4094_; lean_object* v_tail_4095_; lean_object* v___x_4096_; 
v_head_4094_ = lean_ctor_get(v_as_x27_4078_, 0);
v_tail_4095_ = lean_ctor_get(v_as_x27_4078_, 1);
v___x_4096_ = lean_box(0);
if (lean_obj_tag(v_head_4094_) == 0)
{
lean_object* v_ns_4097_; lean_object* v___x_4098_; lean_object* v___f_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; 
v_ns_4097_ = lean_ctor_get(v_head_4094_, 0);
v___x_4098_ = lean_box(v_danglingDot_4074_);
lean_inc_ref_n(v___x_4076_, 2);
lean_inc_ref(v_a_4075_);
lean_inc(v_id_4073_);
lean_inc(v_ns_4097_);
v___f_4099_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0___boxed), 16, 6);
lean_closure_set(v___f_4099_, 0, v___x_4096_);
lean_closure_set(v___f_4099_, 1, v_ns_4097_);
lean_closure_set(v___f_4099_, 2, v_id_4073_);
lean_closure_set(v___f_4099_, 3, v___x_4098_);
lean_closure_set(v___f_4099_, 4, v_a_4075_);
lean_closure_set(v___f_4099_, 5, v___x_4076_);
v___x_4100_ = l_Lean_getAliasState(v___x_4076_);
v___x_4101_ = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v___x_4100_, v___f_4099_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_);
if (lean_obj_tag(v___x_4101_) == 0)
{
lean_object* v_a_4102_; 
v_a_4102_ = lean_ctor_get(v___x_4101_, 0);
lean_inc(v_a_4102_);
lean_dec_ref_known(v___x_4101_, 1);
if (lean_obj_tag(v_a_4102_) == 0)
{
lean_object* v_a_4103_; 
lean_dec_ref(v___x_4076_);
lean_dec_ref(v_a_4075_);
lean_dec(v_id_4073_);
v_a_4103_ = lean_ctor_get(v_a_4102_, 0);
lean_inc(v_a_4103_);
lean_dec_ref_known(v_a_4102_, 1);
v_a_4089_ = v_a_4103_;
goto v___jp_4088_;
}
else
{
lean_object* v___x_4104_; 
lean_dec_ref_known(v_a_4102_, 1);
v___x_4104_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_4073_, v_danglingDot_4074_, v_a_4075_, v___x_4076_, v_tail_4095_, v___x_4096_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_);
return v___x_4104_;
}
}
else
{
lean_dec_ref(v___x_4076_);
lean_dec_ref(v_a_4075_);
lean_dec(v_id_4073_);
return v___x_4101_;
}
}
else
{
lean_object* v_id_4105_; lean_object* v_declName_4106_; uint8_t v___x_4107_; 
v_id_4105_ = lean_ctor_get(v_head_4094_, 0);
v_declName_4106_ = lean_ctor_get(v_head_4094_, 1);
lean_inc(v_declName_4106_);
lean_inc_ref(v___x_4076_);
v___x_4107_ = l_Lean_Server_Completion_allowCompletion(v_a_4075_, v___x_4076_, v_declName_4106_);
if (v___x_4107_ == 0)
{
lean_object* v___x_4108_; 
v___x_4108_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_4073_, v_danglingDot_4074_, v_a_4075_, v___x_4076_, v_tail_4095_, v___x_4096_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_);
return v___x_4108_;
}
else
{
uint8_t v___x_4109_; 
v___x_4109_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_4073_, v_id_4105_, v_danglingDot_4074_);
if (v___x_4109_ == 0)
{
lean_object* v___x_4110_; 
v___x_4110_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_4073_, v_danglingDot_4074_, v_a_4075_, v___x_4076_, v_tail_4095_, v___x_4096_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_);
return v___x_4110_;
}
else
{
lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; 
v___x_4111_ = l_Lean_Name_getString_x21(v_id_4105_);
v___x_4112_ = lean_box(0);
v___x_4113_ = l_Lean_Name_str___override(v___x_4112_, v___x_4111_);
lean_inc(v_declName_4106_);
v___x_4114_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v___x_4113_, v_declName_4106_, v___y_4080_, v___y_4081_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_);
if (lean_obj_tag(v___x_4114_) == 0)
{
lean_object* v___x_4115_; 
lean_dec_ref_known(v___x_4114_, 1);
v___x_4115_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_4073_, v_danglingDot_4074_, v_a_4075_, v___x_4076_, v_tail_4095_, v___x_4096_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_);
return v___x_4115_;
}
else
{
lean_dec_ref(v___x_4076_);
lean_dec_ref(v_a_4075_);
lean_dec(v_id_4073_);
return v___x_4114_;
}
}
}
}
}
v___jp_4088_:
{
lean_object* v___x_4090_; lean_object* v___x_4091_; 
v___x_4090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4090_, 0, v_a_4089_);
v___x_4091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4091_, 0, v___x_4090_);
return v___x_4091_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___boxed(lean_object* v_id_4116_, lean_object* v_danglingDot_4117_, lean_object* v_a_4118_, lean_object* v___x_4119_, lean_object* v_as_4120_, lean_object* v_as_x27_4121_, lean_object* v_b_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_){
_start:
{
uint8_t v_danglingDot_boxed_4131_; lean_object* v_res_4132_; 
v_danglingDot_boxed_4131_ = lean_unbox(v_danglingDot_4117_);
v_res_4132_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(v_id_4116_, v_danglingDot_boxed_4131_, v_a_4118_, v___x_4119_, v_as_4120_, v_as_x27_4121_, v_b_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_, v___y_4128_, v___y_4129_);
lean_dec(v___y_4129_);
lean_dec_ref(v___y_4128_);
lean_dec(v___y_4127_);
lean_dec_ref(v___y_4126_);
lean_dec_ref(v___y_4125_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v_as_x27_4121_);
lean_dec(v_as_4120_);
return v_res_4132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore(lean_object* v_ctx_4133_, lean_object* v_stx_4134_, lean_object* v_id_4135_, lean_object* v_hoverInfo_4136_, uint8_t v_danglingDot_4137_, lean_object* v_a_4138_, lean_object* v_a_4139_, lean_object* v_a_4140_, lean_object* v_a_4141_, lean_object* v_a_4142_, lean_object* v_a_4143_, lean_object* v_a_4144_){
_start:
{
lean_object* v___y_4147_; lean_object* v___y_4148_; lean_object* v___y_4149_; lean_object* v___y_4150_; lean_object* v___y_4151_; lean_object* v___y_4152_; lean_object* v___y_4153_; lean_object* v___y_4154_; uint8_t v___y_4155_; lean_object* v___y_4156_; lean_object* v___y_4157_; lean_object* v_id_4198_; uint8_t v_danglingDot_4199_; lean_object* v___y_4200_; lean_object* v___y_4201_; lean_object* v___y_4202_; lean_object* v___y_4203_; lean_object* v___y_4204_; lean_object* v___y_4205_; lean_object* v___y_4206_; lean_object* v_id_4218_; lean_object* v___y_4219_; lean_object* v___y_4220_; lean_object* v___y_4221_; lean_object* v___y_4222_; lean_object* v___y_4223_; lean_object* v___y_4224_; lean_object* v___y_4225_; uint8_t v___x_4232_; 
v___x_4232_ = l_Lean_Name_hasMacroScopes(v_id_4135_);
if (v___x_4232_ == 0)
{
v_id_4218_ = v_id_4135_;
v___y_4219_ = v_a_4138_;
v___y_4220_ = v_a_4139_;
v___y_4221_ = v_a_4140_;
v___y_4222_ = v_a_4141_;
v___y_4223_ = v_a_4142_;
v___y_4224_ = v_a_4143_;
v___y_4225_ = v_a_4144_;
goto v___jp_4217_;
}
else
{
lean_object* v___x_4233_; 
v___x_4233_ = l_Lean_Syntax_getHeadInfo(v_stx_4134_);
if (lean_obj_tag(v___x_4233_) == 0)
{
lean_object* v_id_4234_; 
lean_dec_ref_known(v___x_4233_, 4);
v_id_4234_ = l_Lean_Name_eraseMacroScopes(v_id_4135_);
lean_dec(v_id_4135_);
v_id_4218_ = v_id_4234_;
v___y_4219_ = v_a_4138_;
v___y_4220_ = v_a_4139_;
v___y_4221_ = v_a_4140_;
v___y_4222_ = v_a_4141_;
v___y_4223_ = v_a_4142_;
v___y_4224_ = v_a_4143_;
v___y_4225_ = v_a_4144_;
goto v___jp_4217_;
}
else
{
lean_dec(v___x_4233_);
lean_dec(v_hoverInfo_4136_);
lean_dec(v_id_4135_);
lean_dec_ref(v_ctx_4133_);
goto v___jp_4229_;
}
}
v___jp_4146_:
{
lean_object* v___x_4158_; lean_object* v_env_4159_; lean_object* v___x_4160_; 
v___x_4158_ = lean_st_ref_get(v___y_4156_);
v_env_4159_ = lean_ctor_get(v___x_4158_, 0);
lean_inc_ref(v_env_4159_);
lean_dec(v___x_4158_);
v___x_4160_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(v___y_4154_, v___y_4151_, v___y_4150_, v___y_4153_, v___y_4147_, v___y_4157_, v___y_4152_, v___y_4156_);
if (lean_obj_tag(v___x_4160_) == 0)
{
lean_object* v_a_4161_; 
v_a_4161_ = lean_ctor_get(v___x_4160_, 0);
if (lean_obj_tag(v_a_4161_) == 0)
{
lean_dec_ref(v_env_4159_);
lean_dec_ref(v___y_4149_);
lean_dec(v___y_4148_);
lean_dec_ref(v_ctx_4133_);
return v___x_4160_;
}
else
{
lean_object* v___x_4162_; lean_object* v_a_4163_; 
lean_dec_ref_known(v___x_4160_, 1);
v___x_4162_ = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(v___y_4153_);
v_a_4163_ = lean_ctor_get(v___x_4162_, 0);
if (lean_obj_tag(v_a_4163_) == 0)
{
lean_dec_ref(v_env_4159_);
lean_dec_ref(v___y_4149_);
lean_dec(v___y_4148_);
lean_dec_ref(v_ctx_4133_);
return v___x_4162_;
}
else
{
lean_object* v___x_4164_; 
lean_dec_ref(v___x_4162_);
lean_inc_ref(v_env_4159_);
v___x_4164_ = l_Lean_Server_Completion_getEligibleHeaderDecls(v_env_4159_, v___y_4147_, v___y_4157_, v___y_4152_, v___y_4156_);
if (lean_obj_tag(v___x_4164_) == 0)
{
lean_object* v_toCommandContextInfo_4165_; lean_object* v_a_4166_; lean_object* v_currNamespace_4167_; lean_object* v_openDecls_4168_; lean_object* v___f_4169_; lean_object* v___f_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; 
v_toCommandContextInfo_4165_ = lean_ctor_get(v_ctx_4133_, 0);
v_a_4166_ = lean_ctor_get(v___x_4164_, 0);
lean_inc_n(v_a_4166_, 2);
lean_dec_ref_known(v___x_4164_, 1);
v_currNamespace_4167_ = lean_ctor_get(v_toCommandContextInfo_4165_, 5);
v_openDecls_4168_ = lean_ctor_get(v_toCommandContextInfo_4165_, 6);
lean_inc_ref_n(v_env_4159_, 2);
v___f_4169_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2___boxed), 12, 2);
lean_closure_set(v___f_4169_, 0, v_a_4166_);
lean_closure_set(v___f_4169_, 1, v_env_4159_);
lean_inc(v_currNamespace_4167_);
v___f_4170_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3___boxed), 13, 3);
lean_closure_set(v___f_4170_, 0, v___y_4149_);
lean_closure_set(v___f_4170_, 1, v___f_4169_);
lean_closure_set(v___f_4170_, 2, v_currNamespace_4167_);
v___x_4171_ = lean_box(0);
lean_inc(v___y_4148_);
v___x_4172_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(v___y_4148_, v___y_4155_, v_a_4166_, v_env_4159_, v_openDecls_4168_, v_openDecls_4168_, v___x_4171_, v___y_4151_, v___y_4150_, v___y_4153_, v___y_4147_, v___y_4157_, v___y_4152_, v___y_4156_);
if (lean_obj_tag(v___x_4172_) == 0)
{
lean_object* v_a_4173_; 
v_a_4173_ = lean_ctor_get(v___x_4172_, 0);
if (lean_obj_tag(v_a_4173_) == 0)
{
lean_dec_ref(v___f_4170_);
lean_dec_ref(v_env_4159_);
lean_dec(v___y_4148_);
lean_dec_ref(v_ctx_4133_);
return v___x_4172_;
}
else
{
lean_object* v___x_4174_; lean_object* v___x_4175_; 
lean_dec_ref_known(v___x_4172_, 1);
lean_inc_ref(v_env_4159_);
v___x_4174_ = l_Lean_getAliasState(v_env_4159_);
v___x_4175_ = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v___x_4174_, v___f_4170_, v___y_4151_, v___y_4150_, v___y_4153_, v___y_4147_, v___y_4157_, v___y_4152_, v___y_4156_);
if (lean_obj_tag(v___x_4175_) == 0)
{
lean_object* v_a_4176_; 
v_a_4176_ = lean_ctor_get(v___x_4175_, 0);
if (lean_obj_tag(v_a_4176_) == 0)
{
lean_dec_ref(v_env_4159_);
lean_dec(v___y_4148_);
lean_dec_ref(v_ctx_4133_);
return v___x_4175_;
}
else
{
lean_dec_ref_known(v___x_4175_, 1);
if (v___y_4155_ == 0)
{
if (lean_obj_tag(v___y_4148_) == 1)
{
lean_object* v_pre_4177_; 
v_pre_4177_ = lean_ctor_get(v___y_4148_, 0);
if (lean_obj_tag(v_pre_4177_) == 0)
{
lean_object* v_str_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; size_t v_sz_4181_; size_t v___x_4182_; lean_object* v___x_4183_; 
v_str_4178_ = lean_ctor_get(v___y_4148_, 1);
v___x_4179_ = l_Lean_Parser_getTokenTable(v_env_4159_);
v___x_4180_ = l_Lean_Data_Trie_findPrefix___redArg(v___x_4179_, v_str_4178_);
lean_dec_ref(v___x_4179_);
v_sz_4181_ = lean_array_size(v___x_4180_);
v___x_4182_ = ((size_t)0ULL);
v___x_4183_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(v___x_4180_, v_sz_4181_, v___x_4182_, v___x_4171_, v___y_4151_, v___y_4150_);
lean_dec_ref(v___x_4180_);
if (lean_obj_tag(v___x_4183_) == 0)
{
lean_object* v_a_4184_; 
v_a_4184_ = lean_ctor_get(v___x_4183_, 0);
if (lean_obj_tag(v_a_4184_) == 0)
{
lean_dec_ref_known(v___y_4148_, 2);
lean_dec_ref(v_ctx_4133_);
return v___x_4183_;
}
else
{
lean_object* v___x_4185_; 
lean_dec_ref_known(v___x_4183_, 1);
v___x_4185_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_4133_, v___y_4148_, v___y_4155_, v___y_4151_, v___y_4150_, v___y_4153_, v___y_4147_, v___y_4157_, v___y_4152_, v___y_4156_);
return v___x_4185_;
}
}
else
{
lean_dec_ref_known(v___y_4148_, 2);
lean_dec_ref(v_ctx_4133_);
return v___x_4183_;
}
}
else
{
lean_object* v___x_4186_; 
lean_dec_ref(v_env_4159_);
v___x_4186_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_4133_, v___y_4148_, v___y_4155_, v___y_4151_, v___y_4150_, v___y_4153_, v___y_4147_, v___y_4157_, v___y_4152_, v___y_4156_);
return v___x_4186_;
}
}
else
{
lean_object* v___x_4187_; 
lean_dec_ref(v_env_4159_);
v___x_4187_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_4133_, v___y_4148_, v___y_4155_, v___y_4151_, v___y_4150_, v___y_4153_, v___y_4147_, v___y_4157_, v___y_4152_, v___y_4156_);
return v___x_4187_;
}
}
else
{
lean_object* v___x_4188_; 
lean_dec_ref(v_env_4159_);
v___x_4188_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_4133_, v___y_4148_, v___y_4155_, v___y_4151_, v___y_4150_, v___y_4153_, v___y_4147_, v___y_4157_, v___y_4152_, v___y_4156_);
return v___x_4188_;
}
}
}
else
{
lean_dec_ref(v_env_4159_);
lean_dec(v___y_4148_);
lean_dec_ref(v_ctx_4133_);
return v___x_4175_;
}
}
}
else
{
lean_dec_ref(v___f_4170_);
lean_dec_ref(v_env_4159_);
lean_dec(v___y_4148_);
lean_dec_ref(v_ctx_4133_);
return v___x_4172_;
}
}
else
{
lean_object* v_a_4189_; lean_object* v___x_4191_; uint8_t v_isShared_4192_; uint8_t v_isSharedCheck_4196_; 
lean_dec_ref(v_env_4159_);
lean_dec_ref(v___y_4149_);
lean_dec(v___y_4148_);
lean_dec_ref(v_ctx_4133_);
v_a_4189_ = lean_ctor_get(v___x_4164_, 0);
v_isSharedCheck_4196_ = !lean_is_exclusive(v___x_4164_);
if (v_isSharedCheck_4196_ == 0)
{
v___x_4191_ = v___x_4164_;
v_isShared_4192_ = v_isSharedCheck_4196_;
goto v_resetjp_4190_;
}
else
{
lean_inc(v_a_4189_);
lean_dec(v___x_4164_);
v___x_4191_ = lean_box(0);
v_isShared_4192_ = v_isSharedCheck_4196_;
goto v_resetjp_4190_;
}
v_resetjp_4190_:
{
lean_object* v___x_4194_; 
if (v_isShared_4192_ == 0)
{
v___x_4194_ = v___x_4191_;
goto v_reusejp_4193_;
}
else
{
lean_object* v_reuseFailAlloc_4195_; 
v_reuseFailAlloc_4195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4195_, 0, v_a_4189_);
v___x_4194_ = v_reuseFailAlloc_4195_;
goto v_reusejp_4193_;
}
v_reusejp_4193_:
{
return v___x_4194_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_env_4159_);
lean_dec_ref(v___y_4149_);
lean_dec(v___y_4148_);
lean_dec_ref(v_ctx_4133_);
return v___x_4160_;
}
}
v___jp_4197_:
{
lean_object* v___x_4207_; lean_object* v___f_4208_; lean_object* v___x_4209_; lean_object* v___f_4210_; uint8_t v___x_4211_; 
v___x_4207_ = lean_box(v_danglingDot_4199_);
lean_inc_n(v_id_4198_, 2);
lean_inc_ref(v_ctx_4133_);
v___f_4208_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0___boxed), 13, 3);
lean_closure_set(v___f_4208_, 0, v_ctx_4133_);
lean_closure_set(v___f_4208_, 1, v_id_4198_);
lean_closure_set(v___f_4208_, 2, v___x_4207_);
v___x_4209_ = lean_box(v_danglingDot_4199_);
v___f_4210_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4210_, 0, v_id_4198_);
lean_closure_set(v___f_4210_, 1, v___x_4209_);
v___x_4211_ = l_Lean_Name_isAtomic(v_id_4198_);
if (v___x_4211_ == 0)
{
v___y_4147_ = v___y_4203_;
v___y_4148_ = v_id_4198_;
v___y_4149_ = v___f_4210_;
v___y_4150_ = v___y_4201_;
v___y_4151_ = v___y_4200_;
v___y_4152_ = v___y_4205_;
v___y_4153_ = v___y_4202_;
v___y_4154_ = v___f_4208_;
v___y_4155_ = v_danglingDot_4199_;
v___y_4156_ = v___y_4206_;
v___y_4157_ = v___y_4204_;
goto v___jp_4146_;
}
else
{
lean_object* v_lctx_4212_; lean_object* v_decls_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; 
v_lctx_4212_ = lean_ctor_get(v___y_4203_, 2);
v_decls_4213_ = lean_ctor_get(v_lctx_4212_, 1);
v___x_4214_ = lean_box(0);
v___x_4215_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6(v_id_4198_, v_danglingDot_4199_, v_decls_4213_, v___x_4214_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_);
if (lean_obj_tag(v___x_4215_) == 0)
{
lean_object* v_a_4216_; 
v_a_4216_ = lean_ctor_get(v___x_4215_, 0);
if (lean_obj_tag(v_a_4216_) == 0)
{
lean_dec_ref(v___f_4210_);
lean_dec_ref(v___f_4208_);
lean_dec(v_id_4198_);
lean_dec_ref(v_ctx_4133_);
return v___x_4215_;
}
else
{
lean_dec_ref_known(v___x_4215_, 1);
v___y_4147_ = v___y_4203_;
v___y_4148_ = v_id_4198_;
v___y_4149_ = v___f_4210_;
v___y_4150_ = v___y_4201_;
v___y_4151_ = v___y_4200_;
v___y_4152_ = v___y_4205_;
v___y_4153_ = v___y_4202_;
v___y_4154_ = v___f_4208_;
v___y_4155_ = v_danglingDot_4199_;
v___y_4156_ = v___y_4206_;
v___y_4157_ = v___y_4204_;
goto v___jp_4146_;
}
}
else
{
lean_dec_ref(v___f_4210_);
lean_dec_ref(v___f_4208_);
lean_dec(v_id_4198_);
lean_dec_ref(v_ctx_4133_);
return v___x_4215_;
}
}
}
v___jp_4217_:
{
if (lean_obj_tag(v_hoverInfo_4136_) == 0)
{
v_id_4198_ = v_id_4218_;
v_danglingDot_4199_ = v_danglingDot_4137_;
v___y_4200_ = v___y_4219_;
v___y_4201_ = v___y_4220_;
v___y_4202_ = v___y_4221_;
v___y_4203_ = v___y_4222_;
v___y_4204_ = v___y_4223_;
v___y_4205_ = v___y_4224_;
v___y_4206_ = v___y_4225_;
goto v___jp_4197_;
}
else
{
lean_object* v_delta_4226_; lean_object* v_id_4227_; uint8_t v_danglingDot_4228_; 
v_delta_4226_ = lean_ctor_get(v_hoverInfo_4136_, 0);
lean_inc(v_delta_4226_);
lean_dec_ref_known(v_hoverInfo_4136_, 1);
v_id_4227_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate(v_id_4218_, v_delta_4226_);
v_danglingDot_4228_ = 0;
v_id_4198_ = v_id_4227_;
v_danglingDot_4199_ = v_danglingDot_4228_;
v___y_4200_ = v___y_4219_;
v___y_4201_ = v___y_4220_;
v___y_4202_ = v___y_4221_;
v___y_4203_ = v___y_4222_;
v___y_4204_ = v___y_4223_;
v___y_4205_ = v___y_4224_;
v___y_4206_ = v___y_4225_;
goto v___jp_4197_;
}
}
v___jp_4229_:
{
lean_object* v___x_4230_; lean_object* v___x_4231_; 
v___x_4230_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_4231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4231_, 0, v___x_4230_);
return v___x_4231_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___boxed(lean_object* v_ctx_4235_, lean_object* v_stx_4236_, lean_object* v_id_4237_, lean_object* v_hoverInfo_4238_, lean_object* v_danglingDot_4239_, lean_object* v_a_4240_, lean_object* v_a_4241_, lean_object* v_a_4242_, lean_object* v_a_4243_, lean_object* v_a_4244_, lean_object* v_a_4245_, lean_object* v_a_4246_, lean_object* v_a_4247_){
_start:
{
uint8_t v_danglingDot_boxed_4248_; lean_object* v_res_4249_; 
v_danglingDot_boxed_4248_ = lean_unbox(v_danglingDot_4239_);
v_res_4249_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore(v_ctx_4235_, v_stx_4236_, v_id_4237_, v_hoverInfo_4238_, v_danglingDot_boxed_4248_, v_a_4240_, v_a_4241_, v_a_4242_, v_a_4243_, v_a_4244_, v_a_4245_, v_a_4246_);
lean_dec(v_a_4246_);
lean_dec_ref(v_a_4245_);
lean_dec(v_a_4244_);
lean_dec_ref(v_a_4243_);
lean_dec_ref(v_a_4242_);
lean_dec(v_a_4241_);
lean_dec_ref(v_a_4240_);
lean_dec(v_stx_4236_);
return v_res_4249_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2(lean_object* v_a_4250_, lean_object* v___x_4251_, lean_object* v_alias_4252_, lean_object* v_as_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_, lean_object* v___y_4260_){
_start:
{
lean_object* v___x_4262_; 
v___x_4262_ = l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(v_a_4250_, v___x_4251_, v_alias_4252_, v_as_4253_, v___y_4254_, v___y_4255_, v___y_4257_, v___y_4258_, v___y_4259_, v___y_4260_);
return v___x_4262_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___boxed(lean_object* v_a_4263_, lean_object* v___x_4264_, lean_object* v_alias_4265_, lean_object* v_as_4266_, lean_object* v___y_4267_, lean_object* v___y_4268_, lean_object* v___y_4269_, lean_object* v___y_4270_, lean_object* v___y_4271_, lean_object* v___y_4272_, lean_object* v___y_4273_, lean_object* v___y_4274_){
_start:
{
lean_object* v_res_4275_; 
v_res_4275_ = l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2(v_a_4263_, v___x_4264_, v_alias_4265_, v_as_4266_, v___y_4267_, v___y_4268_, v___y_4269_, v___y_4270_, v___y_4271_, v___y_4272_, v___y_4273_);
lean_dec(v___y_4273_);
lean_dec_ref(v___y_4272_);
lean_dec(v___y_4271_);
lean_dec_ref(v___y_4270_);
lean_dec_ref(v___y_4269_);
lean_dec(v___y_4268_);
lean_dec_ref(v___y_4267_);
lean_dec(v_alias_4265_);
lean_dec_ref(v_a_4263_);
return v_res_4275_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3(lean_object* v_00_u03b2_4276_, lean_object* v_s_4277_, lean_object* v_f_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_, lean_object* v___y_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_){
_start:
{
lean_object* v___x_4287_; 
v___x_4287_ = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v_s_4277_, v_f_4278_, v___y_4279_, v___y_4280_, v___y_4281_, v___y_4282_, v___y_4283_, v___y_4284_, v___y_4285_);
return v___x_4287_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___boxed(lean_object* v_00_u03b2_4288_, lean_object* v_s_4289_, lean_object* v_f_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_){
_start:
{
lean_object* v_res_4299_; 
v_res_4299_ = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3(v_00_u03b2_4288_, v_s_4289_, v_f_4290_, v___y_4291_, v___y_4292_, v___y_4293_, v___y_4294_, v___y_4295_, v___y_4296_, v___y_4297_);
lean_dec(v___y_4297_);
lean_dec_ref(v___y_4296_);
lean_dec(v___y_4295_);
lean_dec_ref(v___y_4294_);
lean_dec_ref(v___y_4293_);
lean_dec(v___y_4292_);
lean_dec_ref(v___y_4291_);
return v_res_4299_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4(lean_object* v_id_4300_, uint8_t v_danglingDot_4301_, lean_object* v_a_4302_, lean_object* v___x_4303_, lean_object* v_as_4304_, lean_object* v_as_x27_4305_, lean_object* v_b_4306_, lean_object* v_a_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_){
_start:
{
lean_object* v___x_4316_; 
v___x_4316_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(v_id_4300_, v_danglingDot_4301_, v_a_4302_, v___x_4303_, v_as_4304_, v_as_x27_4305_, v_b_4306_, v___y_4308_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_);
return v___x_4316_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___boxed(lean_object* v_id_4317_, lean_object* v_danglingDot_4318_, lean_object* v_a_4319_, lean_object* v___x_4320_, lean_object* v_as_4321_, lean_object* v_as_x27_4322_, lean_object* v_b_4323_, lean_object* v_a_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_){
_start:
{
uint8_t v_danglingDot_boxed_4333_; lean_object* v_res_4334_; 
v_danglingDot_boxed_4333_ = lean_unbox(v_danglingDot_4318_);
v_res_4334_ = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4(v_id_4317_, v_danglingDot_boxed_4333_, v_a_4319_, v___x_4320_, v_as_4321_, v_as_x27_4322_, v_b_4323_, v_a_4324_, v___y_4325_, v___y_4326_, v___y_4327_, v___y_4328_, v___y_4329_, v___y_4330_, v___y_4331_);
lean_dec(v___y_4331_);
lean_dec_ref(v___y_4330_);
lean_dec(v___y_4329_);
lean_dec_ref(v___y_4328_);
lean_dec_ref(v___y_4327_);
lean_dec(v___y_4326_);
lean_dec_ref(v___y_4325_);
lean_dec(v_as_x27_4322_);
lean_dec(v_as_4321_);
return v_res_4334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5(lean_object* v_as_4335_, size_t v_sz_4336_, size_t v_i_4337_, lean_object* v_b_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_, lean_object* v___y_4345_){
_start:
{
lean_object* v___x_4347_; 
v___x_4347_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(v_as_4335_, v_sz_4336_, v_i_4337_, v_b_4338_, v___y_4339_, v___y_4340_);
return v___x_4347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___boxed(lean_object* v_as_4348_, lean_object* v_sz_4349_, lean_object* v_i_4350_, lean_object* v_b_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_){
_start:
{
size_t v_sz_boxed_4360_; size_t v_i_boxed_4361_; lean_object* v_res_4362_; 
v_sz_boxed_4360_ = lean_unbox_usize(v_sz_4349_);
lean_dec(v_sz_4349_);
v_i_boxed_4361_ = lean_unbox_usize(v_i_4350_);
lean_dec(v_i_4350_);
v_res_4362_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5(v_as_4348_, v_sz_boxed_4360_, v_i_boxed_4361_, v_b_4351_, v___y_4352_, v___y_4353_, v___y_4354_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_);
lean_dec(v___y_4358_);
lean_dec_ref(v___y_4357_);
lean_dec(v___y_4356_);
lean_dec_ref(v___y_4355_);
lean_dec_ref(v___y_4354_);
lean_dec(v___y_4353_);
lean_dec_ref(v___y_4352_);
lean_dec_ref(v_as_4348_);
return v_res_4362_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4(lean_object* v_00_u03b2_4363_, lean_object* v_f_4364_, lean_object* v_x_4365_, lean_object* v_x_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_){
_start:
{
lean_object* v___x_4375_; 
v___x_4375_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(v_f_4364_, v_x_4365_, v_x_4366_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_, v___y_4371_, v___y_4372_, v___y_4373_);
return v___x_4375_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___boxed(lean_object* v_00_u03b2_4376_, lean_object* v_f_4377_, lean_object* v_x_4378_, lean_object* v_x_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_){
_start:
{
lean_object* v_res_4388_; 
v_res_4388_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4(v_00_u03b2_4376_, v_f_4377_, v_x_4378_, v_x_4379_, v___y_4380_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_, v___y_4385_, v___y_4386_);
lean_dec(v___y_4386_);
lean_dec_ref(v___y_4385_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec_ref(v___y_4382_);
lean_dec(v___y_4381_);
lean_dec_ref(v___y_4380_);
return v_res_4388_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5(lean_object* v_00_u03b2_4389_, lean_object* v_map_4390_, lean_object* v_f_4391_, lean_object* v___y_4392_, lean_object* v___y_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_){
_start:
{
lean_object* v___x_4400_; 
v___x_4400_ = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(v_map_4390_, v_f_4391_, v___y_4392_, v___y_4393_, v___y_4394_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
return v___x_4400_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___boxed(lean_object* v_00_u03b2_4401_, lean_object* v_map_4402_, lean_object* v_f_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_){
_start:
{
lean_object* v_res_4412_; 
v_res_4412_ = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5(v_00_u03b2_4401_, v_map_4402_, v_f_4403_, v___y_4404_, v___y_4405_, v___y_4406_, v___y_4407_, v___y_4408_, v___y_4409_, v___y_4410_);
lean_dec(v___y_4410_);
lean_dec_ref(v___y_4409_);
lean_dec(v___y_4408_);
lean_dec_ref(v___y_4407_);
lean_dec_ref(v___y_4406_);
lean_dec(v___y_4405_);
lean_dec_ref(v___y_4404_);
return v_res_4412_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6(lean_object* v_00_u03b2_4413_, lean_object* v_f_4414_, lean_object* v_as_4415_, size_t v_i_4416_, size_t v_stop_4417_, lean_object* v_b_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_){
_start:
{
lean_object* v___x_4427_; 
v___x_4427_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(v_f_4414_, v_as_4415_, v_i_4416_, v_stop_4417_, v_b_4418_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_, v___y_4423_, v___y_4424_, v___y_4425_);
return v___x_4427_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___boxed(lean_object* v_00_u03b2_4428_, lean_object* v_f_4429_, lean_object* v_as_4430_, lean_object* v_i_4431_, lean_object* v_stop_4432_, lean_object* v_b_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_){
_start:
{
size_t v_i_boxed_4442_; size_t v_stop_boxed_4443_; lean_object* v_res_4444_; 
v_i_boxed_4442_ = lean_unbox_usize(v_i_4431_);
lean_dec(v_i_4431_);
v_stop_boxed_4443_ = lean_unbox_usize(v_stop_4432_);
lean_dec(v_stop_4432_);
v_res_4444_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6(v_00_u03b2_4428_, v_f_4429_, v_as_4430_, v_i_boxed_4442_, v_stop_boxed_4443_, v_b_4433_, v___y_4434_, v___y_4435_, v___y_4436_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_);
lean_dec(v___y_4440_);
lean_dec_ref(v___y_4439_);
lean_dec(v___y_4438_);
lean_dec_ref(v___y_4437_);
lean_dec_ref(v___y_4436_);
lean_dec(v___y_4435_);
lean_dec_ref(v___y_4434_);
lean_dec_ref(v_as_4430_);
return v_res_4444_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8(lean_object* v_id_4445_, uint8_t v_danglingDot_4446_, lean_object* v_a_4447_, lean_object* v___x_4448_, lean_object* v_as_4449_, lean_object* v_as_x27_4450_, lean_object* v_b_4451_, lean_object* v_a_4452_, lean_object* v___y_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_, lean_object* v___y_4458_, lean_object* v___y_4459_){
_start:
{
lean_object* v___x_4461_; 
v___x_4461_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_4445_, v_danglingDot_4446_, v_a_4447_, v___x_4448_, v_as_x27_4450_, v_b_4451_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
return v___x_4461_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___boxed(lean_object* v_id_4462_, lean_object* v_danglingDot_4463_, lean_object* v_a_4464_, lean_object* v___x_4465_, lean_object* v_as_4466_, lean_object* v_as_x27_4467_, lean_object* v_b_4468_, lean_object* v_a_4469_, lean_object* v___y_4470_, lean_object* v___y_4471_, lean_object* v___y_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_){
_start:
{
uint8_t v_danglingDot_boxed_4478_; lean_object* v_res_4479_; 
v_danglingDot_boxed_4478_ = lean_unbox(v_danglingDot_4463_);
v_res_4479_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8(v_id_4462_, v_danglingDot_boxed_4478_, v_a_4464_, v___x_4465_, v_as_4466_, v_as_x27_4467_, v_b_4468_, v_a_4469_, v___y_4470_, v___y_4471_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_);
lean_dec(v___y_4476_);
lean_dec_ref(v___y_4475_);
lean_dec(v___y_4474_);
lean_dec_ref(v___y_4473_);
lean_dec_ref(v___y_4472_);
lean_dec(v___y_4471_);
lean_dec_ref(v___y_4470_);
lean_dec(v_as_x27_4467_);
lean_dec(v_as_4466_);
return v_res_4479_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_4480_, lean_object* v_map_4481_, lean_object* v_f_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_, lean_object* v___y_4485_, lean_object* v___y_4486_, lean_object* v___y_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_, lean_object* v___y_4490_){
_start:
{
lean_object* v___x_4492_; 
v___x_4492_ = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(v_map_4481_, v_f_4482_, v___y_4483_, v___y_4484_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_, v___y_4489_, v___y_4490_);
return v___x_4492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_4493_, lean_object* v_map_4494_, lean_object* v_f_4495_, lean_object* v___y_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_){
_start:
{
lean_object* v_res_4505_; 
v_res_4505_ = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3(v_00_u03b2_4493_, v_map_4494_, v_f_4495_, v___y_4496_, v___y_4497_, v___y_4498_, v___y_4499_, v___y_4500_, v___y_4501_, v___y_4502_, v___y_4503_);
lean_dec(v___y_4503_);
lean_dec_ref(v___y_4502_);
lean_dec(v___y_4501_);
lean_dec_ref(v___y_4500_);
lean_dec_ref(v___y_4499_);
lean_dec(v___y_4498_);
lean_dec_ref(v___y_4497_);
return v_res_4505_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg(lean_object* v_map_4506_, lean_object* v_f_4507_, lean_object* v_init_4508_, lean_object* v___y_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_, lean_object* v___y_4513_, lean_object* v___y_4514_, lean_object* v___y_4515_){
_start:
{
lean_object* v___x_4517_; 
v___x_4517_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_4507_, v_map_4506_, v_init_4508_, v___y_4509_, v___y_4510_, v___y_4511_, v___y_4512_, v___y_4513_, v___y_4514_, v___y_4515_);
return v___x_4517_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg___boxed(lean_object* v_map_4518_, lean_object* v_f_4519_, lean_object* v_init_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_){
_start:
{
lean_object* v_res_4529_; 
v_res_4529_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg(v_map_4518_, v_f_4519_, v_init_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_);
lean_dec(v___y_4527_);
lean_dec_ref(v___y_4526_);
lean_dec(v___y_4525_);
lean_dec_ref(v___y_4524_);
lean_dec_ref(v___y_4523_);
lean_dec(v___y_4522_);
lean_dec_ref(v___y_4521_);
return v_res_4529_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9(lean_object* v_00_u03c3_4530_, lean_object* v_00_u03b2_4531_, lean_object* v_map_4532_, lean_object* v_f_4533_, lean_object* v_init_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_){
_start:
{
lean_object* v___x_4543_; 
v___x_4543_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_4533_, v_map_4532_, v_init_4534_, v___y_4535_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_);
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___boxed(lean_object* v_00_u03c3_4544_, lean_object* v_00_u03b2_4545_, lean_object* v_map_4546_, lean_object* v_f_4547_, lean_object* v_init_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_){
_start:
{
lean_object* v_res_4557_; 
v_res_4557_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9(v_00_u03c3_4544_, v_00_u03b2_4545_, v_map_4546_, v_f_4547_, v_init_4548_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_, v___y_4555_);
lean_dec(v___y_4555_);
lean_dec_ref(v___y_4554_);
lean_dec(v___y_4553_);
lean_dec_ref(v___y_4552_);
lean_dec_ref(v___y_4551_);
lean_dec(v___y_4550_);
lean_dec_ref(v___y_4549_);
return v_res_4557_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19(lean_object* v_id_4558_, uint8_t v_danglingDot_4559_, lean_object* v_as_4560_, size_t v_sz_4561_, size_t v_i_4562_, lean_object* v_b_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_){
_start:
{
lean_object* v___x_4572_; 
v___x_4572_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(v_id_4558_, v_danglingDot_4559_, v_as_4560_, v_sz_4561_, v_i_4562_, v_b_4563_, v___y_4564_, v___y_4565_);
return v___x_4572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___boxed(lean_object* v_id_4573_, lean_object* v_danglingDot_4574_, lean_object* v_as_4575_, lean_object* v_sz_4576_, lean_object* v_i_4577_, lean_object* v_b_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_){
_start:
{
uint8_t v_danglingDot_boxed_4587_; size_t v_sz_boxed_4588_; size_t v_i_boxed_4589_; lean_object* v_res_4590_; 
v_danglingDot_boxed_4587_ = lean_unbox(v_danglingDot_4574_);
v_sz_boxed_4588_ = lean_unbox_usize(v_sz_4576_);
lean_dec(v_sz_4576_);
v_i_boxed_4589_ = lean_unbox_usize(v_i_4577_);
lean_dec(v_i_4577_);
v_res_4590_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19(v_id_4573_, v_danglingDot_boxed_4587_, v_as_4575_, v_sz_boxed_4588_, v_i_boxed_4589_, v_b_4578_, v___y_4579_, v___y_4580_, v___y_4581_, v___y_4582_, v___y_4583_, v___y_4584_, v___y_4585_);
lean_dec(v___y_4585_);
lean_dec_ref(v___y_4584_);
lean_dec(v___y_4583_);
lean_dec_ref(v___y_4582_);
lean_dec_ref(v___y_4581_);
lean_dec(v___y_4580_);
lean_dec_ref(v___y_4579_);
lean_dec_ref(v_as_4575_);
lean_dec(v_id_4573_);
return v_res_4590_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg(lean_object* v_map_4591_, lean_object* v_f_4592_, lean_object* v_init_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_, lean_object* v___y_4597_, lean_object* v___y_4598_, lean_object* v___y_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_){
_start:
{
lean_object* v___x_4603_; 
v___x_4603_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_4592_, v_map_4591_, v_init_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_, v___y_4599_, v___y_4600_, v___y_4601_);
return v___x_4603_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg___boxed(lean_object* v_map_4604_, lean_object* v_f_4605_, lean_object* v_init_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_, lean_object* v___y_4615_){
_start:
{
lean_object* v_res_4616_; 
v_res_4616_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg(v_map_4604_, v_f_4605_, v_init_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_, v___y_4613_, v___y_4614_);
lean_dec(v___y_4614_);
lean_dec_ref(v___y_4613_);
lean_dec(v___y_4612_);
lean_dec_ref(v___y_4611_);
lean_dec_ref(v___y_4610_);
lean_dec(v___y_4609_);
lean_dec_ref(v___y_4608_);
return v_res_4616_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9(lean_object* v_00_u03c3_4617_, lean_object* v_00_u03b2_4618_, lean_object* v_map_4619_, lean_object* v_f_4620_, lean_object* v_init_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_, lean_object* v___y_4628_, lean_object* v___y_4629_){
_start:
{
lean_object* v___x_4631_; 
v___x_4631_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_4620_, v_map_4619_, v_init_4621_, v___y_4622_, v___y_4623_, v___y_4624_, v___y_4625_, v___y_4626_, v___y_4627_, v___y_4628_, v___y_4629_);
return v___x_4631_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___boxed(lean_object* v_00_u03c3_4632_, lean_object* v_00_u03b2_4633_, lean_object* v_map_4634_, lean_object* v_f_4635_, lean_object* v_init_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_){
_start:
{
lean_object* v_res_4646_; 
v_res_4646_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9(v_00_u03c3_4632_, v_00_u03b2_4633_, v_map_4634_, v_f_4635_, v_init_4636_, v___y_4637_, v___y_4638_, v___y_4639_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_);
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4643_);
lean_dec(v___y_4642_);
lean_dec_ref(v___y_4641_);
lean_dec_ref(v___y_4640_);
lean_dec(v___y_4639_);
lean_dec_ref(v___y_4638_);
return v_res_4646_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14(lean_object* v_00_u03c3_4647_, lean_object* v_00_u03b1_4648_, lean_object* v_00_u03b2_4649_, lean_object* v_f_4650_, lean_object* v_x_4651_, lean_object* v_x_4652_, lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_){
_start:
{
lean_object* v___x_4661_; 
v___x_4661_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_4650_, v_x_4651_, v_x_4652_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_);
return v___x_4661_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___boxed(lean_object* v_00_u03c3_4662_, lean_object* v_00_u03b1_4663_, lean_object* v_00_u03b2_4664_, lean_object* v_f_4665_, lean_object* v_x_4666_, lean_object* v_x_4667_, lean_object* v___y_4668_, lean_object* v___y_4669_, lean_object* v___y_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_){
_start:
{
lean_object* v_res_4676_; 
v_res_4676_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14(v_00_u03c3_4662_, v_00_u03b1_4663_, v_00_u03b2_4664_, v_f_4665_, v_x_4666_, v_x_4667_, v___y_4668_, v___y_4669_, v___y_4670_, v___y_4671_, v___y_4672_, v___y_4673_, v___y_4674_);
lean_dec(v___y_4674_);
lean_dec_ref(v___y_4673_);
lean_dec(v___y_4672_);
lean_dec_ref(v___y_4671_);
lean_dec_ref(v___y_4670_);
lean_dec(v___y_4669_);
lean_dec_ref(v___y_4668_);
return v_res_4676_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20(lean_object* v_id_4677_, uint8_t v_danglingDot_4678_, lean_object* v_as_4679_, size_t v_sz_4680_, size_t v_i_4681_, lean_object* v_b_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_){
_start:
{
lean_object* v___x_4691_; 
v___x_4691_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(v_id_4677_, v_danglingDot_4678_, v_as_4679_, v_sz_4680_, v_i_4681_, v_b_4682_, v___y_4683_, v___y_4684_);
return v___x_4691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___boxed(lean_object* v_id_4692_, lean_object* v_danglingDot_4693_, lean_object* v_as_4694_, lean_object* v_sz_4695_, lean_object* v_i_4696_, lean_object* v_b_4697_, lean_object* v___y_4698_, lean_object* v___y_4699_, lean_object* v___y_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_){
_start:
{
uint8_t v_danglingDot_boxed_4706_; size_t v_sz_boxed_4707_; size_t v_i_boxed_4708_; lean_object* v_res_4709_; 
v_danglingDot_boxed_4706_ = lean_unbox(v_danglingDot_4693_);
v_sz_boxed_4707_ = lean_unbox_usize(v_sz_4695_);
lean_dec(v_sz_4695_);
v_i_boxed_4708_ = lean_unbox_usize(v_i_4696_);
lean_dec(v_i_4696_);
v_res_4709_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20(v_id_4692_, v_danglingDot_boxed_4706_, v_as_4694_, v_sz_boxed_4707_, v_i_boxed_4708_, v_b_4697_, v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_);
lean_dec(v___y_4704_);
lean_dec_ref(v___y_4703_);
lean_dec(v___y_4702_);
lean_dec_ref(v___y_4701_);
lean_dec_ref(v___y_4700_);
lean_dec(v___y_4699_);
lean_dec_ref(v___y_4698_);
lean_dec_ref(v_as_4694_);
lean_dec(v_id_4692_);
return v_res_4709_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16(lean_object* v_00_u03c3_4710_, lean_object* v_00_u03b1_4711_, lean_object* v_00_u03b2_4712_, lean_object* v_f_4713_, lean_object* v_x_4714_, lean_object* v_x_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_, lean_object* v___y_4721_, lean_object* v___y_4722_, lean_object* v___y_4723_){
_start:
{
lean_object* v___x_4725_; 
v___x_4725_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_4713_, v_x_4714_, v_x_4715_, v___y_4716_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_, v___y_4721_, v___y_4722_, v___y_4723_);
return v___x_4725_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___boxed(lean_object* v_00_u03c3_4726_, lean_object* v_00_u03b1_4727_, lean_object* v_00_u03b2_4728_, lean_object* v_f_4729_, lean_object* v_x_4730_, lean_object* v_x_4731_, lean_object* v___y_4732_, lean_object* v___y_4733_, lean_object* v___y_4734_, lean_object* v___y_4735_, lean_object* v___y_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_){
_start:
{
lean_object* v_res_4741_; 
v_res_4741_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16(v_00_u03c3_4726_, v_00_u03b1_4727_, v_00_u03b2_4728_, v_f_4729_, v_x_4730_, v_x_4731_, v___y_4732_, v___y_4733_, v___y_4734_, v___y_4735_, v___y_4736_, v___y_4737_, v___y_4738_, v___y_4739_);
lean_dec(v___y_4739_);
lean_dec_ref(v___y_4738_);
lean_dec(v___y_4737_);
lean_dec_ref(v___y_4736_);
lean_dec_ref(v___y_4735_);
lean_dec(v___y_4734_);
lean_dec_ref(v___y_4733_);
return v_res_4741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20(lean_object* v_00_u03b1_4742_, lean_object* v_00_u03b2_4743_, lean_object* v_00_u03c3_4744_, lean_object* v_f_4745_, lean_object* v_as_4746_, size_t v_i_4747_, size_t v_stop_4748_, lean_object* v_b_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_){
_start:
{
lean_object* v___x_4758_; 
v___x_4758_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(v_f_4745_, v_as_4746_, v_i_4747_, v_stop_4748_, v_b_4749_, v___y_4750_, v___y_4751_, v___y_4752_, v___y_4753_, v___y_4754_, v___y_4755_, v___y_4756_);
return v___x_4758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___boxed(lean_object* v_00_u03b1_4759_, lean_object* v_00_u03b2_4760_, lean_object* v_00_u03c3_4761_, lean_object* v_f_4762_, lean_object* v_as_4763_, lean_object* v_i_4764_, lean_object* v_stop_4765_, lean_object* v_b_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_){
_start:
{
size_t v_i_boxed_4775_; size_t v_stop_boxed_4776_; lean_object* v_res_4777_; 
v_i_boxed_4775_ = lean_unbox_usize(v_i_4764_);
lean_dec(v_i_4764_);
v_stop_boxed_4776_ = lean_unbox_usize(v_stop_4765_);
lean_dec(v_stop_4765_);
v_res_4777_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20(v_00_u03b1_4759_, v_00_u03b2_4760_, v_00_u03c3_4761_, v_f_4762_, v_as_4763_, v_i_boxed_4775_, v_stop_boxed_4776_, v_b_4766_, v___y_4767_, v___y_4768_, v___y_4769_, v___y_4770_, v___y_4771_, v___y_4772_, v___y_4773_);
lean_dec(v___y_4773_);
lean_dec_ref(v___y_4772_);
lean_dec(v___y_4771_);
lean_dec_ref(v___y_4770_);
lean_dec_ref(v___y_4769_);
lean_dec(v___y_4768_);
lean_dec_ref(v___y_4767_);
lean_dec_ref(v_as_4763_);
return v_res_4777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21(lean_object* v_00_u03c3_4778_, lean_object* v_00_u03b1_4779_, lean_object* v_00_u03b2_4780_, lean_object* v_f_4781_, lean_object* v_keys_4782_, lean_object* v_vals_4783_, lean_object* v_heq_4784_, lean_object* v_i_4785_, lean_object* v_acc_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_){
_start:
{
lean_object* v___x_4795_; 
v___x_4795_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(v_f_4781_, v_keys_4782_, v_vals_4783_, v_i_4785_, v_acc_4786_, v___y_4787_, v___y_4788_, v___y_4789_, v___y_4790_, v___y_4791_, v___y_4792_, v___y_4793_);
return v___x_4795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___boxed(lean_object** _args){
lean_object* v_00_u03c3_4796_ = _args[0];
lean_object* v_00_u03b1_4797_ = _args[1];
lean_object* v_00_u03b2_4798_ = _args[2];
lean_object* v_f_4799_ = _args[3];
lean_object* v_keys_4800_ = _args[4];
lean_object* v_vals_4801_ = _args[5];
lean_object* v_heq_4802_ = _args[6];
lean_object* v_i_4803_ = _args[7];
lean_object* v_acc_4804_ = _args[8];
lean_object* v___y_4805_ = _args[9];
lean_object* v___y_4806_ = _args[10];
lean_object* v___y_4807_ = _args[11];
lean_object* v___y_4808_ = _args[12];
lean_object* v___y_4809_ = _args[13];
lean_object* v___y_4810_ = _args[14];
lean_object* v___y_4811_ = _args[15];
lean_object* v___y_4812_ = _args[16];
_start:
{
lean_object* v_res_4813_; 
v_res_4813_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21(v_00_u03c3_4796_, v_00_u03b1_4797_, v_00_u03b2_4798_, v_f_4799_, v_keys_4800_, v_vals_4801_, v_heq_4802_, v_i_4803_, v_acc_4804_, v___y_4805_, v___y_4806_, v___y_4807_, v___y_4808_, v___y_4809_, v___y_4810_, v___y_4811_);
lean_dec(v___y_4811_);
lean_dec_ref(v___y_4810_);
lean_dec(v___y_4809_);
lean_dec_ref(v___y_4808_);
lean_dec_ref(v___y_4807_);
lean_dec(v___y_4806_);
lean_dec_ref(v___y_4805_);
lean_dec_ref(v_vals_4801_);
lean_dec_ref(v_keys_4800_);
return v_res_4813_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22(lean_object* v_00_u03b1_4814_, lean_object* v_00_u03b2_4815_, lean_object* v_00_u03c3_4816_, lean_object* v_f_4817_, lean_object* v_as_4818_, size_t v_i_4819_, size_t v_stop_4820_, lean_object* v_b_4821_, lean_object* v___y_4822_, lean_object* v___y_4823_, lean_object* v___y_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_){
_start:
{
lean_object* v___x_4831_; 
v___x_4831_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(v_f_4817_, v_as_4818_, v_i_4819_, v_stop_4820_, v_b_4821_, v___y_4822_, v___y_4823_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_, v___y_4828_, v___y_4829_);
return v___x_4831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___boxed(lean_object** _args){
lean_object* v_00_u03b1_4832_ = _args[0];
lean_object* v_00_u03b2_4833_ = _args[1];
lean_object* v_00_u03c3_4834_ = _args[2];
lean_object* v_f_4835_ = _args[3];
lean_object* v_as_4836_ = _args[4];
lean_object* v_i_4837_ = _args[5];
lean_object* v_stop_4838_ = _args[6];
lean_object* v_b_4839_ = _args[7];
lean_object* v___y_4840_ = _args[8];
lean_object* v___y_4841_ = _args[9];
lean_object* v___y_4842_ = _args[10];
lean_object* v___y_4843_ = _args[11];
lean_object* v___y_4844_ = _args[12];
lean_object* v___y_4845_ = _args[13];
lean_object* v___y_4846_ = _args[14];
lean_object* v___y_4847_ = _args[15];
lean_object* v___y_4848_ = _args[16];
_start:
{
size_t v_i_boxed_4849_; size_t v_stop_boxed_4850_; lean_object* v_res_4851_; 
v_i_boxed_4849_ = lean_unbox_usize(v_i_4837_);
lean_dec(v_i_4837_);
v_stop_boxed_4850_ = lean_unbox_usize(v_stop_4838_);
lean_dec(v_stop_4838_);
v_res_4851_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22(v_00_u03b1_4832_, v_00_u03b2_4833_, v_00_u03c3_4834_, v_f_4835_, v_as_4836_, v_i_boxed_4849_, v_stop_boxed_4850_, v_b_4839_, v___y_4840_, v___y_4841_, v___y_4842_, v___y_4843_, v___y_4844_, v___y_4845_, v___y_4846_, v___y_4847_);
lean_dec(v___y_4847_);
lean_dec_ref(v___y_4846_);
lean_dec(v___y_4845_);
lean_dec_ref(v___y_4844_);
lean_dec_ref(v___y_4843_);
lean_dec(v___y_4842_);
lean_dec_ref(v___y_4841_);
lean_dec_ref(v_as_4836_);
return v_res_4851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23(lean_object* v_00_u03c3_4852_, lean_object* v_00_u03b1_4853_, lean_object* v_00_u03b2_4854_, lean_object* v_f_4855_, lean_object* v_keys_4856_, lean_object* v_vals_4857_, lean_object* v_heq_4858_, lean_object* v_i_4859_, lean_object* v_acc_4860_, lean_object* v___y_4861_, lean_object* v___y_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_){
_start:
{
lean_object* v___x_4870_; 
v___x_4870_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(v_f_4855_, v_keys_4856_, v_vals_4857_, v_i_4859_, v_acc_4860_, v___y_4861_, v___y_4862_, v___y_4863_, v___y_4864_, v___y_4865_, v___y_4866_, v___y_4867_, v___y_4868_);
return v___x_4870_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___boxed(lean_object** _args){
lean_object* v_00_u03c3_4871_ = _args[0];
lean_object* v_00_u03b1_4872_ = _args[1];
lean_object* v_00_u03b2_4873_ = _args[2];
lean_object* v_f_4874_ = _args[3];
lean_object* v_keys_4875_ = _args[4];
lean_object* v_vals_4876_ = _args[5];
lean_object* v_heq_4877_ = _args[6];
lean_object* v_i_4878_ = _args[7];
lean_object* v_acc_4879_ = _args[8];
lean_object* v___y_4880_ = _args[9];
lean_object* v___y_4881_ = _args[10];
lean_object* v___y_4882_ = _args[11];
lean_object* v___y_4883_ = _args[12];
lean_object* v___y_4884_ = _args[13];
lean_object* v___y_4885_ = _args[14];
lean_object* v___y_4886_ = _args[15];
lean_object* v___y_4887_ = _args[16];
lean_object* v___y_4888_ = _args[17];
_start:
{
lean_object* v_res_4889_; 
v_res_4889_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23(v_00_u03c3_4871_, v_00_u03b1_4872_, v_00_u03b2_4873_, v_f_4874_, v_keys_4875_, v_vals_4876_, v_heq_4877_, v_i_4878_, v_acc_4879_, v___y_4880_, v___y_4881_, v___y_4882_, v___y_4883_, v___y_4884_, v___y_4885_, v___y_4886_, v___y_4887_);
lean_dec(v___y_4887_);
lean_dec_ref(v___y_4886_);
lean_dec(v___y_4885_);
lean_dec_ref(v___y_4884_);
lean_dec_ref(v___y_4883_);
lean_dec(v___y_4882_);
lean_dec_ref(v___y_4881_);
lean_dec_ref(v_vals_4876_);
lean_dec_ref(v_keys_4875_);
return v_res_4889_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_idCompletion(lean_object* v_uri_4890_, lean_object* v_pos_4891_, lean_object* v_completionInfoPos_4892_, lean_object* v_ctx_4893_, lean_object* v_lctx_4894_, lean_object* v_stx_4895_, lean_object* v_id_4896_, lean_object* v_hoverInfo_4897_, uint8_t v_danglingDot_4898_, lean_object* v_a_4899_){
_start:
{
lean_object* v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; 
v___x_4901_ = lean_box(v_danglingDot_4898_);
lean_inc_ref(v_ctx_4893_);
v___x_4902_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___boxed), 13, 5);
lean_closure_set(v___x_4902_, 0, v_ctx_4893_);
lean_closure_set(v___x_4902_, 1, v_stx_4895_);
lean_closure_set(v___x_4902_, 2, v_id_4896_);
lean_closure_set(v___x_4902_, 3, v_hoverInfo_4897_);
lean_closure_set(v___x_4902_, 4, v___x_4901_);
v___x_4903_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_4890_, v_pos_4891_, v_completionInfoPos_4892_, v_ctx_4893_, v_lctx_4894_, v___x_4902_, v_a_4899_);
return v___x_4903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_idCompletion___boxed(lean_object* v_uri_4904_, lean_object* v_pos_4905_, lean_object* v_completionInfoPos_4906_, lean_object* v_ctx_4907_, lean_object* v_lctx_4908_, lean_object* v_stx_4909_, lean_object* v_id_4910_, lean_object* v_hoverInfo_4911_, lean_object* v_danglingDot_4912_, lean_object* v_a_4913_, lean_object* v_a_4914_){
_start:
{
uint8_t v_danglingDot_boxed_4915_; lean_object* v_res_4916_; 
v_danglingDot_boxed_4915_ = lean_unbox(v_danglingDot_4912_);
v_res_4916_ = l_Lean_Server_Completion_idCompletion(v_uri_4904_, v_pos_4905_, v_completionInfoPos_4906_, v_ctx_4907_, v_lctx_4908_, v_stx_4909_, v_id_4910_, v_hoverInfo_4911_, v_danglingDot_boxed_4915_, v_a_4913_);
lean_dec_ref(v_a_4913_);
return v_res_4916_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(lean_object* v_e_4917_, lean_object* v___y_4918_){
_start:
{
uint8_t v___x_4920_; 
v___x_4920_ = l_Lean_Expr_hasMVar(v_e_4917_);
if (v___x_4920_ == 0)
{
lean_object* v___x_4921_; lean_object* v___x_4922_; 
v___x_4921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4921_, 0, v_e_4917_);
v___x_4922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4922_, 0, v___x_4921_);
return v___x_4922_;
}
else
{
lean_object* v___x_4923_; lean_object* v_mctx_4924_; lean_object* v___x_4925_; lean_object* v_fst_4926_; lean_object* v_snd_4927_; lean_object* v___x_4928_; lean_object* v_cache_4929_; lean_object* v_zetaDeltaFVarIds_4930_; lean_object* v_postponed_4931_; lean_object* v_diag_4932_; lean_object* v___x_4934_; uint8_t v_isShared_4935_; uint8_t v_isSharedCheck_4942_; 
v___x_4923_ = lean_st_ref_get(v___y_4918_);
v_mctx_4924_ = lean_ctor_get(v___x_4923_, 0);
lean_inc_ref(v_mctx_4924_);
lean_dec(v___x_4923_);
v___x_4925_ = l_Lean_instantiateMVarsCore(v_mctx_4924_, v_e_4917_);
v_fst_4926_ = lean_ctor_get(v___x_4925_, 0);
lean_inc(v_fst_4926_);
v_snd_4927_ = lean_ctor_get(v___x_4925_, 1);
lean_inc(v_snd_4927_);
lean_dec_ref(v___x_4925_);
v___x_4928_ = lean_st_ref_take(v___y_4918_);
v_cache_4929_ = lean_ctor_get(v___x_4928_, 1);
v_zetaDeltaFVarIds_4930_ = lean_ctor_get(v___x_4928_, 2);
v_postponed_4931_ = lean_ctor_get(v___x_4928_, 3);
v_diag_4932_ = lean_ctor_get(v___x_4928_, 4);
v_isSharedCheck_4942_ = !lean_is_exclusive(v___x_4928_);
if (v_isSharedCheck_4942_ == 0)
{
lean_object* v_unused_4943_; 
v_unused_4943_ = lean_ctor_get(v___x_4928_, 0);
lean_dec(v_unused_4943_);
v___x_4934_ = v___x_4928_;
v_isShared_4935_ = v_isSharedCheck_4942_;
goto v_resetjp_4933_;
}
else
{
lean_inc(v_diag_4932_);
lean_inc(v_postponed_4931_);
lean_inc(v_zetaDeltaFVarIds_4930_);
lean_inc(v_cache_4929_);
lean_dec(v___x_4928_);
v___x_4934_ = lean_box(0);
v_isShared_4935_ = v_isSharedCheck_4942_;
goto v_resetjp_4933_;
}
v_resetjp_4933_:
{
lean_object* v___x_4937_; 
if (v_isShared_4935_ == 0)
{
lean_ctor_set(v___x_4934_, 0, v_snd_4927_);
v___x_4937_ = v___x_4934_;
goto v_reusejp_4936_;
}
else
{
lean_object* v_reuseFailAlloc_4941_; 
v_reuseFailAlloc_4941_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4941_, 0, v_snd_4927_);
lean_ctor_set(v_reuseFailAlloc_4941_, 1, v_cache_4929_);
lean_ctor_set(v_reuseFailAlloc_4941_, 2, v_zetaDeltaFVarIds_4930_);
lean_ctor_set(v_reuseFailAlloc_4941_, 3, v_postponed_4931_);
lean_ctor_set(v_reuseFailAlloc_4941_, 4, v_diag_4932_);
v___x_4937_ = v_reuseFailAlloc_4941_;
goto v_reusejp_4936_;
}
v_reusejp_4936_:
{
lean_object* v___x_4938_; lean_object* v___x_4939_; lean_object* v___x_4940_; 
v___x_4938_ = lean_st_ref_put(v___y_4918_, v___x_4937_);
v___x_4939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4939_, 0, v_fst_4926_);
v___x_4940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4940_, 0, v___x_4939_);
return v___x_4940_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg___boxed(lean_object* v_e_4944_, lean_object* v___y_4945_, lean_object* v___y_4946_){
_start:
{
lean_object* v_res_4947_; 
v_res_4947_ = l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(v_e_4944_, v___y_4945_);
lean_dec(v___y_4945_);
return v_res_4947_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0(lean_object* v_e_4948_, lean_object* v___y_4949_, lean_object* v___y_4950_, lean_object* v___y_4951_, lean_object* v___y_4952_, lean_object* v___y_4953_, lean_object* v___y_4954_, lean_object* v___y_4955_){
_start:
{
lean_object* v___x_4957_; 
v___x_4957_ = l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(v_e_4948_, v___y_4953_);
return v___x_4957_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___boxed(lean_object* v_e_4958_, lean_object* v___y_4959_, lean_object* v___y_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_, lean_object* v___y_4965_, lean_object* v___y_4966_){
_start:
{
lean_object* v_res_4967_; 
v_res_4967_ = l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0(v_e_4958_, v___y_4959_, v___y_4960_, v___y_4961_, v___y_4962_, v___y_4963_, v___y_4964_, v___y_4965_);
lean_dec(v___y_4965_);
lean_dec_ref(v___y_4964_);
lean_dec(v___y_4963_);
lean_dec_ref(v___y_4962_);
lean_dec_ref(v___y_4961_);
lean_dec(v___y_4960_);
lean_dec_ref(v___y_4959_);
return v_res_4967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__0(lean_object* v_a_4968_, lean_object* v_declName_4969_, lean_object* v_decl_4970_, lean_object* v___y_4971_, lean_object* v___y_4972_, lean_object* v___y_4973_, lean_object* v___y_4974_, lean_object* v___y_4975_, lean_object* v___y_4976_, lean_object* v___y_4977_){
_start:
{
lean_object* v_unnormedTypeName_4979_; uint8_t v___x_4980_; 
v_unnormedTypeName_4979_ = l_Lean_Name_getPrefix(v_declName_4969_);
v___x_4980_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_unnormedTypeName_4979_, v_a_4968_);
if (v___x_4980_ == 0)
{
lean_object* v___x_4981_; lean_object* v___x_4982_; 
lean_dec_ref(v_decl_4970_);
lean_dec(v_declName_4969_);
v___x_4981_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_4982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4982_, 0, v___x_4981_);
return v___x_4982_;
}
else
{
lean_object* v___x_4983_; lean_object* v_a_4984_; lean_object* v___x_4986_; uint8_t v_isShared_4987_; uint8_t v_isSharedCheck_5049_; 
v___x_4983_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_4969_, v___y_4977_);
v_a_4984_ = lean_ctor_get(v___x_4983_, 0);
v_isSharedCheck_5049_ = !lean_is_exclusive(v___x_4983_);
if (v_isSharedCheck_5049_ == 0)
{
v___x_4986_ = v___x_4983_;
v_isShared_4987_ = v_isSharedCheck_5049_;
goto v_resetjp_4985_;
}
else
{
lean_inc(v_a_4984_);
lean_dec(v___x_4983_);
v___x_4986_ = lean_box(0);
v_isShared_4987_ = v_isSharedCheck_5049_;
goto v_resetjp_4985_;
}
v_resetjp_4985_:
{
if (lean_obj_tag(v_a_4984_) == 0)
{
lean_object* v___x_4988_; lean_object* v___x_4990_; 
lean_dec_ref(v_decl_4970_);
v___x_4988_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_4987_ == 0)
{
lean_ctor_set(v___x_4986_, 0, v___x_4988_);
v___x_4990_ = v___x_4986_;
goto v_reusejp_4989_;
}
else
{
lean_object* v_reuseFailAlloc_4991_; 
v_reuseFailAlloc_4991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4991_, 0, v___x_4988_);
v___x_4990_ = v_reuseFailAlloc_4991_;
goto v_reusejp_4989_;
}
v_reusejp_4989_:
{
return v___x_4990_;
}
}
else
{
lean_object* v_val_4992_; lean_object* v___x_4994_; uint8_t v_isShared_4995_; uint8_t v_isSharedCheck_5048_; 
lean_del_object(v___x_4986_);
v_val_4992_ = lean_ctor_get(v_a_4984_, 0);
v_isSharedCheck_5048_ = !lean_is_exclusive(v_a_4984_);
if (v_isSharedCheck_5048_ == 0)
{
v___x_4994_ = v_a_4984_;
v_isShared_4995_ = v_isSharedCheck_5048_;
goto v_resetjp_4993_;
}
else
{
lean_inc(v_val_4992_);
lean_dec(v_a_4984_);
v___x_4994_ = lean_box(0);
v_isShared_4995_ = v_isSharedCheck_5048_;
goto v_resetjp_4993_;
}
v_resetjp_4993_:
{
lean_object* v_info_4996_; lean_object* v_kind_4997_; lean_object* v_tags_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; 
v_info_4996_ = lean_ctor_get(v_decl_4970_, 0);
lean_inc_ref(v_info_4996_);
v_kind_4997_ = lean_ctor_get(v_decl_4970_, 1);
lean_inc_ref(v_kind_4997_);
v_tags_4998_ = lean_ctor_get(v_decl_4970_, 2);
lean_inc_ref(v_tags_4998_);
lean_dec_ref(v_decl_4970_);
v___x_4999_ = l_Lean_Name_getPrefix(v_val_4992_);
lean_dec(v_val_4992_);
v___x_5000_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod(v___x_4999_, v_info_4996_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_);
if (lean_obj_tag(v___x_5000_) == 0)
{
lean_object* v_a_5001_; lean_object* v___x_5003_; uint8_t v_isShared_5004_; uint8_t v_isSharedCheck_5039_; 
v_a_5001_ = lean_ctor_get(v___x_5000_, 0);
v_isSharedCheck_5039_ = !lean_is_exclusive(v___x_5000_);
if (v_isSharedCheck_5039_ == 0)
{
v___x_5003_ = v___x_5000_;
v_isShared_5004_ = v_isSharedCheck_5039_;
goto v_resetjp_5002_;
}
else
{
lean_inc(v_a_5001_);
lean_dec(v___x_5000_);
v___x_5003_ = lean_box(0);
v_isShared_5004_ = v_isSharedCheck_5039_;
goto v_resetjp_5002_;
}
v_resetjp_5002_:
{
uint8_t v___x_5005_; 
v___x_5005_ = lean_unbox(v_a_5001_);
lean_dec(v_a_5001_);
if (v___x_5005_ == 0)
{
lean_object* v___x_5006_; lean_object* v___x_5008_; 
lean_dec_ref(v_tags_4998_);
lean_dec_ref(v_kind_4997_);
lean_dec_ref(v_info_4996_);
lean_del_object(v___x_4994_);
v___x_5006_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_5004_ == 0)
{
lean_ctor_set(v___x_5003_, 0, v___x_5006_);
v___x_5008_ = v___x_5003_;
goto v_reusejp_5007_;
}
else
{
lean_object* v_reuseFailAlloc_5009_; 
v_reuseFailAlloc_5009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5009_, 0, v___x_5006_);
v___x_5008_ = v_reuseFailAlloc_5009_;
goto v_reusejp_5007_;
}
v_reusejp_5007_:
{
return v___x_5008_;
}
}
else
{
lean_object* v___x_5010_; 
lean_del_object(v___x_5003_);
lean_inc(v___y_4977_);
lean_inc_ref(v___y_4976_);
lean_inc(v___y_4975_);
lean_inc_ref(v___y_4974_);
v___x_5010_ = lean_apply_5(v_kind_4997_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, lean_box(0));
if (lean_obj_tag(v___x_5010_) == 0)
{
lean_object* v_a_5011_; lean_object* v___x_5012_; 
v_a_5011_ = lean_ctor_get(v___x_5010_, 0);
lean_inc(v_a_5011_);
lean_dec_ref_known(v___x_5010_, 1);
lean_inc(v___y_4977_);
lean_inc_ref(v___y_4976_);
lean_inc(v___y_4975_);
lean_inc_ref(v___y_4974_);
v___x_5012_ = lean_apply_5(v_tags_4998_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, lean_box(0));
if (lean_obj_tag(v___x_5012_) == 0)
{
lean_object* v_a_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5019_; 
v_a_5013_ = lean_ctor_get(v___x_5012_, 0);
lean_inc(v_a_5013_);
lean_dec_ref_known(v___x_5012_, 1);
v___x_5014_ = l_Lean_ConstantInfo_name(v_info_4996_);
lean_dec_ref(v_info_4996_);
v___x_5015_ = l_Lean_Name_getString_x21(v___x_5014_);
v___x_5016_ = lean_box(0);
v___x_5017_ = l_Lean_Name_str___override(v___x_5016_, v___x_5015_);
if (v_isShared_4995_ == 0)
{
lean_ctor_set_tag(v___x_4994_, 0);
lean_ctor_set(v___x_4994_, 0, v___x_5014_);
v___x_5019_ = v___x_4994_;
goto v_reusejp_5018_;
}
else
{
lean_object* v_reuseFailAlloc_5022_; 
v_reuseFailAlloc_5022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5022_, 0, v___x_5014_);
v___x_5019_ = v_reuseFailAlloc_5022_;
goto v_reusejp_5018_;
}
v_reusejp_5018_:
{
uint8_t v___x_5020_; lean_object* v___x_5021_; 
v___x_5020_ = lean_unbox(v_a_5011_);
lean_dec(v_a_5011_);
v___x_5021_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_5017_, v___x_5019_, v___x_5020_, v_a_5013_, v___y_4971_, v___y_4972_);
return v___x_5021_;
}
}
else
{
lean_object* v_a_5023_; lean_object* v___x_5025_; uint8_t v_isShared_5026_; uint8_t v_isSharedCheck_5030_; 
lean_dec(v_a_5011_);
lean_dec_ref(v_info_4996_);
lean_del_object(v___x_4994_);
v_a_5023_ = lean_ctor_get(v___x_5012_, 0);
v_isSharedCheck_5030_ = !lean_is_exclusive(v___x_5012_);
if (v_isSharedCheck_5030_ == 0)
{
v___x_5025_ = v___x_5012_;
v_isShared_5026_ = v_isSharedCheck_5030_;
goto v_resetjp_5024_;
}
else
{
lean_inc(v_a_5023_);
lean_dec(v___x_5012_);
v___x_5025_ = lean_box(0);
v_isShared_5026_ = v_isSharedCheck_5030_;
goto v_resetjp_5024_;
}
v_resetjp_5024_:
{
lean_object* v___x_5028_; 
if (v_isShared_5026_ == 0)
{
v___x_5028_ = v___x_5025_;
goto v_reusejp_5027_;
}
else
{
lean_object* v_reuseFailAlloc_5029_; 
v_reuseFailAlloc_5029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5029_, 0, v_a_5023_);
v___x_5028_ = v_reuseFailAlloc_5029_;
goto v_reusejp_5027_;
}
v_reusejp_5027_:
{
return v___x_5028_;
}
}
}
}
else
{
lean_object* v_a_5031_; lean_object* v___x_5033_; uint8_t v_isShared_5034_; uint8_t v_isSharedCheck_5038_; 
lean_dec_ref(v_tags_4998_);
lean_dec_ref(v_info_4996_);
lean_del_object(v___x_4994_);
v_a_5031_ = lean_ctor_get(v___x_5010_, 0);
v_isSharedCheck_5038_ = !lean_is_exclusive(v___x_5010_);
if (v_isSharedCheck_5038_ == 0)
{
v___x_5033_ = v___x_5010_;
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
else
{
lean_inc(v_a_5031_);
lean_dec(v___x_5010_);
v___x_5033_ = lean_box(0);
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
v_resetjp_5032_:
{
lean_object* v___x_5036_; 
if (v_isShared_5034_ == 0)
{
v___x_5036_ = v___x_5033_;
goto v_reusejp_5035_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_a_5031_);
v___x_5036_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5035_;
}
v_reusejp_5035_:
{
return v___x_5036_;
}
}
}
}
}
}
else
{
lean_object* v_a_5040_; lean_object* v___x_5042_; uint8_t v_isShared_5043_; uint8_t v_isSharedCheck_5047_; 
lean_dec_ref(v_tags_4998_);
lean_dec_ref(v_kind_4997_);
lean_dec_ref(v_info_4996_);
lean_del_object(v___x_4994_);
v_a_5040_ = lean_ctor_get(v___x_5000_, 0);
v_isSharedCheck_5047_ = !lean_is_exclusive(v___x_5000_);
if (v_isSharedCheck_5047_ == 0)
{
v___x_5042_ = v___x_5000_;
v_isShared_5043_ = v_isSharedCheck_5047_;
goto v_resetjp_5041_;
}
else
{
lean_inc(v_a_5040_);
lean_dec(v___x_5000_);
v___x_5042_ = lean_box(0);
v_isShared_5043_ = v_isSharedCheck_5047_;
goto v_resetjp_5041_;
}
v_resetjp_5041_:
{
lean_object* v___x_5045_; 
if (v_isShared_5043_ == 0)
{
v___x_5045_ = v___x_5042_;
goto v_reusejp_5044_;
}
else
{
lean_object* v_reuseFailAlloc_5046_; 
v_reuseFailAlloc_5046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5046_, 0, v_a_5040_);
v___x_5045_ = v_reuseFailAlloc_5046_;
goto v_reusejp_5044_;
}
v_reusejp_5044_:
{
return v___x_5045_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__0___boxed(lean_object* v_a_5050_, lean_object* v_declName_5051_, lean_object* v_decl_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_, lean_object* v___y_5055_, lean_object* v___y_5056_, lean_object* v___y_5057_, lean_object* v___y_5058_, lean_object* v___y_5059_, lean_object* v___y_5060_){
_start:
{
lean_object* v_res_5061_; 
v_res_5061_ = l_Lean_Server_Completion_dotCompletion___lam__0(v_a_5050_, v_declName_5051_, v_decl_5052_, v___y_5053_, v___y_5054_, v___y_5055_, v___y_5056_, v___y_5057_, v___y_5058_, v___y_5059_);
lean_dec(v___y_5059_);
lean_dec_ref(v___y_5058_);
lean_dec(v___y_5057_);
lean_dec_ref(v___y_5056_);
lean_dec_ref(v___y_5055_);
lean_dec(v___y_5054_);
lean_dec_ref(v___y_5053_);
return v_res_5061_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__1(lean_object* v_expr_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_, lean_object* v___y_5065_, lean_object* v___y_5066_, lean_object* v___y_5067_, lean_object* v___y_5068_, lean_object* v___y_5069_){
_start:
{
lean_object* v_a_5075_; lean_object* v___y_5079_; lean_object* v___y_5089_; lean_object* v_a_5090_; lean_object* v___x_5093_; 
lean_inc(v___y_5069_);
lean_inc_ref(v___y_5068_);
lean_inc(v___y_5067_);
lean_inc_ref(v___y_5066_);
v___x_5093_ = lean_infer_type(v_expr_5062_, v___y_5066_, v___y_5067_, v___y_5068_, v___y_5069_);
if (lean_obj_tag(v___x_5093_) == 0)
{
lean_object* v_a_5094_; lean_object* v___x_5095_; lean_object* v_a_5096_; lean_object* v_a_5097_; lean_object* v___x_5098_; 
v_a_5094_ = lean_ctor_get(v___x_5093_, 0);
lean_inc(v_a_5094_);
lean_dec_ref_known(v___x_5093_, 1);
v___x_5095_ = l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(v_a_5094_, v___y_5067_);
v_a_5096_ = lean_ctor_get(v___x_5095_, 0);
lean_inc(v_a_5096_);
lean_dec_ref(v___x_5095_);
v_a_5097_ = lean_ctor_get(v_a_5096_, 0);
lean_inc(v_a_5097_);
lean_dec(v_a_5096_);
v___x_5098_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet(v_a_5097_, v___y_5066_, v___y_5067_, v___y_5068_, v___y_5069_);
if (lean_obj_tag(v___x_5098_) == 0)
{
lean_object* v_a_5099_; 
v_a_5099_ = lean_ctor_get(v___x_5098_, 0);
lean_inc(v_a_5099_);
lean_dec_ref_known(v___x_5098_, 1);
v_a_5075_ = v_a_5099_;
goto v___jp_5074_;
}
else
{
lean_object* v_a_5100_; lean_object* v___x_5102_; uint8_t v_isShared_5103_; uint8_t v_isSharedCheck_5107_; 
v_a_5100_ = lean_ctor_get(v___x_5098_, 0);
v_isSharedCheck_5107_ = !lean_is_exclusive(v___x_5098_);
if (v_isSharedCheck_5107_ == 0)
{
v___x_5102_ = v___x_5098_;
v_isShared_5103_ = v_isSharedCheck_5107_;
goto v_resetjp_5101_;
}
else
{
lean_inc(v_a_5100_);
lean_dec(v___x_5098_);
v___x_5102_ = lean_box(0);
v_isShared_5103_ = v_isSharedCheck_5107_;
goto v_resetjp_5101_;
}
v_resetjp_5101_:
{
lean_object* v___x_5105_; 
lean_inc(v_a_5100_);
if (v_isShared_5103_ == 0)
{
v___x_5105_ = v___x_5102_;
goto v_reusejp_5104_;
}
else
{
lean_object* v_reuseFailAlloc_5106_; 
v_reuseFailAlloc_5106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5106_, 0, v_a_5100_);
v___x_5105_ = v_reuseFailAlloc_5106_;
goto v_reusejp_5104_;
}
v_reusejp_5104_:
{
v___y_5089_ = v___x_5105_;
v_a_5090_ = v_a_5100_;
goto v___jp_5088_;
}
}
}
}
else
{
lean_object* v_a_5108_; lean_object* v___x_5110_; uint8_t v_isShared_5111_; uint8_t v_isSharedCheck_5115_; 
v_a_5108_ = lean_ctor_get(v___x_5093_, 0);
v_isSharedCheck_5115_ = !lean_is_exclusive(v___x_5093_);
if (v_isSharedCheck_5115_ == 0)
{
v___x_5110_ = v___x_5093_;
v_isShared_5111_ = v_isSharedCheck_5115_;
goto v_resetjp_5109_;
}
else
{
lean_inc(v_a_5108_);
lean_dec(v___x_5093_);
v___x_5110_ = lean_box(0);
v_isShared_5111_ = v_isSharedCheck_5115_;
goto v_resetjp_5109_;
}
v_resetjp_5109_:
{
lean_object* v___x_5113_; 
lean_inc(v_a_5108_);
if (v_isShared_5111_ == 0)
{
v___x_5113_ = v___x_5110_;
goto v_reusejp_5112_;
}
else
{
lean_object* v_reuseFailAlloc_5114_; 
v_reuseFailAlloc_5114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5114_, 0, v_a_5108_);
v___x_5113_ = v_reuseFailAlloc_5114_;
goto v_reusejp_5112_;
}
v_reusejp_5112_:
{
v___y_5089_ = v___x_5113_;
v_a_5090_ = v_a_5108_;
goto v___jp_5088_;
}
}
}
v___jp_5071_:
{
lean_object* v___x_5072_; lean_object* v___x_5073_; 
v___x_5072_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_5073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5073_, 0, v___x_5072_);
return v___x_5073_;
}
v___jp_5074_:
{
if (lean_obj_tag(v_a_5075_) == 0)
{
lean_object* v___f_5076_; lean_object* v___x_5077_; 
v___f_5076_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_dotCompletion___lam__0___boxed), 11, 1);
lean_closure_set(v___f_5076_, 0, v_a_5075_);
v___x_5077_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(v___f_5076_, v___y_5063_, v___y_5064_, v___y_5065_, v___y_5066_, v___y_5067_, v___y_5068_, v___y_5069_);
return v___x_5077_;
}
else
{
goto v___jp_5071_;
}
}
v___jp_5078_:
{
lean_object* v_a_5080_; lean_object* v___x_5082_; uint8_t v_isShared_5083_; uint8_t v_isSharedCheck_5087_; 
v_a_5080_ = lean_ctor_get(v___y_5079_, 0);
v_isSharedCheck_5087_ = !lean_is_exclusive(v___y_5079_);
if (v_isSharedCheck_5087_ == 0)
{
v___x_5082_ = v___y_5079_;
v_isShared_5083_ = v_isSharedCheck_5087_;
goto v_resetjp_5081_;
}
else
{
lean_inc(v_a_5080_);
lean_dec(v___y_5079_);
v___x_5082_ = lean_box(0);
v_isShared_5083_ = v_isSharedCheck_5087_;
goto v_resetjp_5081_;
}
v_resetjp_5081_:
{
lean_object* v___x_5085_; 
if (v_isShared_5083_ == 0)
{
v___x_5085_ = v___x_5082_;
goto v_reusejp_5084_;
}
else
{
lean_object* v_reuseFailAlloc_5086_; 
v_reuseFailAlloc_5086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5086_, 0, v_a_5080_);
v___x_5085_ = v_reuseFailAlloc_5086_;
goto v_reusejp_5084_;
}
v_reusejp_5084_:
{
return v___x_5085_;
}
}
}
v___jp_5088_:
{
uint8_t v___x_5091_; 
v___x_5091_ = l_Lean_Exception_isInterrupt(v_a_5090_);
if (v___x_5091_ == 0)
{
uint8_t v___x_5092_; 
v___x_5092_ = l_Lean_Exception_isRuntime(v_a_5090_);
if (v___x_5092_ == 0)
{
lean_dec_ref(v___y_5089_);
goto v___jp_5071_;
}
else
{
v___y_5079_ = v___y_5089_;
goto v___jp_5078_;
}
}
else
{
lean_dec_ref(v_a_5090_);
v___y_5079_ = v___y_5089_;
goto v___jp_5078_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__1___boxed(lean_object* v_expr_5116_, lean_object* v___y_5117_, lean_object* v___y_5118_, lean_object* v___y_5119_, lean_object* v___y_5120_, lean_object* v___y_5121_, lean_object* v___y_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_){
_start:
{
lean_object* v_res_5125_; 
v_res_5125_ = l_Lean_Server_Completion_dotCompletion___lam__1(v_expr_5116_, v___y_5117_, v___y_5118_, v___y_5119_, v___y_5120_, v___y_5121_, v___y_5122_, v___y_5123_);
lean_dec(v___y_5123_);
lean_dec_ref(v___y_5122_);
lean_dec(v___y_5121_);
lean_dec_ref(v___y_5120_);
lean_dec_ref(v___y_5119_);
lean_dec(v___y_5118_);
lean_dec_ref(v___y_5117_);
return v_res_5125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion(lean_object* v_uri_5126_, lean_object* v_pos_5127_, lean_object* v_completionInfoPos_5128_, lean_object* v_ctx_5129_, lean_object* v_info_5130_, lean_object* v_a_5131_){
_start:
{
lean_object* v_lctx_5133_; lean_object* v_expr_5134_; lean_object* v___f_5135_; lean_object* v___x_5136_; 
v_lctx_5133_ = lean_ctor_get(v_info_5130_, 1);
lean_inc_ref(v_lctx_5133_);
v_expr_5134_ = lean_ctor_get(v_info_5130_, 3);
lean_inc_ref(v_expr_5134_);
lean_dec_ref(v_info_5130_);
v___f_5135_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_dotCompletion___lam__1___boxed), 9, 1);
lean_closure_set(v___f_5135_, 0, v_expr_5134_);
v___x_5136_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_5126_, v_pos_5127_, v_completionInfoPos_5128_, v_ctx_5129_, v_lctx_5133_, v___f_5135_, v_a_5131_);
return v___x_5136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___boxed(lean_object* v_uri_5137_, lean_object* v_pos_5138_, lean_object* v_completionInfoPos_5139_, lean_object* v_ctx_5140_, lean_object* v_info_5141_, lean_object* v_a_5142_, lean_object* v_a_5143_){
_start:
{
lean_object* v_res_5144_; 
v_res_5144_ = l_Lean_Server_Completion_dotCompletion(v_uri_5137_, v_pos_5138_, v_completionInfoPos_5139_, v_ctx_5140_, v_info_5141_, v_a_5142_);
lean_dec_ref(v_a_5142_);
return v_res_5144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__0(lean_object* v___x_5145_, lean_object* v_id_5146_, lean_object* v_declName_5147_, lean_object* v_decl_5148_, lean_object* v___y_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_, lean_object* v___y_5154_, lean_object* v___y_5155_){
_start:
{
lean_object* v___x_5157_; uint8_t v___x_5158_; 
v___x_5157_ = l_Lean_Name_getPrefix(v_declName_5147_);
lean_inc(v___x_5145_);
v___x_5158_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v___x_5157_, v___x_5145_);
if (v___x_5158_ == 0)
{
lean_object* v___x_5159_; lean_object* v___x_5160_; 
lean_dec_ref(v_decl_5148_);
lean_dec(v_declName_5147_);
lean_dec(v___x_5145_);
v___x_5159_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_5160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5160_, 0, v___x_5159_);
return v___x_5160_;
}
else
{
lean_object* v___x_5161_; lean_object* v_a_5162_; lean_object* v___x_5164_; uint8_t v_isShared_5165_; uint8_t v_isSharedCheck_5258_; 
v___x_5161_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_5147_, v___y_5155_);
v_a_5162_ = lean_ctor_get(v___x_5161_, 0);
v_isSharedCheck_5258_ = !lean_is_exclusive(v___x_5161_);
if (v_isSharedCheck_5258_ == 0)
{
v___x_5164_ = v___x_5161_;
v_isShared_5165_ = v_isSharedCheck_5258_;
goto v_resetjp_5163_;
}
else
{
lean_inc(v_a_5162_);
lean_dec(v___x_5161_);
v___x_5164_ = lean_box(0);
v_isShared_5165_ = v_isSharedCheck_5258_;
goto v_resetjp_5163_;
}
v_resetjp_5163_:
{
if (lean_obj_tag(v_a_5162_) == 0)
{
lean_object* v___x_5166_; lean_object* v___x_5168_; 
lean_dec_ref(v_decl_5148_);
lean_dec(v___x_5145_);
v___x_5166_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_5165_ == 0)
{
lean_ctor_set(v___x_5164_, 0, v___x_5166_);
v___x_5168_ = v___x_5164_;
goto v_reusejp_5167_;
}
else
{
lean_object* v_reuseFailAlloc_5169_; 
v_reuseFailAlloc_5169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5169_, 0, v___x_5166_);
v___x_5168_ = v_reuseFailAlloc_5169_;
goto v_reusejp_5167_;
}
v_reusejp_5167_:
{
return v___x_5168_;
}
}
else
{
lean_object* v_val_5170_; lean_object* v___x_5172_; uint8_t v_isShared_5173_; uint8_t v_isSharedCheck_5257_; 
lean_del_object(v___x_5164_);
v_val_5170_ = lean_ctor_get(v_a_5162_, 0);
v_isSharedCheck_5257_ = !lean_is_exclusive(v_a_5162_);
if (v_isSharedCheck_5257_ == 0)
{
v___x_5172_ = v_a_5162_;
v_isShared_5173_ = v_isSharedCheck_5257_;
goto v_resetjp_5171_;
}
else
{
lean_inc(v_val_5170_);
lean_dec(v_a_5162_);
v___x_5172_ = lean_box(0);
v_isShared_5173_ = v_isSharedCheck_5257_;
goto v_resetjp_5171_;
}
v_resetjp_5171_:
{
lean_object* v_info_5174_; lean_object* v_kind_5175_; lean_object* v_tags_5176_; lean_object* v___x_5177_; 
v_info_5174_ = lean_ctor_get(v_decl_5148_, 0);
lean_inc_ref(v_info_5174_);
v_kind_5175_ = lean_ctor_get(v_decl_5148_, 1);
lean_inc_ref(v_kind_5175_);
v_tags_5176_ = lean_ctor_get(v_decl_5148_, 2);
lean_inc_ref(v_tags_5176_);
lean_dec_ref(v_decl_5148_);
v___x_5177_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod(v___x_5145_, v_info_5174_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_);
if (lean_obj_tag(v___x_5177_) == 0)
{
lean_object* v_a_5178_; lean_object* v___x_5180_; uint8_t v_isShared_5181_; uint8_t v_isSharedCheck_5248_; 
v_a_5178_ = lean_ctor_get(v___x_5177_, 0);
v_isSharedCheck_5248_ = !lean_is_exclusive(v___x_5177_);
if (v_isSharedCheck_5248_ == 0)
{
v___x_5180_ = v___x_5177_;
v_isShared_5181_ = v_isSharedCheck_5248_;
goto v_resetjp_5179_;
}
else
{
lean_inc(v_a_5178_);
lean_dec(v___x_5177_);
v___x_5180_ = lean_box(0);
v_isShared_5181_ = v_isSharedCheck_5248_;
goto v_resetjp_5179_;
}
v_resetjp_5179_:
{
uint8_t v___x_5182_; 
v___x_5182_ = lean_unbox(v_a_5178_);
lean_dec(v_a_5178_);
if (v___x_5182_ == 0)
{
lean_object* v___x_5183_; lean_object* v___x_5185_; 
lean_dec_ref(v_tags_5176_);
lean_dec_ref(v_kind_5175_);
lean_dec_ref(v_info_5174_);
lean_del_object(v___x_5172_);
lean_dec(v_val_5170_);
v___x_5183_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_5181_ == 0)
{
lean_ctor_set(v___x_5180_, 0, v___x_5183_);
v___x_5185_ = v___x_5180_;
goto v_reusejp_5184_;
}
else
{
lean_object* v_reuseFailAlloc_5186_; 
v_reuseFailAlloc_5186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5186_, 0, v___x_5183_);
v___x_5185_ = v_reuseFailAlloc_5186_;
goto v_reusejp_5184_;
}
v_reusejp_5184_:
{
return v___x_5185_;
}
}
else
{
lean_object* v___x_5187_; 
lean_del_object(v___x_5180_);
lean_inc(v___y_5155_);
lean_inc_ref(v___y_5154_);
lean_inc(v___y_5153_);
lean_inc_ref(v___y_5152_);
v___x_5187_ = lean_apply_5(v_kind_5175_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_, lean_box(0));
if (lean_obj_tag(v___x_5187_) == 0)
{
lean_object* v_a_5188_; lean_object* v___x_5189_; 
v_a_5188_ = lean_ctor_get(v___x_5187_, 0);
lean_inc(v_a_5188_);
lean_dec_ref_known(v___x_5187_, 1);
lean_inc(v___y_5155_);
lean_inc_ref(v___y_5154_);
lean_inc(v___y_5153_);
lean_inc_ref(v___y_5152_);
v___x_5189_ = lean_apply_5(v_tags_5176_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_, lean_box(0));
if (lean_obj_tag(v___x_5189_) == 0)
{
lean_object* v_a_5190_; uint8_t v___x_5191_; 
v_a_5190_ = lean_ctor_get(v___x_5189_, 0);
lean_inc(v_a_5190_);
lean_dec_ref_known(v___x_5189_, 1);
v___x_5191_ = l_Lean_Name_isAnonymous(v_id_5146_);
if (v___x_5191_ == 0)
{
lean_object* v___x_5192_; lean_object* v___x_5193_; lean_object* v_a_5194_; lean_object* v___x_5196_; uint8_t v_isShared_5197_; uint8_t v_isSharedCheck_5213_; 
lean_del_object(v___x_5172_);
v___x_5192_ = l_Lean_Name_getPrefix(v_val_5170_);
v___x_5193_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v___x_5192_, v_id_5146_, v___x_5191_, v_val_5170_, v___y_5155_);
lean_dec(v___x_5192_);
v_a_5194_ = lean_ctor_get(v___x_5193_, 0);
v_isSharedCheck_5213_ = !lean_is_exclusive(v___x_5193_);
if (v_isSharedCheck_5213_ == 0)
{
v___x_5196_ = v___x_5193_;
v_isShared_5197_ = v_isSharedCheck_5213_;
goto v_resetjp_5195_;
}
else
{
lean_inc(v_a_5194_);
lean_dec(v___x_5193_);
v___x_5196_ = lean_box(0);
v_isShared_5197_ = v_isSharedCheck_5213_;
goto v_resetjp_5195_;
}
v_resetjp_5195_:
{
if (lean_obj_tag(v_a_5194_) == 0)
{
lean_object* v___x_5198_; lean_object* v___x_5200_; 
lean_dec(v_a_5190_);
lean_dec(v_a_5188_);
lean_dec_ref(v_info_5174_);
v___x_5198_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_5197_ == 0)
{
lean_ctor_set(v___x_5196_, 0, v___x_5198_);
v___x_5200_ = v___x_5196_;
goto v_reusejp_5199_;
}
else
{
lean_object* v_reuseFailAlloc_5201_; 
v_reuseFailAlloc_5201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5201_, 0, v___x_5198_);
v___x_5200_ = v_reuseFailAlloc_5201_;
goto v_reusejp_5199_;
}
v_reusejp_5199_:
{
return v___x_5200_;
}
}
else
{
lean_object* v_val_5202_; lean_object* v___x_5204_; uint8_t v_isShared_5205_; uint8_t v_isSharedCheck_5212_; 
lean_del_object(v___x_5196_);
v_val_5202_ = lean_ctor_get(v_a_5194_, 0);
v_isSharedCheck_5212_ = !lean_is_exclusive(v_a_5194_);
if (v_isSharedCheck_5212_ == 0)
{
v___x_5204_ = v_a_5194_;
v_isShared_5205_ = v_isSharedCheck_5212_;
goto v_resetjp_5203_;
}
else
{
lean_inc(v_val_5202_);
lean_dec(v_a_5194_);
v___x_5204_ = lean_box(0);
v_isShared_5205_ = v_isSharedCheck_5212_;
goto v_resetjp_5203_;
}
v_resetjp_5203_:
{
lean_object* v___x_5206_; lean_object* v___x_5208_; 
v___x_5206_ = l_Lean_ConstantInfo_name(v_info_5174_);
lean_dec_ref(v_info_5174_);
if (v_isShared_5205_ == 0)
{
lean_ctor_set_tag(v___x_5204_, 0);
lean_ctor_set(v___x_5204_, 0, v___x_5206_);
v___x_5208_ = v___x_5204_;
goto v_reusejp_5207_;
}
else
{
lean_object* v_reuseFailAlloc_5211_; 
v_reuseFailAlloc_5211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5211_, 0, v___x_5206_);
v___x_5208_ = v_reuseFailAlloc_5211_;
goto v_reusejp_5207_;
}
v_reusejp_5207_:
{
uint8_t v___x_5209_; lean_object* v___x_5210_; 
v___x_5209_ = lean_unbox(v_a_5188_);
lean_dec(v_a_5188_);
v___x_5210_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_val_5202_, v___x_5208_, v___x_5209_, v_a_5190_, v___y_5149_, v___y_5150_);
return v___x_5210_;
}
}
}
}
}
else
{
lean_object* v___x_5214_; lean_object* v___x_5215_; lean_object* v___x_5216_; lean_object* v___x_5217_; lean_object* v___x_5219_; 
lean_dec(v_val_5170_);
v___x_5214_ = l_Lean_ConstantInfo_name(v_info_5174_);
lean_dec_ref(v_info_5174_);
v___x_5215_ = l_Lean_Name_getString_x21(v___x_5214_);
v___x_5216_ = lean_box(0);
v___x_5217_ = l_Lean_Name_str___override(v___x_5216_, v___x_5215_);
if (v_isShared_5173_ == 0)
{
lean_ctor_set_tag(v___x_5172_, 0);
lean_ctor_set(v___x_5172_, 0, v___x_5214_);
v___x_5219_ = v___x_5172_;
goto v_reusejp_5218_;
}
else
{
lean_object* v_reuseFailAlloc_5231_; 
v_reuseFailAlloc_5231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5231_, 0, v___x_5214_);
v___x_5219_ = v_reuseFailAlloc_5231_;
goto v_reusejp_5218_;
}
v_reusejp_5218_:
{
uint8_t v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5223_; uint8_t v_isShared_5224_; uint8_t v_isSharedCheck_5229_; 
v___x_5220_ = lean_unbox(v_a_5188_);
lean_dec(v_a_5188_);
v___x_5221_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_5217_, v___x_5219_, v___x_5220_, v_a_5190_, v___y_5149_, v___y_5150_);
v_isSharedCheck_5229_ = !lean_is_exclusive(v___x_5221_);
if (v_isSharedCheck_5229_ == 0)
{
lean_object* v_unused_5230_; 
v_unused_5230_ = lean_ctor_get(v___x_5221_, 0);
lean_dec(v_unused_5230_);
v___x_5223_ = v___x_5221_;
v_isShared_5224_ = v_isSharedCheck_5229_;
goto v_resetjp_5222_;
}
else
{
lean_dec(v___x_5221_);
v___x_5223_ = lean_box(0);
v_isShared_5224_ = v_isSharedCheck_5229_;
goto v_resetjp_5222_;
}
v_resetjp_5222_:
{
lean_object* v___x_5225_; lean_object* v___x_5227_; 
v___x_5225_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_5224_ == 0)
{
lean_ctor_set(v___x_5223_, 0, v___x_5225_);
v___x_5227_ = v___x_5223_;
goto v_reusejp_5226_;
}
else
{
lean_object* v_reuseFailAlloc_5228_; 
v_reuseFailAlloc_5228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5228_, 0, v___x_5225_);
v___x_5227_ = v_reuseFailAlloc_5228_;
goto v_reusejp_5226_;
}
v_reusejp_5226_:
{
return v___x_5227_;
}
}
}
}
}
else
{
lean_object* v_a_5232_; lean_object* v___x_5234_; uint8_t v_isShared_5235_; uint8_t v_isSharedCheck_5239_; 
lean_dec(v_a_5188_);
lean_dec_ref(v_info_5174_);
lean_del_object(v___x_5172_);
lean_dec(v_val_5170_);
v_a_5232_ = lean_ctor_get(v___x_5189_, 0);
v_isSharedCheck_5239_ = !lean_is_exclusive(v___x_5189_);
if (v_isSharedCheck_5239_ == 0)
{
v___x_5234_ = v___x_5189_;
v_isShared_5235_ = v_isSharedCheck_5239_;
goto v_resetjp_5233_;
}
else
{
lean_inc(v_a_5232_);
lean_dec(v___x_5189_);
v___x_5234_ = lean_box(0);
v_isShared_5235_ = v_isSharedCheck_5239_;
goto v_resetjp_5233_;
}
v_resetjp_5233_:
{
lean_object* v___x_5237_; 
if (v_isShared_5235_ == 0)
{
v___x_5237_ = v___x_5234_;
goto v_reusejp_5236_;
}
else
{
lean_object* v_reuseFailAlloc_5238_; 
v_reuseFailAlloc_5238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5238_, 0, v_a_5232_);
v___x_5237_ = v_reuseFailAlloc_5238_;
goto v_reusejp_5236_;
}
v_reusejp_5236_:
{
return v___x_5237_;
}
}
}
}
else
{
lean_object* v_a_5240_; lean_object* v___x_5242_; uint8_t v_isShared_5243_; uint8_t v_isSharedCheck_5247_; 
lean_dec_ref(v_tags_5176_);
lean_dec_ref(v_info_5174_);
lean_del_object(v___x_5172_);
lean_dec(v_val_5170_);
v_a_5240_ = lean_ctor_get(v___x_5187_, 0);
v_isSharedCheck_5247_ = !lean_is_exclusive(v___x_5187_);
if (v_isSharedCheck_5247_ == 0)
{
v___x_5242_ = v___x_5187_;
v_isShared_5243_ = v_isSharedCheck_5247_;
goto v_resetjp_5241_;
}
else
{
lean_inc(v_a_5240_);
lean_dec(v___x_5187_);
v___x_5242_ = lean_box(0);
v_isShared_5243_ = v_isSharedCheck_5247_;
goto v_resetjp_5241_;
}
v_resetjp_5241_:
{
lean_object* v___x_5245_; 
if (v_isShared_5243_ == 0)
{
v___x_5245_ = v___x_5242_;
goto v_reusejp_5244_;
}
else
{
lean_object* v_reuseFailAlloc_5246_; 
v_reuseFailAlloc_5246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5246_, 0, v_a_5240_);
v___x_5245_ = v_reuseFailAlloc_5246_;
goto v_reusejp_5244_;
}
v_reusejp_5244_:
{
return v___x_5245_;
}
}
}
}
}
}
else
{
lean_object* v_a_5249_; lean_object* v___x_5251_; uint8_t v_isShared_5252_; uint8_t v_isSharedCheck_5256_; 
lean_dec_ref(v_tags_5176_);
lean_dec_ref(v_kind_5175_);
lean_dec_ref(v_info_5174_);
lean_del_object(v___x_5172_);
lean_dec(v_val_5170_);
v_a_5249_ = lean_ctor_get(v___x_5177_, 0);
v_isSharedCheck_5256_ = !lean_is_exclusive(v___x_5177_);
if (v_isSharedCheck_5256_ == 0)
{
v___x_5251_ = v___x_5177_;
v_isShared_5252_ = v_isSharedCheck_5256_;
goto v_resetjp_5250_;
}
else
{
lean_inc(v_a_5249_);
lean_dec(v___x_5177_);
v___x_5251_ = lean_box(0);
v_isShared_5252_ = v_isSharedCheck_5256_;
goto v_resetjp_5250_;
}
v_resetjp_5250_:
{
lean_object* v___x_5254_; 
if (v_isShared_5252_ == 0)
{
v___x_5254_ = v___x_5251_;
goto v_reusejp_5253_;
}
else
{
lean_object* v_reuseFailAlloc_5255_; 
v_reuseFailAlloc_5255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5255_, 0, v_a_5249_);
v___x_5254_ = v_reuseFailAlloc_5255_;
goto v_reusejp_5253_;
}
v_reusejp_5253_:
{
return v___x_5254_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__0___boxed(lean_object* v___x_5259_, lean_object* v_id_5260_, lean_object* v_declName_5261_, lean_object* v_decl_5262_, lean_object* v___y_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_, lean_object* v___y_5266_, lean_object* v___y_5267_, lean_object* v___y_5268_, lean_object* v___y_5269_, lean_object* v___y_5270_){
_start:
{
lean_object* v_res_5271_; 
v_res_5271_ = l_Lean_Server_Completion_dotIdCompletion___lam__0(v___x_5259_, v_id_5260_, v_declName_5261_, v_decl_5262_, v___y_5263_, v___y_5264_, v___y_5265_, v___y_5266_, v___y_5267_, v___y_5268_, v___y_5269_);
lean_dec(v___y_5269_);
lean_dec_ref(v___y_5268_);
lean_dec(v___y_5267_);
lean_dec_ref(v___y_5266_);
lean_dec_ref(v___y_5265_);
lean_dec(v___y_5264_);
lean_dec_ref(v___y_5263_);
lean_dec(v_id_5260_);
return v_res_5271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__1(lean_object* v_expectedType_x3f_5272_, lean_object* v_id_5273_, lean_object* v___y_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_, lean_object* v___y_5277_, lean_object* v___y_5278_, lean_object* v___y_5279_, lean_object* v___y_5280_){
_start:
{
if (lean_obj_tag(v_expectedType_x3f_5272_) == 0)
{
lean_object* v___x_5282_; lean_object* v___x_5283_; 
lean_dec(v_id_5273_);
v___x_5282_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v___x_5283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5283_, 0, v___x_5282_);
return v___x_5283_;
}
else
{
lean_object* v_val_5284_; lean_object* v___x_5285_; 
v_val_5284_ = lean_ctor_get(v_expectedType_x3f_5272_, 0);
lean_inc(v_val_5284_);
lean_dec_ref_known(v_expectedType_x3f_5272_, 1);
v___x_5285_ = l_Lean_Server_Completion_getDotIdCompletionTypeNames(v_val_5284_, v___y_5277_, v___y_5278_, v___y_5279_, v___y_5280_);
if (lean_obj_tag(v___x_5285_) == 0)
{
lean_object* v_a_5286_; lean_object* v___x_5288_; uint8_t v_isShared_5289_; uint8_t v_isSharedCheck_5300_; 
v_a_5286_ = lean_ctor_get(v___x_5285_, 0);
v_isSharedCheck_5300_ = !lean_is_exclusive(v___x_5285_);
if (v_isSharedCheck_5300_ == 0)
{
v___x_5288_ = v___x_5285_;
v_isShared_5289_ = v_isSharedCheck_5300_;
goto v_resetjp_5287_;
}
else
{
lean_inc(v_a_5286_);
lean_dec(v___x_5285_);
v___x_5288_ = lean_box(0);
v_isShared_5289_ = v_isSharedCheck_5300_;
goto v_resetjp_5287_;
}
v_resetjp_5287_:
{
lean_object* v___x_5290_; lean_object* v___x_5291_; uint8_t v___x_5292_; 
v___x_5290_ = lean_array_get_size(v_a_5286_);
v___x_5291_ = lean_unsigned_to_nat(0u);
v___x_5292_ = lean_nat_dec_eq(v___x_5290_, v___x_5291_);
if (v___x_5292_ == 0)
{
lean_object* v___x_5293_; lean_object* v___f_5294_; lean_object* v___x_5295_; 
lean_del_object(v___x_5288_);
v___x_5293_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray(v_a_5286_);
lean_dec(v_a_5286_);
v___f_5294_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_dotIdCompletion___lam__0___boxed), 12, 2);
lean_closure_set(v___f_5294_, 0, v___x_5293_);
lean_closure_set(v___f_5294_, 1, v_id_5273_);
v___x_5295_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(v___f_5294_, v___y_5274_, v___y_5275_, v___y_5276_, v___y_5277_, v___y_5278_, v___y_5279_, v___y_5280_);
return v___x_5295_;
}
else
{
lean_object* v___x_5296_; lean_object* v___x_5298_; 
lean_dec(v_a_5286_);
lean_dec(v_id_5273_);
v___x_5296_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_5289_ == 0)
{
lean_ctor_set(v___x_5288_, 0, v___x_5296_);
v___x_5298_ = v___x_5288_;
goto v_reusejp_5297_;
}
else
{
lean_object* v_reuseFailAlloc_5299_; 
v_reuseFailAlloc_5299_ = lean_alloc_ctor(0, 1, 0);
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
}
else
{
lean_object* v_a_5301_; lean_object* v___x_5303_; uint8_t v_isShared_5304_; uint8_t v_isSharedCheck_5308_; 
lean_dec(v_id_5273_);
v_a_5301_ = lean_ctor_get(v___x_5285_, 0);
v_isSharedCheck_5308_ = !lean_is_exclusive(v___x_5285_);
if (v_isSharedCheck_5308_ == 0)
{
v___x_5303_ = v___x_5285_;
v_isShared_5304_ = v_isSharedCheck_5308_;
goto v_resetjp_5302_;
}
else
{
lean_inc(v_a_5301_);
lean_dec(v___x_5285_);
v___x_5303_ = lean_box(0);
v_isShared_5304_ = v_isSharedCheck_5308_;
goto v_resetjp_5302_;
}
v_resetjp_5302_:
{
lean_object* v___x_5306_; 
if (v_isShared_5304_ == 0)
{
v___x_5306_ = v___x_5303_;
goto v_reusejp_5305_;
}
else
{
lean_object* v_reuseFailAlloc_5307_; 
v_reuseFailAlloc_5307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5307_, 0, v_a_5301_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__1___boxed(lean_object* v_expectedType_x3f_5309_, lean_object* v_id_5310_, lean_object* v___y_5311_, lean_object* v___y_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_, lean_object* v___y_5317_, lean_object* v___y_5318_){
_start:
{
lean_object* v_res_5319_; 
v_res_5319_ = l_Lean_Server_Completion_dotIdCompletion___lam__1(v_expectedType_x3f_5309_, v_id_5310_, v___y_5311_, v___y_5312_, v___y_5313_, v___y_5314_, v___y_5315_, v___y_5316_, v___y_5317_);
lean_dec(v___y_5317_);
lean_dec_ref(v___y_5316_);
lean_dec(v___y_5315_);
lean_dec_ref(v___y_5314_);
lean_dec_ref(v___y_5313_);
lean_dec(v___y_5312_);
lean_dec_ref(v___y_5311_);
return v_res_5319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion(lean_object* v_uri_5320_, lean_object* v_pos_5321_, lean_object* v_completionInfoPos_5322_, lean_object* v_ctx_5323_, lean_object* v_lctx_5324_, lean_object* v_id_5325_, lean_object* v_expectedType_x3f_5326_, lean_object* v_a_5327_){
_start:
{
lean_object* v___y_5329_; lean_object* v___x_5330_; 
v___y_5329_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_dotIdCompletion___lam__1___boxed), 10, 2);
lean_closure_set(v___y_5329_, 0, v_expectedType_x3f_5326_);
lean_closure_set(v___y_5329_, 1, v_id_5325_);
v___x_5330_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_5320_, v_pos_5321_, v_completionInfoPos_5322_, v_ctx_5323_, v_lctx_5324_, v___y_5329_, v_a_5327_);
return v___x_5330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___boxed(lean_object* v_uri_5331_, lean_object* v_pos_5332_, lean_object* v_completionInfoPos_5333_, lean_object* v_ctx_5334_, lean_object* v_lctx_5335_, lean_object* v_id_5336_, lean_object* v_expectedType_x3f_5337_, lean_object* v_a_5338_, lean_object* v_a_5339_){
_start:
{
lean_object* v_res_5340_; 
v_res_5340_ = l_Lean_Server_Completion_dotIdCompletion(v_uri_5331_, v_pos_5332_, v_completionInfoPos_5333_, v_ctx_5334_, v_lctx_5335_, v_id_5336_, v_expectedType_x3f_5337_, v_a_5338_);
lean_dec_ref(v_a_5338_);
return v_res_5340_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(lean_object* v___y_5347_, lean_object* v_as_5348_, size_t v_sz_5349_, size_t v_i_5350_, lean_object* v_b_5351_, lean_object* v___y_5352_, lean_object* v___y_5353_){
_start:
{
lean_object* v_a_5356_; uint8_t v___x_5360_; 
v___x_5360_ = lean_usize_dec_lt(v_i_5350_, v_sz_5349_);
if (v___x_5360_ == 0)
{
lean_object* v___x_5361_; lean_object* v___x_5362_; 
v___x_5361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5361_, 0, v_b_5351_);
v___x_5362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5362_, 0, v___x_5361_);
return v___x_5362_;
}
else
{
lean_object* v___x_5363_; lean_object* v_a_5364_; 
v___x_5363_ = lean_box(0);
v_a_5364_ = lean_array_uget_borrowed(v_as_5348_, v_i_5350_);
if (lean_obj_tag(v_a_5364_) == 1)
{
lean_object* v_str_5365_; uint8_t v___x_5366_; 
v_str_5365_ = lean_ctor_get(v_a_5364_, 1);
v___x_5366_ = l_Lean_String_charactersIn(v___y_5347_, v_str_5365_);
if (v___x_5366_ == 0)
{
v_a_5356_ = v___x_5363_;
goto v___jp_5355_;
}
else
{
lean_object* v___x_5367_; lean_object* v___x_5368_; lean_object* v___x_5369_; lean_object* v___x_5370_; lean_object* v___x_5371_; 
v___x_5367_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__1));
v___x_5368_ = lean_box(0);
v___x_5369_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__2));
lean_inc_ref(v_str_5365_);
v___x_5370_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_5370_, 0, v_str_5365_);
lean_ctor_set(v___x_5370_, 1, v___x_5367_);
lean_ctor_set(v___x_5370_, 2, v___x_5368_);
lean_ctor_set(v___x_5370_, 3, v___x_5369_);
lean_ctor_set(v___x_5370_, 4, v___x_5368_);
lean_ctor_set(v___x_5370_, 5, v___x_5368_);
lean_ctor_set(v___x_5370_, 6, v___x_5368_);
lean_ctor_set(v___x_5370_, 7, v___x_5368_);
v___x_5371_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v___x_5370_, v___x_5368_, v___y_5352_, v___y_5353_);
if (lean_obj_tag(v___x_5371_) == 0)
{
lean_object* v_a_5372_; 
v_a_5372_ = lean_ctor_get(v___x_5371_, 0);
if (lean_obj_tag(v_a_5372_) == 0)
{
return v___x_5371_;
}
else
{
lean_dec_ref_known(v___x_5371_, 1);
v_a_5356_ = v___x_5363_;
goto v___jp_5355_;
}
}
else
{
return v___x_5371_;
}
}
}
else
{
v_a_5356_ = v___x_5363_;
goto v___jp_5355_;
}
}
v___jp_5355_:
{
size_t v___x_5357_; size_t v___x_5358_; 
v___x_5357_ = ((size_t)1ULL);
v___x_5358_ = lean_usize_add(v_i_5350_, v___x_5357_);
v_i_5350_ = v___x_5358_;
v_b_5351_ = v_a_5356_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___boxed(lean_object* v___y_5373_, lean_object* v_as_5374_, lean_object* v_sz_5375_, lean_object* v_i_5376_, lean_object* v_b_5377_, lean_object* v___y_5378_, lean_object* v___y_5379_, lean_object* v___y_5380_){
_start:
{
size_t v_sz_boxed_5381_; size_t v_i_boxed_5382_; lean_object* v_res_5383_; 
v_sz_boxed_5381_ = lean_unbox_usize(v_sz_5375_);
lean_dec(v_sz_5375_);
v_i_boxed_5382_ = lean_unbox_usize(v_i_5376_);
lean_dec(v_i_5376_);
v_res_5383_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(v___y_5373_, v_as_5374_, v_sz_boxed_5381_, v_i_boxed_5382_, v_b_5377_, v___y_5378_, v___y_5379_);
lean_dec(v___y_5379_);
lean_dec_ref(v___y_5378_);
lean_dec_ref(v_as_5374_);
lean_dec_ref(v___y_5373_);
return v_res_5383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___lam__0(lean_object* v_structName_5384_, lean_object* v___y_5385_, lean_object* v___y_5386_, lean_object* v___y_5387_, lean_object* v___y_5388_, lean_object* v___y_5389_, lean_object* v___y_5390_, lean_object* v___y_5391_, lean_object* v___y_5392_){
_start:
{
lean_object* v___x_5394_; lean_object* v_env_5395_; uint8_t v___x_5396_; lean_object* v_fieldNames_5397_; lean_object* v___x_5398_; size_t v_sz_5399_; size_t v___x_5400_; lean_object* v___x_5401_; 
v___x_5394_ = lean_st_ref_get(v___y_5392_);
v_env_5395_ = lean_ctor_get(v___x_5394_, 0);
lean_inc_ref(v_env_5395_);
lean_dec(v___x_5394_);
v___x_5396_ = 0;
v_fieldNames_5397_ = l_Lean_getStructureFieldsFlattened(v_env_5395_, v_structName_5384_, v___x_5396_);
v___x_5398_ = lean_box(0);
v_sz_5399_ = lean_array_size(v_fieldNames_5397_);
v___x_5400_ = ((size_t)0ULL);
v___x_5401_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(v___y_5385_, v_fieldNames_5397_, v_sz_5399_, v___x_5400_, v___x_5398_, v___y_5386_, v___y_5387_);
lean_dec_ref(v_fieldNames_5397_);
if (lean_obj_tag(v___x_5401_) == 0)
{
lean_object* v_a_5402_; 
v_a_5402_ = lean_ctor_get(v___x_5401_, 0);
if (lean_obj_tag(v_a_5402_) == 0)
{
return v___x_5401_;
}
else
{
lean_object* v___x_5404_; uint8_t v_isShared_5405_; uint8_t v_isSharedCheck_5410_; 
v_isSharedCheck_5410_ = !lean_is_exclusive(v___x_5401_);
if (v_isSharedCheck_5410_ == 0)
{
lean_object* v_unused_5411_; 
v_unused_5411_ = lean_ctor_get(v___x_5401_, 0);
lean_dec(v_unused_5411_);
v___x_5404_ = v___x_5401_;
v_isShared_5405_ = v_isSharedCheck_5410_;
goto v_resetjp_5403_;
}
else
{
lean_dec(v___x_5401_);
v___x_5404_ = lean_box(0);
v_isShared_5405_ = v_isSharedCheck_5410_;
goto v_resetjp_5403_;
}
v_resetjp_5403_:
{
lean_object* v___x_5406_; lean_object* v___x_5408_; 
v___x_5406_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
if (v_isShared_5405_ == 0)
{
lean_ctor_set(v___x_5404_, 0, v___x_5406_);
v___x_5408_ = v___x_5404_;
goto v_reusejp_5407_;
}
else
{
lean_object* v_reuseFailAlloc_5409_; 
v_reuseFailAlloc_5409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5409_, 0, v___x_5406_);
v___x_5408_ = v_reuseFailAlloc_5409_;
goto v_reusejp_5407_;
}
v_reusejp_5407_:
{
return v___x_5408_;
}
}
}
}
else
{
return v___x_5401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___lam__0___boxed(lean_object* v_structName_5412_, lean_object* v___y_5413_, lean_object* v___y_5414_, lean_object* v___y_5415_, lean_object* v___y_5416_, lean_object* v___y_5417_, lean_object* v___y_5418_, lean_object* v___y_5419_, lean_object* v___y_5420_, lean_object* v___y_5421_){
_start:
{
lean_object* v_res_5422_; 
v_res_5422_ = l_Lean_Server_Completion_fieldIdCompletion___lam__0(v_structName_5412_, v___y_5413_, v___y_5414_, v___y_5415_, v___y_5416_, v___y_5417_, v___y_5418_, v___y_5419_, v___y_5420_);
lean_dec(v___y_5420_);
lean_dec_ref(v___y_5419_);
lean_dec(v___y_5418_);
lean_dec_ref(v___y_5417_);
lean_dec_ref(v___y_5416_);
lean_dec(v___y_5415_);
lean_dec_ref(v___y_5414_);
lean_dec_ref(v___y_5413_);
return v_res_5422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion(lean_object* v_uri_5424_, lean_object* v_pos_5425_, lean_object* v_completionInfoPos_5426_, lean_object* v_ctx_5427_, lean_object* v_lctx_5428_, lean_object* v_id_5429_, lean_object* v_structName_5430_, lean_object* v_a_5431_){
_start:
{
lean_object* v___y_5434_; 
if (lean_obj_tag(v_id_5429_) == 0)
{
lean_object* v___x_5437_; 
v___x_5437_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v___y_5434_ = v___x_5437_;
goto v___jp_5433_;
}
else
{
lean_object* v_val_5438_; uint8_t v___x_5439_; lean_object* v___x_5440_; 
v_val_5438_ = lean_ctor_get(v_id_5429_, 0);
lean_inc(v_val_5438_);
lean_dec_ref_known(v_id_5429_, 1);
v___x_5439_ = 1;
v___x_5440_ = l_Lean_Name_toString(v_val_5438_, v___x_5439_);
v___y_5434_ = v___x_5440_;
goto v___jp_5433_;
}
v___jp_5433_:
{
lean_object* v___f_5435_; lean_object* v___x_5436_; 
v___f_5435_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_fieldIdCompletion___lam__0___boxed), 10, 2);
lean_closure_set(v___f_5435_, 0, v_structName_5430_);
lean_closure_set(v___f_5435_, 1, v___y_5434_);
v___x_5436_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_5424_, v_pos_5425_, v_completionInfoPos_5426_, v_ctx_5427_, v_lctx_5428_, v___f_5435_, v_a_5431_);
return v___x_5436_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___boxed(lean_object* v_uri_5441_, lean_object* v_pos_5442_, lean_object* v_completionInfoPos_5443_, lean_object* v_ctx_5444_, lean_object* v_lctx_5445_, lean_object* v_id_5446_, lean_object* v_structName_5447_, lean_object* v_a_5448_, lean_object* v_a_5449_){
_start:
{
lean_object* v_res_5450_; 
v_res_5450_ = l_Lean_Server_Completion_fieldIdCompletion(v_uri_5441_, v_pos_5442_, v_completionInfoPos_5443_, v_ctx_5444_, v_lctx_5445_, v_id_5446_, v_structName_5447_, v_a_5448_);
lean_dec_ref(v_a_5448_);
return v_res_5450_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0(lean_object* v___y_5451_, lean_object* v_as_5452_, size_t v_sz_5453_, size_t v_i_5454_, lean_object* v_b_5455_, lean_object* v___y_5456_, lean_object* v___y_5457_, lean_object* v___y_5458_, lean_object* v___y_5459_, lean_object* v___y_5460_, lean_object* v___y_5461_, lean_object* v___y_5462_){
_start:
{
lean_object* v___x_5464_; 
v___x_5464_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(v___y_5451_, v_as_5452_, v_sz_5453_, v_i_5454_, v_b_5455_, v___y_5456_, v___y_5457_);
return v___x_5464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___boxed(lean_object* v___y_5465_, lean_object* v_as_5466_, lean_object* v_sz_5467_, lean_object* v_i_5468_, lean_object* v_b_5469_, lean_object* v___y_5470_, lean_object* v___y_5471_, lean_object* v___y_5472_, lean_object* v___y_5473_, lean_object* v___y_5474_, lean_object* v___y_5475_, lean_object* v___y_5476_, lean_object* v___y_5477_){
_start:
{
size_t v_sz_boxed_5478_; size_t v_i_boxed_5479_; lean_object* v_res_5480_; 
v_sz_boxed_5478_ = lean_unbox_usize(v_sz_5467_);
lean_dec(v_sz_5467_);
v_i_boxed_5479_ = lean_unbox_usize(v_i_5468_);
lean_dec(v_i_5468_);
v_res_5480_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0(v___y_5465_, v_as_5466_, v_sz_boxed_5478_, v_i_boxed_5479_, v_b_5469_, v___y_5470_, v___y_5471_, v___y_5472_, v___y_5473_, v___y_5474_, v___y_5475_, v___y_5476_);
lean_dec(v___y_5476_);
lean_dec_ref(v___y_5475_);
lean_dec(v___y_5474_);
lean_dec_ref(v___y_5473_);
lean_dec_ref(v___y_5472_);
lean_dec(v___y_5471_);
lean_dec_ref(v___y_5470_);
lean_dec_ref(v_as_5466_);
lean_dec_ref(v___y_5465_);
return v_res_5480_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0(lean_object* v_fst_5481_, lean_object* v_caps_5482_, lean_object* v_mkItem_5483_, lean_object* v_stx_5484_, lean_object* v_ctx_5485_, uint8_t v_snd_5486_, lean_object* v_x_5487_, lean_object* v_____s_5488_){
_start:
{
lean_object* v_fst_5489_; lean_object* v_snd_5490_; lean_object* v___x_5492_; uint8_t v_isShared_5493_; uint8_t v_isSharedCheck_5542_; 
v_fst_5489_ = lean_ctor_get(v_x_5487_, 0);
v_snd_5490_ = lean_ctor_get(v_x_5487_, 1);
v_isSharedCheck_5542_ = !lean_is_exclusive(v_x_5487_);
if (v_isSharedCheck_5542_ == 0)
{
v___x_5492_ = v_x_5487_;
v_isShared_5493_ = v_isSharedCheck_5542_;
goto v_resetjp_5491_;
}
else
{
lean_inc(v_snd_5490_);
lean_inc(v_fst_5489_);
lean_dec(v_x_5487_);
v___x_5492_ = lean_box(0);
v_isShared_5493_ = v_isSharedCheck_5542_;
goto v_resetjp_5491_;
}
v_resetjp_5491_:
{
lean_object* v___y_5495_; uint8_t v___x_5501_; lean_object* v___x_5502_; lean_object* v___y_5504_; lean_object* v___y_5505_; uint8_t v___x_5523_; 
v___x_5501_ = 1;
lean_inc(v_fst_5489_);
v___x_5502_ = l_Lean_Name_toString(v_fst_5489_, v___x_5501_);
v___x_5523_ = l_Lean_String_charactersIn(v_fst_5481_, v___x_5502_);
if (v___x_5523_ == 0)
{
lean_object* v___x_5524_; 
lean_dec_ref(v___x_5502_);
lean_del_object(v___x_5492_);
lean_dec(v_snd_5490_);
lean_dec(v_fst_5489_);
lean_dec_ref(v_ctx_5485_);
lean_dec_ref(v_mkItem_5483_);
v___x_5524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5524_, 0, v_____s_5488_);
return v___x_5524_;
}
else
{
lean_object* v_textDocument_x3f_5525_; 
v_textDocument_x3f_5525_ = lean_ctor_get(v_caps_5482_, 0);
if (lean_obj_tag(v_textDocument_x3f_5525_) == 0)
{
lean_dec_ref(v___x_5502_);
lean_del_object(v___x_5492_);
lean_dec_ref(v_ctx_5485_);
goto v___jp_5499_;
}
else
{
lean_object* v_val_5526_; lean_object* v_completion_x3f_5527_; 
v_val_5526_ = lean_ctor_get(v_textDocument_x3f_5525_, 0);
v_completion_x3f_5527_ = lean_ctor_get(v_val_5526_, 0);
if (lean_obj_tag(v_completion_x3f_5527_) == 0)
{
lean_dec_ref(v___x_5502_);
lean_del_object(v___x_5492_);
lean_dec_ref(v_ctx_5485_);
goto v___jp_5499_;
}
else
{
lean_object* v_val_5528_; 
v_val_5528_ = lean_ctor_get(v_completion_x3f_5527_, 0);
if (lean_obj_tag(v_val_5528_) == 0)
{
lean_dec_ref(v___x_5502_);
lean_del_object(v___x_5492_);
lean_dec_ref(v_ctx_5485_);
goto v___jp_5499_;
}
else
{
lean_object* v_val_5529_; 
v_val_5529_ = lean_ctor_get(v_val_5528_, 0);
if (lean_obj_tag(v_val_5529_) == 0)
{
lean_dec_ref(v___x_5502_);
lean_del_object(v___x_5492_);
lean_dec_ref(v_ctx_5485_);
goto v___jp_5499_;
}
else
{
lean_object* v_val_5530_; uint8_t v___x_5531_; 
v_val_5530_ = lean_ctor_get(v_val_5529_, 0);
v___x_5531_ = lean_unbox(v_val_5530_);
if (v___x_5531_ == 0)
{
lean_dec_ref(v___x_5502_);
lean_del_object(v___x_5492_);
lean_dec_ref(v_ctx_5485_);
goto v___jp_5499_;
}
else
{
uint8_t v___x_5532_; lean_object* v___x_5533_; 
v___x_5532_ = 0;
v___x_5533_ = l_Lean_Syntax_getRange_x3f(v_stx_5484_, v___x_5532_);
if (lean_obj_tag(v___x_5533_) == 0)
{
lean_object* v___x_5534_; 
lean_dec_ref(v___x_5502_);
lean_del_object(v___x_5492_);
lean_dec_ref(v_ctx_5485_);
v___x_5534_ = lean_box(0);
v___y_5495_ = v___x_5534_;
goto v___jp_5494_;
}
else
{
lean_object* v_val_5535_; 
v_val_5535_ = lean_ctor_get(v___x_5533_, 0);
lean_inc(v_val_5535_);
lean_dec_ref_known(v___x_5533_, 1);
if (v_snd_5486_ == 0)
{
lean_object* v_start_5536_; lean_object* v_stop_5537_; 
v_start_5536_ = lean_ctor_get(v_val_5535_, 0);
lean_inc(v_start_5536_);
v_stop_5537_ = lean_ctor_get(v_val_5535_, 1);
lean_inc(v_stop_5537_);
lean_dec(v_val_5535_);
v___y_5504_ = v_start_5536_;
v___y_5505_ = v_stop_5537_;
goto v___jp_5503_;
}
else
{
lean_object* v_start_5538_; lean_object* v_stop_5539_; lean_object* v___x_5540_; lean_object* v___x_5541_; 
v_start_5538_ = lean_ctor_get(v_val_5535_, 0);
lean_inc(v_start_5538_);
v_stop_5539_ = lean_ctor_get(v_val_5535_, 1);
lean_inc(v_stop_5539_);
lean_dec(v_val_5535_);
v___x_5540_ = lean_unsigned_to_nat(1u);
v___x_5541_ = lean_nat_add(v_stop_5539_, v___x_5540_);
lean_dec(v_stop_5539_);
v___y_5504_ = v_start_5538_;
v___y_5505_ = v___x_5541_;
goto v___jp_5503_;
}
}
}
}
}
}
}
}
v___jp_5494_:
{
lean_object* v___x_5496_; lean_object* v_items_5497_; lean_object* v___x_5498_; 
v___x_5496_ = lean_apply_3(v_mkItem_5483_, v_fst_5489_, v_snd_5490_, v___y_5495_);
v_items_5497_ = lean_array_push(v_____s_5488_, v___x_5496_);
v___x_5498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5498_, 0, v_items_5497_);
return v___x_5498_;
}
v___jp_5499_:
{
lean_object* v___x_5500_; 
v___x_5500_ = lean_box(0);
v___y_5495_ = v___x_5500_;
goto v___jp_5494_;
}
v___jp_5503_:
{
lean_object* v_toCommandContextInfo_5506_; lean_object* v___x_5508_; uint8_t v_isShared_5509_; uint8_t v_isSharedCheck_5520_; 
v_toCommandContextInfo_5506_ = lean_ctor_get(v_ctx_5485_, 0);
v_isSharedCheck_5520_ = !lean_is_exclusive(v_ctx_5485_);
if (v_isSharedCheck_5520_ == 0)
{
lean_object* v_unused_5521_; lean_object* v_unused_5522_; 
v_unused_5521_ = lean_ctor_get(v_ctx_5485_, 2);
lean_dec(v_unused_5521_);
v_unused_5522_ = lean_ctor_get(v_ctx_5485_, 1);
lean_dec(v_unused_5522_);
v___x_5508_ = v_ctx_5485_;
v_isShared_5509_ = v_isSharedCheck_5520_;
goto v_resetjp_5507_;
}
else
{
lean_inc(v_toCommandContextInfo_5506_);
lean_dec(v_ctx_5485_);
v___x_5508_ = lean_box(0);
v_isShared_5509_ = v_isSharedCheck_5520_;
goto v_resetjp_5507_;
}
v_resetjp_5507_:
{
lean_object* v_fileMap_5510_; lean_object* v___x_5511_; lean_object* v___x_5512_; lean_object* v_range_5514_; 
v_fileMap_5510_ = lean_ctor_get(v_toCommandContextInfo_5506_, 2);
lean_inc_ref_n(v_fileMap_5510_, 2);
lean_dec_ref(v_toCommandContextInfo_5506_);
v___x_5511_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5510_, v___y_5504_);
lean_dec(v___y_5504_);
v___x_5512_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5510_, v___y_5505_);
lean_dec(v___y_5505_);
if (v_isShared_5493_ == 0)
{
lean_ctor_set(v___x_5492_, 1, v___x_5512_);
lean_ctor_set(v___x_5492_, 0, v___x_5511_);
v_range_5514_ = v___x_5492_;
goto v_reusejp_5513_;
}
else
{
lean_object* v_reuseFailAlloc_5519_; 
v_reuseFailAlloc_5519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5519_, 0, v___x_5511_);
lean_ctor_set(v_reuseFailAlloc_5519_, 1, v___x_5512_);
v_range_5514_ = v_reuseFailAlloc_5519_;
goto v_reusejp_5513_;
}
v_reusejp_5513_:
{
lean_object* v___x_5516_; 
lean_inc_ref(v_range_5514_);
if (v_isShared_5509_ == 0)
{
lean_ctor_set(v___x_5508_, 2, v_range_5514_);
lean_ctor_set(v___x_5508_, 1, v_range_5514_);
lean_ctor_set(v___x_5508_, 0, v___x_5502_);
v___x_5516_ = v___x_5508_;
goto v_reusejp_5515_;
}
else
{
lean_object* v_reuseFailAlloc_5518_; 
v_reuseFailAlloc_5518_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5518_, 0, v___x_5502_);
lean_ctor_set(v_reuseFailAlloc_5518_, 1, v_range_5514_);
lean_ctor_set(v_reuseFailAlloc_5518_, 2, v_range_5514_);
v___x_5516_ = v_reuseFailAlloc_5518_;
goto v_reusejp_5515_;
}
v_reusejp_5515_:
{
lean_object* v___x_5517_; 
v___x_5517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5517_, 0, v___x_5516_);
v___y_5495_ = v___x_5517_;
goto v___jp_5494_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0___boxed(lean_object* v_fst_5543_, lean_object* v_caps_5544_, lean_object* v_mkItem_5545_, lean_object* v_stx_5546_, lean_object* v_ctx_5547_, lean_object* v_snd_5548_, lean_object* v_x_5549_, lean_object* v_____s_5550_){
_start:
{
uint8_t v_snd_950__boxed_5551_; lean_object* v_res_5552_; 
v_snd_950__boxed_5551_ = lean_unbox(v_snd_5548_);
v_res_5552_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0(v_fst_5543_, v_caps_5544_, v_mkItem_5545_, v_stx_5546_, v_ctx_5547_, v_snd_950__boxed_5551_, v_x_5549_, v_____s_5550_);
lean_dec(v_stx_5546_);
lean_dec_ref(v_caps_5544_);
lean_dec_ref(v_fst_5543_);
return v_res_5552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg(lean_object* v_inst_5554_, lean_object* v_entries_5555_, lean_object* v_stx_5556_, lean_object* v_caps_5557_, lean_object* v_ctx_5558_, lean_object* v_mkItem_5559_){
_start:
{
lean_object* v_fst_5561_; uint8_t v_snd_5562_; uint8_t v___x_5567_; lean_object* v___x_5568_; 
v___x_5567_ = 0;
v___x_5568_ = l_Lean_Syntax_getSubstring_x3f(v_stx_5556_, v___x_5567_, v___x_5567_);
if (lean_obj_tag(v___x_5568_) == 0)
{
lean_object* v___x_5569_; 
v___x_5569_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v_fst_5561_ = v___x_5569_;
v_snd_5562_ = v___x_5567_;
goto v___jp_5560_;
}
else
{
lean_object* v_val_5570_; lean_object* v_str_5571_; lean_object* v_startPos_5572_; lean_object* v_stopPos_5573_; uint8_t v___y_5575_; uint8_t v___x_5577_; 
v_val_5570_ = lean_ctor_get(v___x_5568_, 0);
lean_inc(v_val_5570_);
lean_dec_ref_known(v___x_5568_, 1);
v_str_5571_ = lean_ctor_get(v_val_5570_, 0);
lean_inc_ref(v_str_5571_);
v_startPos_5572_ = lean_ctor_get(v_val_5570_, 1);
lean_inc(v_startPos_5572_);
v_stopPos_5573_ = lean_ctor_get(v_val_5570_, 2);
lean_inc(v_stopPos_5573_);
lean_dec(v_val_5570_);
v___x_5577_ = lean_string_utf8_at_end(v_str_5571_, v_stopPos_5573_);
if (v___x_5577_ == 0)
{
uint32_t v___x_5578_; uint32_t v___x_5579_; uint8_t v___x_5580_; 
v___x_5578_ = lean_string_utf8_get(v_str_5571_, v_stopPos_5573_);
v___x_5579_ = 46;
v___x_5580_ = lean_uint32_dec_eq(v___x_5578_, v___x_5579_);
if (v___x_5580_ == 0)
{
v___y_5575_ = v___x_5580_;
goto v___jp_5574_;
}
else
{
lean_object* v___x_5581_; lean_object* v___x_5582_; lean_object* v___x_5583_; 
v___x_5581_ = lean_string_utf8_extract(v_str_5571_, v_startPos_5572_, v_stopPos_5573_);
lean_dec(v_stopPos_5573_);
lean_dec(v_startPos_5572_);
lean_dec_ref(v_str_5571_);
v___x_5582_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0));
v___x_5583_ = lean_string_append(v___x_5581_, v___x_5582_);
v_fst_5561_ = v___x_5583_;
v_snd_5562_ = v___x_5580_;
goto v___jp_5560_;
}
}
else
{
v___y_5575_ = v___x_5567_;
goto v___jp_5574_;
}
v___jp_5574_:
{
lean_object* v___x_5576_; 
v___x_5576_ = lean_string_utf8_extract(v_str_5571_, v_startPos_5572_, v_stopPos_5573_);
lean_dec(v_stopPos_5573_);
lean_dec(v_startPos_5572_);
lean_dec_ref(v_str_5571_);
v_fst_5561_ = v___x_5576_;
v_snd_5562_ = v___y_5575_;
goto v___jp_5560_;
}
}
v___jp_5560_:
{
lean_object* v___x_5563_; lean_object* v___f_5564_; lean_object* v_items_5565_; lean_object* v___x_5566_; 
v___x_5563_ = lean_box(v_snd_5562_);
v___f_5564_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0___boxed), 8, 6);
lean_closure_set(v___f_5564_, 0, v_fst_5561_);
lean_closure_set(v___f_5564_, 1, v_caps_5557_);
lean_closure_set(v___f_5564_, 2, v_mkItem_5559_);
lean_closure_set(v___f_5564_, 3, v_stx_5556_);
lean_closure_set(v___f_5564_, 4, v_ctx_5558_);
lean_closure_set(v___f_5564_, 5, v___x_5563_);
v_items_5565_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0));
v___x_5566_ = lean_apply_4(v_inst_5554_, lean_box(0), v_entries_5555_, v_items_5565_, v___f_5564_);
return v___x_5566_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion(lean_object* v_Coll_5584_, lean_object* v_00_u03b1_5585_, lean_object* v_inst_5586_, lean_object* v_entries_5587_, lean_object* v_stx_5588_, lean_object* v_caps_5589_, lean_object* v_ctx_5590_, lean_object* v_mkItem_5591_){
_start:
{
lean_object* v___x_5592_; 
v___x_5592_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg(v_inst_5586_, v_entries_5587_, v_stx_5588_, v_caps_5589_, v_ctx_5590_, v_mkItem_5591_);
return v___x_5592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__0(lean_object* v___x_5598_, lean_object* v_completionInfoPos_5599_, lean_object* v_uri_5600_, lean_object* v_pos_5601_, lean_object* v_name_5602_, lean_object* v_decl_5603_, lean_object* v_textEdit_x3f_5604_){
_start:
{
lean_object* v_map_5605_; uint8_t v___x_5606_; lean_object* v___x_5607_; lean_object* v___x_5608_; lean_object* v___y_5610_; lean_object* v___x_5624_; 
v_map_5605_ = lean_ctor_get(v___x_5598_, 0);
v___x_5606_ = 1;
lean_inc(v_name_5602_);
v___x_5607_ = l_Lean_Name_toString(v_name_5602_, v___x_5606_);
v___x_5608_ = ((lean_object*)(l_Lean_Server_Completion_optionCompletion___lam__0___closed__0));
v___x_5624_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5605_, v_name_5602_);
lean_dec(v_name_5602_);
if (lean_obj_tag(v___x_5624_) == 0)
{
lean_object* v_defValue_5625_; 
v_defValue_5625_ = lean_ctor_get(v_decl_5603_, 2);
lean_inc_ref(v_defValue_5625_);
v___y_5610_ = v_defValue_5625_;
goto v___jp_5609_;
}
else
{
lean_object* v_val_5626_; 
v_val_5626_ = lean_ctor_get(v___x_5624_, 0);
lean_inc(v_val_5626_);
lean_dec_ref_known(v___x_5624_, 1);
v___y_5610_ = v_val_5626_;
goto v___jp_5609_;
}
v___jp_5609_:
{
lean_object* v_descr_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; lean_object* v___x_5618_; lean_object* v___x_5619_; lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; lean_object* v___x_5623_; 
v_descr_5611_ = lean_ctor_get(v_decl_5603_, 3);
lean_inc_ref(v_descr_5611_);
lean_dec_ref(v_decl_5603_);
v___x_5612_ = l_Lean_DataValue_str(v___y_5610_);
v___x_5613_ = lean_string_append(v___x_5608_, v___x_5612_);
lean_dec_ref(v___x_5612_);
v___x_5614_ = ((lean_object*)(l_Lean_Server_Completion_optionCompletion___lam__0___closed__1));
v___x_5615_ = lean_string_append(v___x_5613_, v___x_5614_);
v___x_5616_ = lean_string_append(v___x_5615_, v_descr_5611_);
lean_dec_ref(v_descr_5611_);
v___x_5617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5617_, 0, v___x_5616_);
v___x_5618_ = lean_box(0);
v___x_5619_ = ((lean_object*)(l_Lean_Server_Completion_optionCompletion___lam__0___closed__2));
v___x_5620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5620_, 0, v_completionInfoPos_5599_);
v___x_5621_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5621_, 0, v_uri_5600_);
lean_ctor_set(v___x_5621_, 1, v_pos_5601_);
lean_ctor_set(v___x_5621_, 2, v___x_5620_);
lean_ctor_set(v___x_5621_, 3, v___x_5618_);
v___x_5622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5622_, 0, v___x_5621_);
v___x_5623_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_5623_, 0, v___x_5607_);
lean_ctor_set(v___x_5623_, 1, v___x_5617_);
lean_ctor_set(v___x_5623_, 2, v___x_5618_);
lean_ctor_set(v___x_5623_, 3, v___x_5619_);
lean_ctor_set(v___x_5623_, 4, v_textEdit_x3f_5604_);
lean_ctor_set(v___x_5623_, 5, v___x_5618_);
lean_ctor_set(v___x_5623_, 6, v___x_5622_);
lean_ctor_set(v___x_5623_, 7, v___x_5618_);
return v___x_5623_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__0___boxed(lean_object* v___x_5627_, lean_object* v_completionInfoPos_5628_, lean_object* v_uri_5629_, lean_object* v_pos_5630_, lean_object* v_name_5631_, lean_object* v_decl_5632_, lean_object* v_textEdit_x3f_5633_){
_start:
{
lean_object* v_res_5634_; 
v_res_5634_ = l_Lean_Server_Completion_optionCompletion___lam__0(v___x_5627_, v_completionInfoPos_5628_, v_uri_5629_, v_pos_5630_, v_name_5631_, v_decl_5632_, v_textEdit_x3f_5633_);
lean_dec_ref(v___x_5627_);
return v_res_5634_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(lean_object* v_mkItem_5635_, lean_object* v_stx_5636_, lean_object* v_ctx_5637_, uint8_t v_snd_5638_, lean_object* v_fst_5639_, lean_object* v_caps_5640_, lean_object* v_init_5641_, lean_object* v_x_5642_){
_start:
{
if (lean_obj_tag(v_x_5642_) == 0)
{
lean_object* v_k_5643_; lean_object* v_v_5644_; lean_object* v_l_5645_; lean_object* v_r_5646_; lean_object* v___x_5647_; lean_object* v_a_5648_; lean_object* v___x_5650_; uint8_t v_isShared_5651_; uint8_t v_isSharedCheck_5692_; 
v_k_5643_ = lean_ctor_get(v_x_5642_, 1);
lean_inc(v_k_5643_);
v_v_5644_ = lean_ctor_get(v_x_5642_, 2);
lean_inc(v_v_5644_);
v_l_5645_ = lean_ctor_get(v_x_5642_, 3);
lean_inc(v_l_5645_);
v_r_5646_ = lean_ctor_get(v_x_5642_, 4);
lean_inc(v_r_5646_);
lean_dec_ref_known(v_x_5642_, 5);
lean_inc_ref(v_ctx_5637_);
lean_inc_ref(v_mkItem_5635_);
v___x_5647_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(v_mkItem_5635_, v_stx_5636_, v_ctx_5637_, v_snd_5638_, v_fst_5639_, v_caps_5640_, v_init_5641_, v_l_5645_);
v_a_5648_ = lean_ctor_get(v___x_5647_, 0);
v_isSharedCheck_5692_ = !lean_is_exclusive(v___x_5647_);
if (v_isSharedCheck_5692_ == 0)
{
v___x_5650_ = v___x_5647_;
v_isShared_5651_ = v_isSharedCheck_5692_;
goto v_resetjp_5649_;
}
else
{
lean_inc(v_a_5648_);
lean_dec(v___x_5647_);
v___x_5650_ = lean_box(0);
v_isShared_5651_ = v_isSharedCheck_5692_;
goto v_resetjp_5649_;
}
v_resetjp_5649_:
{
lean_object* v___y_5653_; uint8_t v___x_5659_; lean_object* v___x_5660_; lean_object* v___y_5662_; lean_object* v___y_5663_; uint8_t v___x_5673_; 
v___x_5659_ = 1;
lean_inc(v_k_5643_);
v___x_5660_ = l_Lean_Name_toString(v_k_5643_, v___x_5659_);
v___x_5673_ = l_Lean_String_charactersIn(v_fst_5639_, v___x_5660_);
if (v___x_5673_ == 0)
{
lean_dec_ref(v___x_5660_);
lean_del_object(v___x_5650_);
lean_dec(v_v_5644_);
lean_dec(v_k_5643_);
v_init_5641_ = v_a_5648_;
v_x_5642_ = v_r_5646_;
goto _start;
}
else
{
lean_object* v_textDocument_x3f_5675_; 
v_textDocument_x3f_5675_ = lean_ctor_get(v_caps_5640_, 0);
if (lean_obj_tag(v_textDocument_x3f_5675_) == 0)
{
lean_dec_ref(v___x_5660_);
lean_del_object(v___x_5650_);
goto v___jp_5657_;
}
else
{
lean_object* v_val_5676_; lean_object* v_completion_x3f_5677_; 
v_val_5676_ = lean_ctor_get(v_textDocument_x3f_5675_, 0);
v_completion_x3f_5677_ = lean_ctor_get(v_val_5676_, 0);
if (lean_obj_tag(v_completion_x3f_5677_) == 0)
{
lean_dec_ref(v___x_5660_);
lean_del_object(v___x_5650_);
goto v___jp_5657_;
}
else
{
lean_object* v_val_5678_; 
v_val_5678_ = lean_ctor_get(v_completion_x3f_5677_, 0);
if (lean_obj_tag(v_val_5678_) == 0)
{
lean_dec_ref(v___x_5660_);
lean_del_object(v___x_5650_);
goto v___jp_5657_;
}
else
{
lean_object* v_val_5679_; 
v_val_5679_ = lean_ctor_get(v_val_5678_, 0);
if (lean_obj_tag(v_val_5679_) == 0)
{
lean_dec_ref(v___x_5660_);
lean_del_object(v___x_5650_);
goto v___jp_5657_;
}
else
{
lean_object* v_val_5680_; uint8_t v___x_5681_; 
v_val_5680_ = lean_ctor_get(v_val_5679_, 0);
v___x_5681_ = lean_unbox(v_val_5680_);
if (v___x_5681_ == 0)
{
lean_dec_ref(v___x_5660_);
lean_del_object(v___x_5650_);
goto v___jp_5657_;
}
else
{
uint8_t v___x_5682_; lean_object* v___x_5683_; 
v___x_5682_ = 0;
v___x_5683_ = l_Lean_Syntax_getRange_x3f(v_stx_5636_, v___x_5682_);
if (lean_obj_tag(v___x_5683_) == 0)
{
lean_object* v___x_5684_; 
lean_dec_ref(v___x_5660_);
lean_del_object(v___x_5650_);
v___x_5684_ = lean_box(0);
v___y_5653_ = v___x_5684_;
goto v___jp_5652_;
}
else
{
lean_object* v_val_5685_; 
v_val_5685_ = lean_ctor_get(v___x_5683_, 0);
lean_inc(v_val_5685_);
lean_dec_ref_known(v___x_5683_, 1);
if (v_snd_5638_ == 0)
{
lean_object* v_start_5686_; lean_object* v_stop_5687_; 
v_start_5686_ = lean_ctor_get(v_val_5685_, 0);
lean_inc(v_start_5686_);
v_stop_5687_ = lean_ctor_get(v_val_5685_, 1);
lean_inc(v_stop_5687_);
lean_dec(v_val_5685_);
v___y_5662_ = v_start_5686_;
v___y_5663_ = v_stop_5687_;
goto v___jp_5661_;
}
else
{
lean_object* v_start_5688_; lean_object* v_stop_5689_; lean_object* v___x_5690_; lean_object* v___x_5691_; 
v_start_5688_ = lean_ctor_get(v_val_5685_, 0);
lean_inc(v_start_5688_);
v_stop_5689_ = lean_ctor_get(v_val_5685_, 1);
lean_inc(v_stop_5689_);
lean_dec(v_val_5685_);
v___x_5690_ = lean_unsigned_to_nat(1u);
v___x_5691_ = lean_nat_add(v_stop_5689_, v___x_5690_);
lean_dec(v_stop_5689_);
v___y_5662_ = v_start_5688_;
v___y_5663_ = v___x_5691_;
goto v___jp_5661_;
}
}
}
}
}
}
}
}
v___jp_5652_:
{
lean_object* v___x_5654_; lean_object* v_items_5655_; 
lean_inc_ref(v_mkItem_5635_);
v___x_5654_ = lean_apply_3(v_mkItem_5635_, v_k_5643_, v_v_5644_, v___y_5653_);
v_items_5655_ = lean_array_push(v_a_5648_, v___x_5654_);
v_init_5641_ = v_items_5655_;
v_x_5642_ = v_r_5646_;
goto _start;
}
v___jp_5657_:
{
lean_object* v___x_5658_; 
v___x_5658_ = lean_box(0);
v___y_5653_ = v___x_5658_;
goto v___jp_5652_;
}
v___jp_5661_:
{
lean_object* v_toCommandContextInfo_5664_; lean_object* v_fileMap_5665_; lean_object* v___x_5666_; lean_object* v___x_5667_; lean_object* v_range_5668_; lean_object* v___x_5669_; lean_object* v___x_5671_; 
v_toCommandContextInfo_5664_ = lean_ctor_get(v_ctx_5637_, 0);
v_fileMap_5665_ = lean_ctor_get(v_toCommandContextInfo_5664_, 2);
lean_inc_ref_n(v_fileMap_5665_, 2);
v___x_5666_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5665_, v___y_5662_);
lean_dec(v___y_5662_);
v___x_5667_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5665_, v___y_5663_);
lean_dec(v___y_5663_);
v_range_5668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_range_5668_, 0, v___x_5666_);
lean_ctor_set(v_range_5668_, 1, v___x_5667_);
lean_inc_ref(v_range_5668_);
v___x_5669_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5669_, 0, v___x_5660_);
lean_ctor_set(v___x_5669_, 1, v_range_5668_);
lean_ctor_set(v___x_5669_, 2, v_range_5668_);
if (v_isShared_5651_ == 0)
{
lean_ctor_set(v___x_5650_, 0, v___x_5669_);
v___x_5671_ = v___x_5650_;
goto v_reusejp_5670_;
}
else
{
lean_object* v_reuseFailAlloc_5672_; 
v_reuseFailAlloc_5672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5672_, 0, v___x_5669_);
v___x_5671_ = v_reuseFailAlloc_5672_;
goto v_reusejp_5670_;
}
v_reusejp_5670_:
{
v___y_5653_ = v___x_5671_;
goto v___jp_5652_;
}
}
}
}
else
{
lean_object* v___x_5693_; 
lean_dec_ref(v_ctx_5637_);
lean_dec_ref(v_mkItem_5635_);
v___x_5693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5693_, 0, v_init_5641_);
return v___x_5693_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0___boxed(lean_object* v_mkItem_5694_, lean_object* v_stx_5695_, lean_object* v_ctx_5696_, lean_object* v_snd_5697_, lean_object* v_fst_5698_, lean_object* v_caps_5699_, lean_object* v_init_5700_, lean_object* v_x_5701_){
_start:
{
uint8_t v_snd_1523__boxed_5702_; lean_object* v_res_5703_; 
v_snd_1523__boxed_5702_ = lean_unbox(v_snd_5697_);
v_res_5703_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(v_mkItem_5694_, v_stx_5695_, v_ctx_5696_, v_snd_1523__boxed_5702_, v_fst_5698_, v_caps_5699_, v_init_5700_, v_x_5701_);
lean_dec_ref(v_caps_5699_);
lean_dec_ref(v_fst_5698_);
lean_dec(v_stx_5695_);
return v_res_5703_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0(lean_object* v_entries_5704_, lean_object* v_stx_5705_, lean_object* v_caps_5706_, lean_object* v_ctx_5707_, lean_object* v_mkItem_5708_){
_start:
{
lean_object* v_fst_5710_; uint8_t v_snd_5711_; uint8_t v___x_5715_; lean_object* v___x_5716_; 
v___x_5715_ = 0;
v___x_5716_ = l_Lean_Syntax_getSubstring_x3f(v_stx_5705_, v___x_5715_, v___x_5715_);
if (lean_obj_tag(v___x_5716_) == 0)
{
lean_object* v___x_5717_; 
v___x_5717_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v_fst_5710_ = v___x_5717_;
v_snd_5711_ = v___x_5715_;
goto v___jp_5709_;
}
else
{
lean_object* v_val_5718_; lean_object* v_str_5719_; lean_object* v_startPos_5720_; lean_object* v_stopPos_5721_; uint8_t v___y_5723_; uint8_t v___x_5725_; 
v_val_5718_ = lean_ctor_get(v___x_5716_, 0);
lean_inc(v_val_5718_);
lean_dec_ref_known(v___x_5716_, 1);
v_str_5719_ = lean_ctor_get(v_val_5718_, 0);
lean_inc_ref(v_str_5719_);
v_startPos_5720_ = lean_ctor_get(v_val_5718_, 1);
lean_inc(v_startPos_5720_);
v_stopPos_5721_ = lean_ctor_get(v_val_5718_, 2);
lean_inc(v_stopPos_5721_);
lean_dec(v_val_5718_);
v___x_5725_ = lean_string_utf8_at_end(v_str_5719_, v_stopPos_5721_);
if (v___x_5725_ == 0)
{
uint32_t v___x_5726_; uint32_t v___x_5727_; uint8_t v___x_5728_; 
v___x_5726_ = lean_string_utf8_get(v_str_5719_, v_stopPos_5721_);
v___x_5727_ = 46;
v___x_5728_ = lean_uint32_dec_eq(v___x_5726_, v___x_5727_);
if (v___x_5728_ == 0)
{
v___y_5723_ = v___x_5728_;
goto v___jp_5722_;
}
else
{
lean_object* v___x_5729_; lean_object* v___x_5730_; lean_object* v___x_5731_; 
v___x_5729_ = lean_string_utf8_extract(v_str_5719_, v_startPos_5720_, v_stopPos_5721_);
lean_dec(v_stopPos_5721_);
lean_dec(v_startPos_5720_);
lean_dec_ref(v_str_5719_);
v___x_5730_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0));
v___x_5731_ = lean_string_append(v___x_5729_, v___x_5730_);
v_fst_5710_ = v___x_5731_;
v_snd_5711_ = v___x_5728_;
goto v___jp_5709_;
}
}
else
{
v___y_5723_ = v___x_5715_;
goto v___jp_5722_;
}
v___jp_5722_:
{
lean_object* v___x_5724_; 
v___x_5724_ = lean_string_utf8_extract(v_str_5719_, v_startPos_5720_, v_stopPos_5721_);
lean_dec(v_stopPos_5721_);
lean_dec(v_startPos_5720_);
lean_dec_ref(v_str_5719_);
v_fst_5710_ = v___x_5724_;
v_snd_5711_ = v___y_5723_;
goto v___jp_5709_;
}
}
v___jp_5709_:
{
lean_object* v_items_5712_; lean_object* v___x_5713_; lean_object* v_a_5714_; 
v_items_5712_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0));
v___x_5713_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(v_mkItem_5708_, v_stx_5705_, v_ctx_5707_, v_snd_5711_, v_fst_5710_, v_caps_5706_, v_items_5712_, v_entries_5704_);
lean_dec_ref(v_fst_5710_);
v_a_5714_ = lean_ctor_get(v___x_5713_, 0);
lean_inc(v_a_5714_);
lean_dec_ref(v___x_5713_);
return v_a_5714_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0___boxed(lean_object* v_entries_5732_, lean_object* v_stx_5733_, lean_object* v_caps_5734_, lean_object* v_ctx_5735_, lean_object* v_mkItem_5736_){
_start:
{
lean_object* v_res_5737_; 
v_res_5737_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0(v_entries_5732_, v_stx_5733_, v_caps_5734_, v_ctx_5735_, v_mkItem_5736_);
lean_dec_ref(v_caps_5734_);
lean_dec(v_stx_5733_);
return v_res_5737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__1(lean_object* v_completionInfoPos_5738_, lean_object* v_uri_5739_, lean_object* v_pos_5740_, lean_object* v_stx_5741_, lean_object* v_caps_5742_, lean_object* v_ctx_5743_, lean_object* v___y_5744_, lean_object* v___y_5745_, lean_object* v___y_5746_, lean_object* v___y_5747_){
_start:
{
lean_object* v_ref_5749_; lean_object* v___x_5750_; 
v_ref_5749_ = lean_ctor_get(v___y_5746_, 2);
v___x_5750_ = l_Lean_getOptionDecls();
if (lean_obj_tag(v___x_5750_) == 0)
{
lean_object* v_a_5751_; lean_object* v___x_5753_; uint8_t v_isShared_5754_; uint8_t v_isSharedCheck_5763_; 
v_a_5751_ = lean_ctor_get(v___x_5750_, 0);
v_isSharedCheck_5763_ = !lean_is_exclusive(v___x_5750_);
if (v_isSharedCheck_5763_ == 0)
{
v___x_5753_ = v___x_5750_;
v_isShared_5754_ = v_isSharedCheck_5763_;
goto v_resetjp_5752_;
}
else
{
lean_inc(v_a_5751_);
lean_dec(v___x_5750_);
v___x_5753_ = lean_box(0);
v_isShared_5754_ = v_isSharedCheck_5763_;
goto v_resetjp_5752_;
}
v_resetjp_5752_:
{
lean_object* v___x_5755_; lean_object* v___f_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5761_; 
v___x_5755_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5746_);
v___f_5756_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_optionCompletion___lam__0___boxed), 7, 4);
lean_closure_set(v___f_5756_, 0, v___x_5755_);
lean_closure_set(v___f_5756_, 1, v_completionInfoPos_5738_);
lean_closure_set(v___f_5756_, 2, v_uri_5739_);
lean_closure_set(v___f_5756_, 3, v_pos_5740_);
v___x_5757_ = lean_unsigned_to_nat(1u);
v___x_5758_ = l_Lean_Syntax_getArg(v_stx_5741_, v___x_5757_);
v___x_5759_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0(v_a_5751_, v___x_5758_, v_caps_5742_, v_ctx_5743_, v___f_5756_);
lean_dec(v___x_5758_);
if (v_isShared_5754_ == 0)
{
lean_ctor_set(v___x_5753_, 0, v___x_5759_);
v___x_5761_ = v___x_5753_;
goto v_reusejp_5760_;
}
else
{
lean_object* v_reuseFailAlloc_5762_; 
v_reuseFailAlloc_5762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5762_, 0, v___x_5759_);
v___x_5761_ = v_reuseFailAlloc_5762_;
goto v_reusejp_5760_;
}
v_reusejp_5760_:
{
return v___x_5761_;
}
}
}
else
{
lean_object* v_a_5764_; lean_object* v___x_5766_; uint8_t v_isShared_5767_; uint8_t v_isSharedCheck_5775_; 
lean_dec_ref(v_ctx_5743_);
lean_dec_ref(v_pos_5740_);
lean_dec_ref(v_uri_5739_);
lean_dec(v_completionInfoPos_5738_);
v_a_5764_ = lean_ctor_get(v___x_5750_, 0);
v_isSharedCheck_5775_ = !lean_is_exclusive(v___x_5750_);
if (v_isSharedCheck_5775_ == 0)
{
v___x_5766_ = v___x_5750_;
v_isShared_5767_ = v_isSharedCheck_5775_;
goto v_resetjp_5765_;
}
else
{
lean_inc(v_a_5764_);
lean_dec(v___x_5750_);
v___x_5766_ = lean_box(0);
v_isShared_5767_ = v_isSharedCheck_5775_;
goto v_resetjp_5765_;
}
v_resetjp_5765_:
{
lean_object* v___x_5768_; lean_object* v___x_5769_; lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5773_; 
v___x_5768_ = lean_io_error_to_string(v_a_5764_);
v___x_5769_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5769_, 0, v___x_5768_);
v___x_5770_ = l_Lean_MessageData_ofFormat(v___x_5769_);
lean_inc(v_ref_5749_);
v___x_5771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5771_, 0, v_ref_5749_);
lean_ctor_set(v___x_5771_, 1, v___x_5770_);
if (v_isShared_5767_ == 0)
{
lean_ctor_set(v___x_5766_, 0, v___x_5771_);
v___x_5773_ = v___x_5766_;
goto v_reusejp_5772_;
}
else
{
lean_object* v_reuseFailAlloc_5774_; 
v_reuseFailAlloc_5774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5774_, 0, v___x_5771_);
v___x_5773_ = v_reuseFailAlloc_5774_;
goto v_reusejp_5772_;
}
v_reusejp_5772_:
{
return v___x_5773_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__1___boxed(lean_object* v_completionInfoPos_5776_, lean_object* v_uri_5777_, lean_object* v_pos_5778_, lean_object* v_stx_5779_, lean_object* v_caps_5780_, lean_object* v_ctx_5781_, lean_object* v___y_5782_, lean_object* v___y_5783_, lean_object* v___y_5784_, lean_object* v___y_5785_, lean_object* v___y_5786_){
_start:
{
lean_object* v_res_5787_; 
v_res_5787_ = l_Lean_Server_Completion_optionCompletion___lam__1(v_completionInfoPos_5776_, v_uri_5777_, v_pos_5778_, v_stx_5779_, v_caps_5780_, v_ctx_5781_, v___y_5782_, v___y_5783_, v___y_5784_, v___y_5785_);
lean_dec(v___y_5785_);
lean_dec_ref(v___y_5784_);
lean_dec(v___y_5783_);
lean_dec_ref(v___y_5782_);
lean_dec_ref(v_caps_5780_);
lean_dec(v_stx_5779_);
return v_res_5787_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__0(void){
_start:
{
lean_object* v___x_5788_; 
v___x_5788_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_5788_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__1(void){
_start:
{
lean_object* v___x_5789_; lean_object* v___x_5790_; 
v___x_5789_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__0, &l_Lean_Server_Completion_optionCompletion___closed__0_once, _init_l_Lean_Server_Completion_optionCompletion___closed__0);
v___x_5790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5790_, 0, v___x_5789_);
return v___x_5790_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__2(void){
_start:
{
lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; 
v___x_5791_ = lean_unsigned_to_nat(32u);
v___x_5792_ = lean_mk_empty_array_with_capacity(v___x_5791_);
v___x_5793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5793_, 0, v___x_5792_);
return v___x_5793_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__3(void){
_start:
{
size_t v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; 
v___x_5794_ = ((size_t)5ULL);
v___x_5795_ = lean_unsigned_to_nat(0u);
v___x_5796_ = lean_unsigned_to_nat(32u);
v___x_5797_ = lean_mk_empty_array_with_capacity(v___x_5796_);
v___x_5798_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__2, &l_Lean_Server_Completion_optionCompletion___closed__2_once, _init_l_Lean_Server_Completion_optionCompletion___closed__2);
v___x_5799_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_5799_, 0, v___x_5798_);
lean_ctor_set(v___x_5799_, 1, v___x_5797_);
lean_ctor_set(v___x_5799_, 2, v___x_5795_);
lean_ctor_set(v___x_5799_, 3, v___x_5795_);
lean_ctor_set_usize(v___x_5799_, 4, v___x_5794_);
return v___x_5799_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__4(void){
_start:
{
lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; lean_object* v___x_5803_; 
v___x_5800_ = lean_box(1);
v___x_5801_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__3, &l_Lean_Server_Completion_optionCompletion___closed__3_once, _init_l_Lean_Server_Completion_optionCompletion___closed__3);
v___x_5802_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__1, &l_Lean_Server_Completion_optionCompletion___closed__1_once, _init_l_Lean_Server_Completion_optionCompletion___closed__1);
v___x_5803_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5803_, 0, v___x_5802_);
lean_ctor_set(v___x_5803_, 1, v___x_5801_);
lean_ctor_set(v___x_5803_, 2, v___x_5800_);
return v___x_5803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion(lean_object* v_uri_5804_, lean_object* v_pos_5805_, lean_object* v_completionInfoPos_5806_, lean_object* v_ctx_5807_, lean_object* v_stx_5808_, lean_object* v_caps_5809_){
_start:
{
lean_object* v___f_5811_; lean_object* v___x_5812_; lean_object* v___x_5813_; 
lean_inc_ref(v_ctx_5807_);
v___f_5811_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_optionCompletion___lam__1___boxed), 11, 6);
lean_closure_set(v___f_5811_, 0, v_completionInfoPos_5806_);
lean_closure_set(v___f_5811_, 1, v_uri_5804_);
lean_closure_set(v___f_5811_, 2, v_pos_5805_);
lean_closure_set(v___f_5811_, 3, v_stx_5808_);
lean_closure_set(v___f_5811_, 4, v_caps_5809_);
lean_closure_set(v___f_5811_, 5, v_ctx_5807_);
v___x_5812_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__4, &l_Lean_Server_Completion_optionCompletion___closed__4_once, _init_l_Lean_Server_Completion_optionCompletion___closed__4);
v___x_5813_ = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_5807_, v___x_5812_, v___f_5811_);
return v___x_5813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___boxed(lean_object* v_uri_5814_, lean_object* v_pos_5815_, lean_object* v_completionInfoPos_5816_, lean_object* v_ctx_5817_, lean_object* v_stx_5818_, lean_object* v_caps_5819_, lean_object* v_a_5820_){
_start:
{
lean_object* v_res_5821_; 
v_res_5821_ = l_Lean_Server_Completion_optionCompletion(v_uri_5814_, v_pos_5815_, v_completionInfoPos_5816_, v_ctx_5817_, v_stx_5818_, v_caps_5819_);
return v_res_5821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0(lean_object* v_completionInfoPos_5831_, lean_object* v_uri_5832_, lean_object* v_pos_5833_, lean_object* v_name_5834_, lean_object* v_explan_5835_, lean_object* v_textEdit_x3f_5836_){
_start:
{
lean_object* v_metadata_5837_; lean_object* v_removedVersion_x3f_5838_; uint8_t v___x_5839_; lean_object* v___x_5840_; lean_object* v___x_5841_; uint8_t v___x_5842_; lean_object* v___x_5843_; lean_object* v___x_5844_; lean_object* v___x_5845_; lean_object* v___x_5846_; lean_object* v___x_5847_; lean_object* v___x_5848_; lean_object* v___x_5849_; lean_object* v___x_5850_; 
v_metadata_5837_ = lean_ctor_get(v_explan_5835_, 1);
v_removedVersion_x3f_5838_ = lean_ctor_get(v_metadata_5837_, 2);
v___x_5839_ = 1;
v___x_5840_ = l_Lean_Name_toString(v_name_5834_, v___x_5839_);
v___x_5841_ = ((lean_object*)(l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__1));
v___x_5842_ = 1;
v___x_5843_ = l_Lean_ErrorExplanation_summaryWithSeverity(v_explan_5835_);
v___x_5844_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5844_, 0, v___x_5843_);
lean_ctor_set_uint8(v___x_5844_, sizeof(void*)*1, v___x_5842_);
v___x_5845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5845_, 0, v___x_5844_);
v___x_5846_ = ((lean_object*)(l_Lean_Server_Completion_optionCompletion___lam__0___closed__2));
v___x_5847_ = lean_box(0);
v___x_5848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5848_, 0, v_completionInfoPos_5831_);
v___x_5849_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5849_, 0, v_uri_5832_);
lean_ctor_set(v___x_5849_, 1, v_pos_5833_);
lean_ctor_set(v___x_5849_, 2, v___x_5848_);
lean_ctor_set(v___x_5849_, 3, v___x_5847_);
v___x_5850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5850_, 0, v___x_5849_);
if (lean_obj_tag(v_removedVersion_x3f_5838_) == 0)
{
lean_object* v___x_5851_; 
v___x_5851_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_5851_, 0, v___x_5840_);
lean_ctor_set(v___x_5851_, 1, v___x_5841_);
lean_ctor_set(v___x_5851_, 2, v___x_5845_);
lean_ctor_set(v___x_5851_, 3, v___x_5846_);
lean_ctor_set(v___x_5851_, 4, v_textEdit_x3f_5836_);
lean_ctor_set(v___x_5851_, 5, v___x_5847_);
lean_ctor_set(v___x_5851_, 6, v___x_5850_);
lean_ctor_set(v___x_5851_, 7, v___x_5847_);
return v___x_5851_;
}
else
{
lean_object* v___x_5852_; lean_object* v___x_5853_; 
v___x_5852_ = ((lean_object*)(l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__3));
v___x_5853_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_5853_, 0, v___x_5840_);
lean_ctor_set(v___x_5853_, 1, v___x_5841_);
lean_ctor_set(v___x_5853_, 2, v___x_5845_);
lean_ctor_set(v___x_5853_, 3, v___x_5846_);
lean_ctor_set(v___x_5853_, 4, v_textEdit_x3f_5836_);
lean_ctor_set(v___x_5853_, 5, v___x_5847_);
lean_ctor_set(v___x_5853_, 6, v___x_5850_);
lean_ctor_set(v___x_5853_, 7, v___x_5852_);
return v___x_5853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0___boxed(lean_object* v_completionInfoPos_5854_, lean_object* v_uri_5855_, lean_object* v_pos_5856_, lean_object* v_name_5857_, lean_object* v_explan_5858_, lean_object* v_textEdit_x3f_5859_){
_start:
{
lean_object* v_res_5860_; 
v_res_5860_ = l_Lean_Server_Completion_errorNameCompletion___lam__0(v_completionInfoPos_5854_, v_uri_5855_, v_pos_5856_, v_name_5857_, v_explan_5858_, v_textEdit_x3f_5859_);
lean_dec_ref(v_explan_5858_);
return v_res_5860_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(lean_object* v_init_5861_, lean_object* v_x_5862_){
_start:
{
if (lean_obj_tag(v_x_5862_) == 0)
{
lean_object* v_k_5863_; lean_object* v_v_5864_; lean_object* v_l_5865_; lean_object* v_r_5866_; lean_object* v___x_5867_; lean_object* v___x_5868_; lean_object* v___x_5869_; 
v_k_5863_ = lean_ctor_get(v_x_5862_, 1);
v_v_5864_ = lean_ctor_get(v_x_5862_, 2);
v_l_5865_ = lean_ctor_get(v_x_5862_, 3);
v_r_5866_ = lean_ctor_get(v_x_5862_, 4);
v___x_5867_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(v_init_5861_, v_l_5865_);
lean_inc(v_v_5864_);
lean_inc(v_k_5863_);
v___x_5868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5868_, 0, v_k_5863_);
lean_ctor_set(v___x_5868_, 1, v_v_5864_);
v___x_5869_ = lean_array_push(v___x_5867_, v___x_5868_);
v_init_5861_ = v___x_5869_;
v_x_5862_ = v_r_5866_;
goto _start;
}
else
{
return v_init_5861_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1___boxed(lean_object* v_init_5871_, lean_object* v_x_5872_){
_start:
{
lean_object* v_res_5873_; 
v_res_5873_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(v_init_5871_, v_x_5872_);
lean_dec(v_x_5872_);
return v_res_5873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___redArg(lean_object* v_hi_5874_, lean_object* v_pivot_5875_, lean_object* v_as_5876_, lean_object* v_i_5877_, lean_object* v_k_5878_){
_start:
{
uint8_t v___x_5879_; 
v___x_5879_ = lean_nat_dec_lt(v_k_5878_, v_hi_5874_);
if (v___x_5879_ == 0)
{
lean_object* v___x_5880_; lean_object* v___x_5881_; 
lean_dec(v_k_5878_);
lean_dec_ref(v_pivot_5875_);
v___x_5880_ = lean_array_fswap(v_as_5876_, v_i_5877_, v_hi_5874_);
v___x_5881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5881_, 0, v_i_5877_);
lean_ctor_set(v___x_5881_, 1, v___x_5880_);
return v___x_5881_;
}
else
{
lean_object* v___x_5882_; lean_object* v_fst_5883_; lean_object* v_fst_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; uint8_t v___x_5887_; 
v___x_5882_ = lean_array_fget_borrowed(v_as_5876_, v_k_5878_);
v_fst_5883_ = lean_ctor_get(v___x_5882_, 0);
v_fst_5884_ = lean_ctor_get(v_pivot_5875_, 0);
lean_inc(v_fst_5883_);
v___x_5885_ = l_Lean_Name_toString(v_fst_5883_, v___x_5879_);
lean_inc(v_fst_5884_);
v___x_5886_ = l_Lean_Name_toString(v_fst_5884_, v___x_5879_);
v___x_5887_ = lean_string_dec_lt(v___x_5885_, v___x_5886_);
lean_dec_ref(v___x_5886_);
lean_dec_ref(v___x_5885_);
if (v___x_5887_ == 0)
{
lean_object* v___x_5888_; lean_object* v___x_5889_; 
v___x_5888_ = lean_unsigned_to_nat(1u);
v___x_5889_ = lean_nat_add(v_k_5878_, v___x_5888_);
lean_dec(v_k_5878_);
v_k_5878_ = v___x_5889_;
goto _start;
}
else
{
lean_object* v___x_5891_; lean_object* v___x_5892_; lean_object* v___x_5893_; lean_object* v___x_5894_; 
v___x_5891_ = lean_array_fswap(v_as_5876_, v_i_5877_, v_k_5878_);
v___x_5892_ = lean_unsigned_to_nat(1u);
v___x_5893_ = lean_nat_add(v_i_5877_, v___x_5892_);
lean_dec(v_i_5877_);
v___x_5894_ = lean_nat_add(v_k_5878_, v___x_5892_);
lean_dec(v_k_5878_);
v_as_5876_ = v___x_5891_;
v_i_5877_ = v___x_5893_;
v_k_5878_ = v___x_5894_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_hi_5896_, lean_object* v_pivot_5897_, lean_object* v_as_5898_, lean_object* v_i_5899_, lean_object* v_k_5900_){
_start:
{
lean_object* v_res_5901_; 
v_res_5901_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___redArg(v_hi_5896_, v_pivot_5897_, v_as_5898_, v_i_5899_, v_k_5900_);
lean_dec(v_hi_5896_);
return v_res_5901_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(uint8_t v___x_5902_, lean_object* v_e_5903_, lean_object* v_e_x27_5904_){
_start:
{
lean_object* v_fst_5905_; lean_object* v_fst_5906_; lean_object* v___x_5907_; lean_object* v___x_5908_; uint8_t v___x_5909_; 
v_fst_5905_ = lean_ctor_get(v_e_5903_, 0);
lean_inc(v_fst_5905_);
lean_dec_ref(v_e_5903_);
v_fst_5906_ = lean_ctor_get(v_e_x27_5904_, 0);
lean_inc(v_fst_5906_);
lean_dec_ref(v_e_x27_5904_);
v___x_5907_ = l_Lean_Name_toString(v_fst_5905_, v___x_5902_);
v___x_5908_ = l_Lean_Name_toString(v_fst_5906_, v___x_5902_);
v___x_5909_ = lean_string_dec_lt(v___x_5907_, v___x_5908_);
lean_dec_ref(v___x_5908_);
lean_dec_ref(v___x_5907_);
return v___x_5909_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v___x_5910_, lean_object* v_e_5911_, lean_object* v_e_x27_5912_){
_start:
{
uint8_t v___x_1716__boxed_5913_; uint8_t v_res_5914_; lean_object* v_r_5915_; 
v___x_1716__boxed_5913_ = lean_unbox(v___x_5910_);
v_res_5914_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_1716__boxed_5913_, v_e_5911_, v_e_x27_5912_);
v_r_5915_ = lean_box(v_res_5914_);
return v_r_5915_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(lean_object* v_n_5916_, lean_object* v_as_5917_, lean_object* v_lo_5918_, lean_object* v_hi_5919_){
_start:
{
lean_object* v___y_5921_; uint8_t v___x_5931_; 
v___x_5931_ = lean_nat_dec_lt(v_lo_5918_, v_hi_5919_);
if (v___x_5931_ == 0)
{
lean_dec(v_lo_5918_);
return v_as_5917_;
}
else
{
lean_object* v___x_5932_; lean_object* v___x_5933_; lean_object* v_mid_5934_; lean_object* v___y_5936_; lean_object* v___y_5942_; lean_object* v___x_5947_; lean_object* v___x_5948_; uint8_t v___x_5949_; 
v___x_5932_ = lean_nat_add(v_lo_5918_, v_hi_5919_);
v___x_5933_ = lean_unsigned_to_nat(1u);
v_mid_5934_ = lean_nat_shiftr(v___x_5932_, v___x_5933_);
lean_dec(v___x_5932_);
v___x_5947_ = lean_array_fget_borrowed(v_as_5917_, v_mid_5934_);
v___x_5948_ = lean_array_fget_borrowed(v_as_5917_, v_lo_5918_);
lean_inc(v___x_5948_);
lean_inc(v___x_5947_);
v___x_5949_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_5931_, v___x_5947_, v___x_5948_);
if (v___x_5949_ == 0)
{
v___y_5942_ = v_as_5917_;
goto v___jp_5941_;
}
else
{
lean_object* v___x_5950_; 
v___x_5950_ = lean_array_fswap(v_as_5917_, v_lo_5918_, v_mid_5934_);
v___y_5942_ = v___x_5950_;
goto v___jp_5941_;
}
v___jp_5935_:
{
lean_object* v___x_5937_; lean_object* v___x_5938_; uint8_t v___x_5939_; 
v___x_5937_ = lean_array_fget_borrowed(v___y_5936_, v_mid_5934_);
v___x_5938_ = lean_array_fget_borrowed(v___y_5936_, v_hi_5919_);
lean_inc(v___x_5938_);
lean_inc(v___x_5937_);
v___x_5939_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_5931_, v___x_5937_, v___x_5938_);
if (v___x_5939_ == 0)
{
lean_dec(v_mid_5934_);
v___y_5921_ = v___y_5936_;
goto v___jp_5920_;
}
else
{
lean_object* v___x_5940_; 
v___x_5940_ = lean_array_fswap(v___y_5936_, v_mid_5934_, v_hi_5919_);
lean_dec(v_mid_5934_);
v___y_5921_ = v___x_5940_;
goto v___jp_5920_;
}
}
v___jp_5941_:
{
lean_object* v___x_5943_; lean_object* v___x_5944_; uint8_t v___x_5945_; 
v___x_5943_ = lean_array_fget_borrowed(v___y_5942_, v_hi_5919_);
v___x_5944_ = lean_array_fget_borrowed(v___y_5942_, v_lo_5918_);
lean_inc(v___x_5944_);
lean_inc(v___x_5943_);
v___x_5945_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_5931_, v___x_5943_, v___x_5944_);
if (v___x_5945_ == 0)
{
v___y_5936_ = v___y_5942_;
goto v___jp_5935_;
}
else
{
lean_object* v___x_5946_; 
v___x_5946_ = lean_array_fswap(v___y_5942_, v_lo_5918_, v_hi_5919_);
v___y_5936_ = v___x_5946_;
goto v___jp_5935_;
}
}
}
v___jp_5920_:
{
lean_object* v_pivot_5922_; lean_object* v___x_5923_; lean_object* v_fst_5924_; lean_object* v_snd_5925_; uint8_t v___x_5926_; 
v_pivot_5922_ = lean_array_fget(v___y_5921_, v_hi_5919_);
lean_inc_n(v_lo_5918_, 2);
v___x_5923_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___redArg(v_hi_5919_, v_pivot_5922_, v___y_5921_, v_lo_5918_, v_lo_5918_);
v_fst_5924_ = lean_ctor_get(v___x_5923_, 0);
lean_inc(v_fst_5924_);
v_snd_5925_ = lean_ctor_get(v___x_5923_, 1);
lean_inc(v_snd_5925_);
lean_dec_ref(v___x_5923_);
v___x_5926_ = lean_nat_dec_le(v_hi_5919_, v_fst_5924_);
if (v___x_5926_ == 0)
{
lean_object* v___x_5927_; lean_object* v___x_5928_; lean_object* v___x_5929_; 
v___x_5927_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(v_n_5916_, v_snd_5925_, v_lo_5918_, v_fst_5924_);
v___x_5928_ = lean_unsigned_to_nat(1u);
v___x_5929_ = lean_nat_add(v_fst_5924_, v___x_5928_);
lean_dec(v_fst_5924_);
v_as_5917_ = v___x_5927_;
v_lo_5918_ = v___x_5929_;
goto _start;
}
else
{
lean_dec(v_fst_5924_);
lean_dec(v_lo_5918_);
return v_snd_5925_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___boxed(lean_object* v_n_5951_, lean_object* v_as_5952_, lean_object* v_lo_5953_, lean_object* v_hi_5954_){
_start:
{
lean_object* v_res_5955_; 
v_res_5955_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(v_n_5951_, v_as_5952_, v_lo_5953_, v_hi_5954_);
lean_dec(v_hi_5954_);
lean_dec(v_n_5951_);
return v_res_5955_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(lean_object* v___y_5958_){
_start:
{
lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v_env_5962_; lean_object* v___x_5963_; lean_object* v_toEnvExtension_5964_; lean_object* v_asyncMode_5965_; lean_object* v___x_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; lean_object* v___x_5970_; lean_object* v___x_5971_; lean_object* v___y_5973_; lean_object* v___y_5974_; uint8_t v___x_5977_; 
v___x_5960_ = lean_box(1);
v___x_5961_ = lean_st_ref_get(v___y_5958_);
v_env_5962_ = lean_ctor_get(v___x_5961_, 0);
lean_inc_ref(v_env_5962_);
lean_dec(v___x_5961_);
v___x_5963_ = l_Lean_errorExplanationExt;
v_toEnvExtension_5964_ = lean_ctor_get(v___x_5963_, 0);
v_asyncMode_5965_ = lean_ctor_get(v_toEnvExtension_5964_, 2);
v___x_5966_ = lean_box(0);
v___x_5967_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_5960_, v___x_5963_, v_env_5962_, v_asyncMode_5965_, v___x_5966_);
v___x_5968_ = lean_unsigned_to_nat(0u);
v___x_5969_ = ((lean_object*)(l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__0));
v___x_5970_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(v___x_5969_, v___x_5967_);
lean_dec(v___x_5967_);
v___x_5971_ = lean_array_get_size(v___x_5970_);
v___x_5977_ = lean_nat_dec_eq(v___x_5971_, v___x_5968_);
if (v___x_5977_ == 0)
{
lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___y_5981_; uint8_t v___x_5983_; 
v___x_5978_ = lean_unsigned_to_nat(1u);
v___x_5979_ = lean_nat_sub(v___x_5971_, v___x_5978_);
v___x_5983_ = lean_nat_dec_le(v___x_5968_, v___x_5979_);
if (v___x_5983_ == 0)
{
lean_inc(v___x_5979_);
v___y_5981_ = v___x_5979_;
goto v___jp_5980_;
}
else
{
v___y_5981_ = v___x_5968_;
goto v___jp_5980_;
}
v___jp_5980_:
{
uint8_t v___x_5982_; 
v___x_5982_ = lean_nat_dec_le(v___y_5981_, v___x_5979_);
if (v___x_5982_ == 0)
{
lean_dec(v___x_5979_);
lean_inc(v___y_5981_);
v___y_5973_ = v___y_5981_;
v___y_5974_ = v___y_5981_;
goto v___jp_5972_;
}
else
{
v___y_5973_ = v___y_5981_;
v___y_5974_ = v___x_5979_;
goto v___jp_5972_;
}
}
}
else
{
lean_object* v___x_5984_; 
v___x_5984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5984_, 0, v___x_5970_);
return v___x_5984_;
}
v___jp_5972_:
{
lean_object* v___x_5975_; lean_object* v___x_5976_; 
v___x_5975_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(v___x_5971_, v___x_5970_, v___y_5973_, v___y_5974_);
lean_dec(v___y_5974_);
v___x_5976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5976_, 0, v___x_5975_);
return v___x_5976_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___boxed(lean_object* v___y_5985_, lean_object* v___y_5986_){
_start:
{
lean_object* v_res_5987_; 
v_res_5987_ = l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(v___y_5985_);
lean_dec(v___y_5985_);
return v_res_5987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3(lean_object* v_mkItem_5988_, lean_object* v_stx_5989_, lean_object* v_ctx_5990_, uint8_t v_snd_5991_, lean_object* v_fst_5992_, lean_object* v_caps_5993_, lean_object* v_as_5994_, size_t v_sz_5995_, size_t v_i_5996_, lean_object* v_b_5997_){
_start:
{
lean_object* v_a_5999_; uint8_t v___x_6003_; 
v___x_6003_ = lean_usize_dec_lt(v_i_5996_, v_sz_5995_);
if (v___x_6003_ == 0)
{
lean_dec_ref(v_ctx_5990_);
lean_dec_ref(v_mkItem_5988_);
return v_b_5997_;
}
else
{
lean_object* v_a_6004_; lean_object* v_fst_6005_; lean_object* v_snd_6006_; lean_object* v___x_6008_; uint8_t v_isShared_6009_; uint8_t v_isSharedCheck_6047_; 
v_a_6004_ = lean_array_uget(v_as_5994_, v_i_5996_);
v_fst_6005_ = lean_ctor_get(v_a_6004_, 0);
v_snd_6006_ = lean_ctor_get(v_a_6004_, 1);
v_isSharedCheck_6047_ = !lean_is_exclusive(v_a_6004_);
if (v_isSharedCheck_6047_ == 0)
{
v___x_6008_ = v_a_6004_;
v_isShared_6009_ = v_isSharedCheck_6047_;
goto v_resetjp_6007_;
}
else
{
lean_inc(v_snd_6006_);
lean_inc(v_fst_6005_);
lean_dec(v_a_6004_);
v___x_6008_ = lean_box(0);
v_isShared_6009_ = v_isSharedCheck_6047_;
goto v_resetjp_6007_;
}
v_resetjp_6007_:
{
lean_object* v___y_6011_; lean_object* v___x_6016_; lean_object* v___y_6018_; lean_object* v___y_6019_; uint8_t v___x_6029_; 
lean_inc(v_fst_6005_);
v___x_6016_ = l_Lean_Name_toString(v_fst_6005_, v___x_6003_);
v___x_6029_ = l_Lean_String_charactersIn(v_fst_5992_, v___x_6016_);
if (v___x_6029_ == 0)
{
lean_dec_ref(v___x_6016_);
lean_del_object(v___x_6008_);
lean_dec(v_snd_6006_);
lean_dec(v_fst_6005_);
v_a_5999_ = v_b_5997_;
goto v___jp_5998_;
}
else
{
lean_object* v_textDocument_x3f_6030_; 
v_textDocument_x3f_6030_ = lean_ctor_get(v_caps_5993_, 0);
if (lean_obj_tag(v_textDocument_x3f_6030_) == 0)
{
lean_dec_ref(v___x_6016_);
lean_del_object(v___x_6008_);
goto v___jp_6014_;
}
else
{
lean_object* v_val_6031_; lean_object* v_completion_x3f_6032_; 
v_val_6031_ = lean_ctor_get(v_textDocument_x3f_6030_, 0);
v_completion_x3f_6032_ = lean_ctor_get(v_val_6031_, 0);
if (lean_obj_tag(v_completion_x3f_6032_) == 0)
{
lean_dec_ref(v___x_6016_);
lean_del_object(v___x_6008_);
goto v___jp_6014_;
}
else
{
lean_object* v_val_6033_; 
v_val_6033_ = lean_ctor_get(v_completion_x3f_6032_, 0);
if (lean_obj_tag(v_val_6033_) == 0)
{
lean_dec_ref(v___x_6016_);
lean_del_object(v___x_6008_);
goto v___jp_6014_;
}
else
{
lean_object* v_val_6034_; 
v_val_6034_ = lean_ctor_get(v_val_6033_, 0);
if (lean_obj_tag(v_val_6034_) == 0)
{
lean_dec_ref(v___x_6016_);
lean_del_object(v___x_6008_);
goto v___jp_6014_;
}
else
{
lean_object* v_val_6035_; uint8_t v___x_6036_; 
v_val_6035_ = lean_ctor_get(v_val_6034_, 0);
v___x_6036_ = lean_unbox(v_val_6035_);
if (v___x_6036_ == 0)
{
lean_dec_ref(v___x_6016_);
lean_del_object(v___x_6008_);
goto v___jp_6014_;
}
else
{
uint8_t v___x_6037_; lean_object* v___x_6038_; 
v___x_6037_ = 0;
v___x_6038_ = l_Lean_Syntax_getRange_x3f(v_stx_5989_, v___x_6037_);
if (lean_obj_tag(v___x_6038_) == 0)
{
lean_object* v___x_6039_; 
lean_dec_ref(v___x_6016_);
lean_del_object(v___x_6008_);
v___x_6039_ = lean_box(0);
v___y_6011_ = v___x_6039_;
goto v___jp_6010_;
}
else
{
lean_object* v_val_6040_; 
v_val_6040_ = lean_ctor_get(v___x_6038_, 0);
lean_inc(v_val_6040_);
lean_dec_ref_known(v___x_6038_, 1);
if (v_snd_5991_ == 0)
{
lean_object* v_start_6041_; lean_object* v_stop_6042_; 
v_start_6041_ = lean_ctor_get(v_val_6040_, 0);
lean_inc(v_start_6041_);
v_stop_6042_ = lean_ctor_get(v_val_6040_, 1);
lean_inc(v_stop_6042_);
lean_dec(v_val_6040_);
v___y_6018_ = v_start_6041_;
v___y_6019_ = v_stop_6042_;
goto v___jp_6017_;
}
else
{
lean_object* v_start_6043_; lean_object* v_stop_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; 
v_start_6043_ = lean_ctor_get(v_val_6040_, 0);
lean_inc(v_start_6043_);
v_stop_6044_ = lean_ctor_get(v_val_6040_, 1);
lean_inc(v_stop_6044_);
lean_dec(v_val_6040_);
v___x_6045_ = lean_unsigned_to_nat(1u);
v___x_6046_ = lean_nat_add(v_stop_6044_, v___x_6045_);
lean_dec(v_stop_6044_);
v___y_6018_ = v_start_6043_;
v___y_6019_ = v___x_6046_;
goto v___jp_6017_;
}
}
}
}
}
}
}
}
v___jp_6010_:
{
lean_object* v___x_6012_; lean_object* v_items_6013_; 
lean_inc_ref(v_mkItem_5988_);
v___x_6012_ = lean_apply_3(v_mkItem_5988_, v_fst_6005_, v_snd_6006_, v___y_6011_);
v_items_6013_ = lean_array_push(v_b_5997_, v___x_6012_);
v_a_5999_ = v_items_6013_;
goto v___jp_5998_;
}
v___jp_6014_:
{
lean_object* v___x_6015_; 
v___x_6015_ = lean_box(0);
v___y_6011_ = v___x_6015_;
goto v___jp_6010_;
}
v___jp_6017_:
{
lean_object* v_toCommandContextInfo_6020_; lean_object* v_fileMap_6021_; lean_object* v___x_6022_; lean_object* v___x_6023_; lean_object* v_range_6025_; 
v_toCommandContextInfo_6020_ = lean_ctor_get(v_ctx_5990_, 0);
v_fileMap_6021_ = lean_ctor_get(v_toCommandContextInfo_6020_, 2);
lean_inc_ref_n(v_fileMap_6021_, 2);
v___x_6022_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_6021_, v___y_6018_);
lean_dec(v___y_6018_);
v___x_6023_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_6021_, v___y_6019_);
lean_dec(v___y_6019_);
if (v_isShared_6009_ == 0)
{
lean_ctor_set(v___x_6008_, 1, v___x_6023_);
lean_ctor_set(v___x_6008_, 0, v___x_6022_);
v_range_6025_ = v___x_6008_;
goto v_reusejp_6024_;
}
else
{
lean_object* v_reuseFailAlloc_6028_; 
v_reuseFailAlloc_6028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6028_, 0, v___x_6022_);
lean_ctor_set(v_reuseFailAlloc_6028_, 1, v___x_6023_);
v_range_6025_ = v_reuseFailAlloc_6028_;
goto v_reusejp_6024_;
}
v_reusejp_6024_:
{
lean_object* v___x_6026_; lean_object* v___x_6027_; 
lean_inc_ref(v_range_6025_);
v___x_6026_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6026_, 0, v___x_6016_);
lean_ctor_set(v___x_6026_, 1, v_range_6025_);
lean_ctor_set(v___x_6026_, 2, v_range_6025_);
v___x_6027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6027_, 0, v___x_6026_);
v___y_6011_ = v___x_6027_;
goto v___jp_6010_;
}
}
}
}
v___jp_5998_:
{
size_t v___x_6000_; size_t v___x_6001_; 
v___x_6000_ = ((size_t)1ULL);
v___x_6001_ = lean_usize_add(v_i_5996_, v___x_6000_);
v_i_5996_ = v___x_6001_;
v_b_5997_ = v_a_5999_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3___boxed(lean_object* v_mkItem_6048_, lean_object* v_stx_6049_, lean_object* v_ctx_6050_, lean_object* v_snd_6051_, lean_object* v_fst_6052_, lean_object* v_caps_6053_, lean_object* v_as_6054_, lean_object* v_sz_6055_, lean_object* v_i_6056_, lean_object* v_b_6057_){
_start:
{
uint8_t v_snd_1839__boxed_6058_; size_t v_sz_boxed_6059_; size_t v_i_boxed_6060_; lean_object* v_res_6061_; 
v_snd_1839__boxed_6058_ = lean_unbox(v_snd_6051_);
v_sz_boxed_6059_ = lean_unbox_usize(v_sz_6055_);
lean_dec(v_sz_6055_);
v_i_boxed_6060_ = lean_unbox_usize(v_i_6056_);
lean_dec(v_i_6056_);
v_res_6061_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3(v_mkItem_6048_, v_stx_6049_, v_ctx_6050_, v_snd_1839__boxed_6058_, v_fst_6052_, v_caps_6053_, v_as_6054_, v_sz_boxed_6059_, v_i_boxed_6060_, v_b_6057_);
lean_dec_ref(v_as_6054_);
lean_dec_ref(v_caps_6053_);
lean_dec_ref(v_fst_6052_);
lean_dec(v_stx_6049_);
return v_res_6061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1(lean_object* v_entries_6062_, lean_object* v_stx_6063_, lean_object* v_caps_6064_, lean_object* v_ctx_6065_, lean_object* v_mkItem_6066_){
_start:
{
lean_object* v_fst_6068_; uint8_t v_snd_6069_; uint8_t v___x_6074_; lean_object* v___x_6075_; 
v___x_6074_ = 0;
v___x_6075_ = l_Lean_Syntax_getSubstring_x3f(v_stx_6063_, v___x_6074_, v___x_6074_);
if (lean_obj_tag(v___x_6075_) == 0)
{
lean_object* v___x_6076_; 
v___x_6076_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v_fst_6068_ = v___x_6076_;
v_snd_6069_ = v___x_6074_;
goto v___jp_6067_;
}
else
{
lean_object* v_val_6077_; lean_object* v_str_6078_; lean_object* v_startPos_6079_; lean_object* v_stopPos_6080_; uint8_t v___y_6082_; uint8_t v___x_6084_; 
v_val_6077_ = lean_ctor_get(v___x_6075_, 0);
lean_inc(v_val_6077_);
lean_dec_ref_known(v___x_6075_, 1);
v_str_6078_ = lean_ctor_get(v_val_6077_, 0);
lean_inc_ref(v_str_6078_);
v_startPos_6079_ = lean_ctor_get(v_val_6077_, 1);
lean_inc(v_startPos_6079_);
v_stopPos_6080_ = lean_ctor_get(v_val_6077_, 2);
lean_inc(v_stopPos_6080_);
lean_dec(v_val_6077_);
v___x_6084_ = lean_string_utf8_at_end(v_str_6078_, v_stopPos_6080_);
if (v___x_6084_ == 0)
{
uint32_t v___x_6085_; uint32_t v___x_6086_; uint8_t v___x_6087_; 
v___x_6085_ = lean_string_utf8_get(v_str_6078_, v_stopPos_6080_);
v___x_6086_ = 46;
v___x_6087_ = lean_uint32_dec_eq(v___x_6085_, v___x_6086_);
if (v___x_6087_ == 0)
{
v___y_6082_ = v___x_6087_;
goto v___jp_6081_;
}
else
{
lean_object* v___x_6088_; lean_object* v___x_6089_; lean_object* v___x_6090_; 
v___x_6088_ = lean_string_utf8_extract(v_str_6078_, v_startPos_6079_, v_stopPos_6080_);
lean_dec(v_stopPos_6080_);
lean_dec(v_startPos_6079_);
lean_dec_ref(v_str_6078_);
v___x_6089_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0));
v___x_6090_ = lean_string_append(v___x_6088_, v___x_6089_);
v_fst_6068_ = v___x_6090_;
v_snd_6069_ = v___x_6087_;
goto v___jp_6067_;
}
}
else
{
v___y_6082_ = v___x_6074_;
goto v___jp_6081_;
}
v___jp_6081_:
{
lean_object* v___x_6083_; 
v___x_6083_ = lean_string_utf8_extract(v_str_6078_, v_startPos_6079_, v_stopPos_6080_);
lean_dec(v_stopPos_6080_);
lean_dec(v_startPos_6079_);
lean_dec_ref(v_str_6078_);
v_fst_6068_ = v___x_6083_;
v_snd_6069_ = v___y_6082_;
goto v___jp_6067_;
}
}
v___jp_6067_:
{
lean_object* v_items_6070_; size_t v_sz_6071_; size_t v___x_6072_; lean_object* v___x_6073_; 
v_items_6070_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0));
v_sz_6071_ = lean_array_size(v_entries_6062_);
v___x_6072_ = ((size_t)0ULL);
v___x_6073_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3(v_mkItem_6066_, v_stx_6063_, v_ctx_6065_, v_snd_6069_, v_fst_6068_, v_caps_6064_, v_entries_6062_, v_sz_6071_, v___x_6072_, v_items_6070_);
lean_dec_ref(v_fst_6068_);
return v___x_6073_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1___boxed(lean_object* v_entries_6091_, lean_object* v_stx_6092_, lean_object* v_caps_6093_, lean_object* v_ctx_6094_, lean_object* v_mkItem_6095_){
_start:
{
lean_object* v_res_6096_; 
v_res_6096_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1(v_entries_6091_, v_stx_6092_, v_caps_6093_, v_ctx_6094_, v_mkItem_6095_);
lean_dec_ref(v_caps_6093_);
lean_dec(v_stx_6092_);
lean_dec_ref(v_entries_6091_);
return v_res_6096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__1(lean_object* v_partialId_6097_, lean_object* v_caps_6098_, lean_object* v_ctx_6099_, lean_object* v___f_6100_, lean_object* v___y_6101_, lean_object* v___y_6102_, lean_object* v___y_6103_, lean_object* v___y_6104_){
_start:
{
lean_object* v___x_6106_; lean_object* v_a_6107_; lean_object* v___x_6109_; uint8_t v_isShared_6110_; uint8_t v_isSharedCheck_6115_; 
v___x_6106_ = l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(v___y_6104_);
v_a_6107_ = lean_ctor_get(v___x_6106_, 0);
v_isSharedCheck_6115_ = !lean_is_exclusive(v___x_6106_);
if (v_isSharedCheck_6115_ == 0)
{
v___x_6109_ = v___x_6106_;
v_isShared_6110_ = v_isSharedCheck_6115_;
goto v_resetjp_6108_;
}
else
{
lean_inc(v_a_6107_);
lean_dec(v___x_6106_);
v___x_6109_ = lean_box(0);
v_isShared_6110_ = v_isSharedCheck_6115_;
goto v_resetjp_6108_;
}
v_resetjp_6108_:
{
lean_object* v___x_6111_; lean_object* v___x_6113_; 
v___x_6111_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1(v_a_6107_, v_partialId_6097_, v_caps_6098_, v_ctx_6099_, v___f_6100_);
lean_dec(v_a_6107_);
if (v_isShared_6110_ == 0)
{
lean_ctor_set(v___x_6109_, 0, v___x_6111_);
v___x_6113_ = v___x_6109_;
goto v_reusejp_6112_;
}
else
{
lean_object* v_reuseFailAlloc_6114_; 
v_reuseFailAlloc_6114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6114_, 0, v___x_6111_);
v___x_6113_ = v_reuseFailAlloc_6114_;
goto v_reusejp_6112_;
}
v_reusejp_6112_:
{
return v___x_6113_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__1___boxed(lean_object* v_partialId_6116_, lean_object* v_caps_6117_, lean_object* v_ctx_6118_, lean_object* v___f_6119_, lean_object* v___y_6120_, lean_object* v___y_6121_, lean_object* v___y_6122_, lean_object* v___y_6123_, lean_object* v___y_6124_){
_start:
{
lean_object* v_res_6125_; 
v_res_6125_ = l_Lean_Server_Completion_errorNameCompletion___lam__1(v_partialId_6116_, v_caps_6117_, v_ctx_6118_, v___f_6119_, v___y_6120_, v___y_6121_, v___y_6122_, v___y_6123_);
lean_dec(v___y_6123_);
lean_dec_ref(v___y_6122_);
lean_dec(v___y_6121_);
lean_dec_ref(v___y_6120_);
lean_dec_ref(v_caps_6117_);
lean_dec(v_partialId_6116_);
return v_res_6125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion(lean_object* v_uri_6126_, lean_object* v_pos_6127_, lean_object* v_completionInfoPos_6128_, lean_object* v_ctx_6129_, lean_object* v_partialId_6130_, lean_object* v_caps_6131_){
_start:
{
lean_object* v___f_6133_; lean_object* v___f_6134_; lean_object* v___x_6135_; lean_object* v___x_6136_; lean_object* v___x_6137_; lean_object* v___x_6138_; 
v___f_6133_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_errorNameCompletion___lam__0___boxed), 6, 3);
lean_closure_set(v___f_6133_, 0, v_completionInfoPos_6128_);
lean_closure_set(v___f_6133_, 1, v_uri_6126_);
lean_closure_set(v___f_6133_, 2, v_pos_6127_);
lean_inc_ref(v_ctx_6129_);
v___f_6134_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_errorNameCompletion___lam__1___boxed), 9, 4);
lean_closure_set(v___f_6134_, 0, v_partialId_6130_);
lean_closure_set(v___f_6134_, 1, v_caps_6131_);
lean_closure_set(v___f_6134_, 2, v_ctx_6129_);
lean_closure_set(v___f_6134_, 3, v___f_6133_);
v___x_6135_ = lean_unsigned_to_nat(32u);
v___x_6136_ = lean_mk_empty_array_with_capacity(v___x_6135_);
lean_dec_ref(v___x_6136_);
v___x_6137_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__4, &l_Lean_Server_Completion_optionCompletion___closed__4_once, _init_l_Lean_Server_Completion_optionCompletion___closed__4);
v___x_6138_ = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_6129_, v___x_6137_, v___f_6134_);
return v___x_6138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___boxed(lean_object* v_uri_6139_, lean_object* v_pos_6140_, lean_object* v_completionInfoPos_6141_, lean_object* v_ctx_6142_, lean_object* v_partialId_6143_, lean_object* v_caps_6144_, lean_object* v_a_6145_){
_start:
{
lean_object* v_res_6146_; 
v_res_6146_ = l_Lean_Server_Completion_errorNameCompletion(v_uri_6139_, v_pos_6140_, v_completionInfoPos_6141_, v_ctx_6142_, v_partialId_6143_, v_caps_6144_);
return v_res_6146_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0(lean_object* v___y_6147_, lean_object* v___y_6148_, lean_object* v___y_6149_, lean_object* v___y_6150_){
_start:
{
lean_object* v___x_6152_; 
v___x_6152_ = l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(v___y_6150_);
return v___x_6152_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___boxed(lean_object* v___y_6153_, lean_object* v___y_6154_, lean_object* v___y_6155_, lean_object* v___y_6156_, lean_object* v___y_6157_){
_start:
{
lean_object* v_res_6158_; 
v_res_6158_ = l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0(v___y_6153_, v___y_6154_, v___y_6155_, v___y_6156_);
lean_dec(v___y_6156_);
lean_dec_ref(v___y_6155_);
lean_dec(v___y_6154_);
lean_dec_ref(v___y_6153_);
return v_res_6158_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0(lean_object* v_init_6159_, lean_object* v_t_6160_){
_start:
{
lean_object* v___x_6161_; 
v___x_6161_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(v_init_6159_, v_t_6160_);
return v___x_6161_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0___boxed(lean_object* v_init_6162_, lean_object* v_t_6163_){
_start:
{
lean_object* v_res_6164_; 
v_res_6164_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0(v_init_6162_, v_t_6163_);
lean_dec(v_t_6163_);
return v_res_6164_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1(lean_object* v_n_6165_, lean_object* v_as_6166_, lean_object* v_lo_6167_, lean_object* v_hi_6168_, lean_object* v_w_6169_, lean_object* v_hlo_6170_, lean_object* v_hhi_6171_){
_start:
{
lean_object* v___x_6172_; 
v___x_6172_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(v_n_6165_, v_as_6166_, v_lo_6167_, v_hi_6168_);
return v___x_6172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___boxed(lean_object* v_n_6173_, lean_object* v_as_6174_, lean_object* v_lo_6175_, lean_object* v_hi_6176_, lean_object* v_w_6177_, lean_object* v_hlo_6178_, lean_object* v_hhi_6179_){
_start:
{
lean_object* v_res_6180_; 
v_res_6180_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1(v_n_6173_, v_as_6174_, v_lo_6175_, v_hi_6176_, v_w_6177_, v_hlo_6178_, v_hhi_6179_);
lean_dec(v_hi_6176_);
lean_dec(v_n_6173_);
return v_res_6180_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3(lean_object* v_n_6181_, lean_object* v_lo_6182_, lean_object* v_hi_6183_, lean_object* v_hhi_6184_, lean_object* v_pivot_6185_, lean_object* v_as_6186_, lean_object* v_i_6187_, lean_object* v_k_6188_, lean_object* v_ilo_6189_, lean_object* v_ik_6190_, lean_object* v_w_6191_){
_start:
{
lean_object* v___x_6192_; 
v___x_6192_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___redArg(v_hi_6183_, v_pivot_6185_, v_as_6186_, v_i_6187_, v_k_6188_);
return v___x_6192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3___boxed(lean_object* v_n_6193_, lean_object* v_lo_6194_, lean_object* v_hi_6195_, lean_object* v_hhi_6196_, lean_object* v_pivot_6197_, lean_object* v_as_6198_, lean_object* v_i_6199_, lean_object* v_k_6200_, lean_object* v_ilo_6201_, lean_object* v_ik_6202_, lean_object* v_w_6203_){
_start:
{
lean_object* v_res_6204_; 
v_res_6204_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1_spec__3(v_n_6193_, v_lo_6194_, v_hi_6195_, v_hhi_6196_, v_pivot_6197_, v_as_6198_, v_i_6199_, v_k_6200_, v_ilo_6201_, v_ik_6202_, v_w_6203_);
lean_dec(v_hi_6195_);
lean_dec(v_lo_6194_);
lean_dec(v_n_6193_);
return v_res_6204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0(lean_object* v_completionInfoPos_6205_, lean_object* v_uri_6206_, lean_object* v_pos_6207_, size_t v_sz_6208_, size_t v_i_6209_, lean_object* v_bs_6210_){
_start:
{
uint8_t v___x_6211_; 
v___x_6211_ = lean_usize_dec_lt(v_i_6209_, v_sz_6208_);
if (v___x_6211_ == 0)
{
lean_dec_ref(v_pos_6207_);
lean_dec_ref(v_uri_6206_);
lean_dec(v_completionInfoPos_6205_);
return v_bs_6210_;
}
else
{
lean_object* v_v_6212_; lean_object* v_userName_6213_; lean_object* v_docString_6214_; lean_object* v___x_6215_; lean_object* v_bs_x27_6216_; lean_object* v___x_6217_; lean_object* v___y_6219_; 
v_v_6212_ = lean_array_uget_borrowed(v_bs_6210_, v_i_6209_);
v_userName_6213_ = lean_ctor_get(v_v_6212_, 1);
lean_inc_ref(v_userName_6213_);
v_docString_6214_ = lean_ctor_get(v_v_6212_, 3);
lean_inc(v_docString_6214_);
v___x_6215_ = lean_unsigned_to_nat(0u);
v_bs_x27_6216_ = lean_array_uset(v_bs_6210_, v_i_6209_, v___x_6215_);
v___x_6217_ = lean_box(0);
if (lean_obj_tag(v_docString_6214_) == 0)
{
v___y_6219_ = v___x_6217_;
goto v___jp_6218_;
}
else
{
lean_object* v_val_6229_; lean_object* v___x_6231_; uint8_t v_isShared_6232_; uint8_t v_isSharedCheck_6238_; 
v_val_6229_ = lean_ctor_get(v_docString_6214_, 0);
v_isSharedCheck_6238_ = !lean_is_exclusive(v_docString_6214_);
if (v_isSharedCheck_6238_ == 0)
{
v___x_6231_ = v_docString_6214_;
v_isShared_6232_ = v_isSharedCheck_6238_;
goto v_resetjp_6230_;
}
else
{
lean_inc(v_val_6229_);
lean_dec(v_docString_6214_);
v___x_6231_ = lean_box(0);
v_isShared_6232_ = v_isSharedCheck_6238_;
goto v_resetjp_6230_;
}
v_resetjp_6230_:
{
uint8_t v___x_6233_; lean_object* v___x_6234_; lean_object* v___x_6236_; 
v___x_6233_ = 1;
v___x_6234_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_6234_, 0, v_val_6229_);
lean_ctor_set_uint8(v___x_6234_, sizeof(void*)*1, v___x_6233_);
if (v_isShared_6232_ == 0)
{
lean_ctor_set(v___x_6231_, 0, v___x_6234_);
v___x_6236_ = v___x_6231_;
goto v_reusejp_6235_;
}
else
{
lean_object* v_reuseFailAlloc_6237_; 
v_reuseFailAlloc_6237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6237_, 0, v___x_6234_);
v___x_6236_ = v_reuseFailAlloc_6237_;
goto v_reusejp_6235_;
}
v_reusejp_6235_:
{
v___y_6219_ = v___x_6236_;
goto v___jp_6218_;
}
}
}
v___jp_6218_:
{
lean_object* v___x_6220_; lean_object* v___x_6221_; lean_object* v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; size_t v___x_6225_; size_t v___x_6226_; lean_object* v___x_6227_; 
v___x_6220_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2));
lean_inc(v_completionInfoPos_6205_);
v___x_6221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6221_, 0, v_completionInfoPos_6205_);
lean_inc_ref(v_pos_6207_);
lean_inc_ref(v_uri_6206_);
v___x_6222_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6222_, 0, v_uri_6206_);
lean_ctor_set(v___x_6222_, 1, v_pos_6207_);
lean_ctor_set(v___x_6222_, 2, v___x_6221_);
lean_ctor_set(v___x_6222_, 3, v___x_6217_);
v___x_6223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6223_, 0, v___x_6222_);
v___x_6224_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_6224_, 0, v_userName_6213_);
lean_ctor_set(v___x_6224_, 1, v___x_6217_);
lean_ctor_set(v___x_6224_, 2, v___y_6219_);
lean_ctor_set(v___x_6224_, 3, v___x_6220_);
lean_ctor_set(v___x_6224_, 4, v___x_6217_);
lean_ctor_set(v___x_6224_, 5, v___x_6217_);
lean_ctor_set(v___x_6224_, 6, v___x_6223_);
lean_ctor_set(v___x_6224_, 7, v___x_6217_);
v___x_6225_ = ((size_t)1ULL);
v___x_6226_ = lean_usize_add(v_i_6209_, v___x_6225_);
v___x_6227_ = lean_array_uset(v_bs_x27_6216_, v_i_6209_, v___x_6224_);
v_i_6209_ = v___x_6226_;
v_bs_6210_ = v___x_6227_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0___boxed(lean_object* v_completionInfoPos_6239_, lean_object* v_uri_6240_, lean_object* v_pos_6241_, lean_object* v_sz_6242_, lean_object* v_i_6243_, lean_object* v_bs_6244_){
_start:
{
size_t v_sz_boxed_6245_; size_t v_i_boxed_6246_; lean_object* v_res_6247_; 
v_sz_boxed_6245_ = lean_unbox_usize(v_sz_6242_);
lean_dec(v_sz_6242_);
v_i_boxed_6246_ = lean_unbox_usize(v_i_6243_);
lean_dec(v_i_6243_);
v_res_6247_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0(v_completionInfoPos_6239_, v_uri_6240_, v_pos_6241_, v_sz_boxed_6245_, v_i_boxed_6246_, v_bs_6244_);
return v_res_6247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___lam__0(uint8_t v___x_6248_, lean_object* v_completionInfoPos_6249_, lean_object* v_uri_6250_, lean_object* v_pos_6251_, lean_object* v___y_6252_, lean_object* v___y_6253_, lean_object* v___y_6254_, lean_object* v___y_6255_){
_start:
{
lean_object* v___x_6257_; 
v___x_6257_ = l_Lean_Elab_Tactic_Doc_allTacticDocs(v___x_6248_, v___y_6252_, v___y_6253_, v___y_6254_, v___y_6255_);
if (lean_obj_tag(v___x_6257_) == 0)
{
lean_object* v_a_6258_; lean_object* v___x_6260_; uint8_t v_isShared_6261_; uint8_t v_isSharedCheck_6268_; 
v_a_6258_ = lean_ctor_get(v___x_6257_, 0);
v_isSharedCheck_6268_ = !lean_is_exclusive(v___x_6257_);
if (v_isSharedCheck_6268_ == 0)
{
v___x_6260_ = v___x_6257_;
v_isShared_6261_ = v_isSharedCheck_6268_;
goto v_resetjp_6259_;
}
else
{
lean_inc(v_a_6258_);
lean_dec(v___x_6257_);
v___x_6260_ = lean_box(0);
v_isShared_6261_ = v_isSharedCheck_6268_;
goto v_resetjp_6259_;
}
v_resetjp_6259_:
{
size_t v_sz_6262_; size_t v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6266_; 
v_sz_6262_ = lean_array_size(v_a_6258_);
v___x_6263_ = ((size_t)0ULL);
v___x_6264_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0(v_completionInfoPos_6249_, v_uri_6250_, v_pos_6251_, v_sz_6262_, v___x_6263_, v_a_6258_);
if (v_isShared_6261_ == 0)
{
lean_ctor_set(v___x_6260_, 0, v___x_6264_);
v___x_6266_ = v___x_6260_;
goto v_reusejp_6265_;
}
else
{
lean_object* v_reuseFailAlloc_6267_; 
v_reuseFailAlloc_6267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6267_, 0, v___x_6264_);
v___x_6266_ = v_reuseFailAlloc_6267_;
goto v_reusejp_6265_;
}
v_reusejp_6265_:
{
return v___x_6266_;
}
}
}
else
{
lean_object* v_a_6269_; lean_object* v___x_6271_; uint8_t v_isShared_6272_; uint8_t v_isSharedCheck_6276_; 
lean_dec_ref(v_pos_6251_);
lean_dec_ref(v_uri_6250_);
lean_dec(v_completionInfoPos_6249_);
v_a_6269_ = lean_ctor_get(v___x_6257_, 0);
v_isSharedCheck_6276_ = !lean_is_exclusive(v___x_6257_);
if (v_isSharedCheck_6276_ == 0)
{
v___x_6271_ = v___x_6257_;
v_isShared_6272_ = v_isSharedCheck_6276_;
goto v_resetjp_6270_;
}
else
{
lean_inc(v_a_6269_);
lean_dec(v___x_6257_);
v___x_6271_ = lean_box(0);
v_isShared_6272_ = v_isSharedCheck_6276_;
goto v_resetjp_6270_;
}
v_resetjp_6270_:
{
lean_object* v___x_6274_; 
if (v_isShared_6272_ == 0)
{
v___x_6274_ = v___x_6271_;
goto v_reusejp_6273_;
}
else
{
lean_object* v_reuseFailAlloc_6275_; 
v_reuseFailAlloc_6275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6275_, 0, v_a_6269_);
v___x_6274_ = v_reuseFailAlloc_6275_;
goto v_reusejp_6273_;
}
v_reusejp_6273_:
{
return v___x_6274_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___lam__0___boxed(lean_object* v___x_6277_, lean_object* v_completionInfoPos_6278_, lean_object* v_uri_6279_, lean_object* v_pos_6280_, lean_object* v___y_6281_, lean_object* v___y_6282_, lean_object* v___y_6283_, lean_object* v___y_6284_, lean_object* v___y_6285_){
_start:
{
uint8_t v___x_494__boxed_6286_; lean_object* v_res_6287_; 
v___x_494__boxed_6286_ = lean_unbox(v___x_6277_);
v_res_6287_ = l_Lean_Server_Completion_tacticCompletion___lam__0(v___x_494__boxed_6286_, v_completionInfoPos_6278_, v_uri_6279_, v_pos_6280_, v___y_6281_, v___y_6282_, v___y_6283_, v___y_6284_);
lean_dec(v___y_6284_);
lean_dec_ref(v___y_6283_);
lean_dec(v___y_6282_);
lean_dec_ref(v___y_6281_);
return v_res_6287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion(lean_object* v_uri_6288_, lean_object* v_pos_6289_, lean_object* v_completionInfoPos_6290_, lean_object* v_ctx_6291_){
_start:
{
lean_object* v___x_6293_; uint8_t v___x_6294_; lean_object* v___x_6295_; lean_object* v___f_6296_; lean_object* v___x_6297_; 
v___x_6293_ = l_Lean_LocalContext_empty;
v___x_6294_ = 0;
v___x_6295_ = lean_box(v___x_6294_);
v___f_6296_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_tacticCompletion___lam__0___boxed), 9, 4);
lean_closure_set(v___f_6296_, 0, v___x_6295_);
lean_closure_set(v___f_6296_, 1, v_completionInfoPos_6290_);
lean_closure_set(v___f_6296_, 2, v_uri_6288_);
lean_closure_set(v___f_6296_, 3, v_pos_6289_);
v___x_6297_ = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_6291_, v___x_6293_, v___f_6296_);
return v___x_6297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___boxed(lean_object* v_uri_6298_, lean_object* v_pos_6299_, lean_object* v_completionInfoPos_6300_, lean_object* v_ctx_6301_, lean_object* v_a_6302_){
_start:
{
lean_object* v_res_6303_; 
v_res_6303_ = l_Lean_Server_Completion_tacticCompletion(v_uri_6298_, v_pos_6299_, v_completionInfoPos_6300_, v_ctx_6301_);
return v_res_6303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0___redArg(lean_object* v_a_6304_, lean_object* v_b_6305_){
_start:
{
lean_object* v_array_6306_; lean_object* v_start_6307_; lean_object* v_stop_6308_; lean_object* v___x_6310_; uint8_t v_isShared_6311_; uint8_t v_isSharedCheck_6321_; 
v_array_6306_ = lean_ctor_get(v_a_6304_, 0);
v_start_6307_ = lean_ctor_get(v_a_6304_, 1);
v_stop_6308_ = lean_ctor_get(v_a_6304_, 2);
v_isSharedCheck_6321_ = !lean_is_exclusive(v_a_6304_);
if (v_isSharedCheck_6321_ == 0)
{
v___x_6310_ = v_a_6304_;
v_isShared_6311_ = v_isSharedCheck_6321_;
goto v_resetjp_6309_;
}
else
{
lean_inc(v_stop_6308_);
lean_inc(v_start_6307_);
lean_inc(v_array_6306_);
lean_dec(v_a_6304_);
v___x_6310_ = lean_box(0);
v_isShared_6311_ = v_isSharedCheck_6321_;
goto v_resetjp_6309_;
}
v_resetjp_6309_:
{
uint8_t v___x_6312_; 
v___x_6312_ = lean_nat_dec_lt(v_start_6307_, v_stop_6308_);
if (v___x_6312_ == 0)
{
lean_del_object(v___x_6310_);
lean_dec(v_stop_6308_);
lean_dec(v_start_6307_);
lean_dec_ref(v_array_6306_);
return v_b_6305_;
}
else
{
lean_object* v___x_6313_; lean_object* v___x_6314_; lean_object* v___x_6316_; 
v___x_6313_ = lean_unsigned_to_nat(1u);
v___x_6314_ = lean_nat_add(v_start_6307_, v___x_6313_);
lean_inc_ref(v_array_6306_);
if (v_isShared_6311_ == 0)
{
lean_ctor_set(v___x_6310_, 1, v___x_6314_);
v___x_6316_ = v___x_6310_;
goto v_reusejp_6315_;
}
else
{
lean_object* v_reuseFailAlloc_6320_; 
v_reuseFailAlloc_6320_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6320_, 0, v_array_6306_);
lean_ctor_set(v_reuseFailAlloc_6320_, 1, v___x_6314_);
lean_ctor_set(v_reuseFailAlloc_6320_, 2, v_stop_6308_);
v___x_6316_ = v_reuseFailAlloc_6320_;
goto v_reusejp_6315_;
}
v_reusejp_6315_:
{
lean_object* v___x_6317_; lean_object* v___x_6318_; 
v___x_6317_ = lean_array_fget(v_array_6306_, v_start_6307_);
lean_dec(v_start_6307_);
lean_dec_ref(v_array_6306_);
v___x_6318_ = lean_array_push(v_b_6305_, v___x_6317_);
v_a_6304_ = v___x_6316_;
v_b_6305_ = v___x_6318_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate(lean_object* v_scopeNames_6324_, lean_object* v_idx_6325_){
_start:
{
lean_object* v___x_6326_; lean_object* v___x_6327_; lean_object* v___x_6328_; lean_object* v___x_6329_; lean_object* v___x_6330_; lean_object* v___x_6331_; lean_object* v___x_6332_; 
v___x_6326_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0));
v___x_6327_ = lean_array_get_size(v_scopeNames_6324_);
v___x_6328_ = l_Array_toSubarray___redArg(v_scopeNames_6324_, v_idx_6325_, v___x_6327_);
v___x_6329_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0));
v___x_6330_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0___redArg(v___x_6328_, v___x_6329_);
v___x_6331_ = lean_array_to_list(v___x_6330_);
v___x_6332_ = l_String_intercalate(v___x_6326_, v___x_6331_);
return v___x_6332_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0(lean_object* v_inst_6333_, lean_object* v_R_6334_, lean_object* v_a_6335_, lean_object* v_b_6336_){
_start:
{
lean_object* v___x_6337_; 
v___x_6337_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0___redArg(v_a_6335_, v_b_6336_);
return v___x_6337_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(lean_object* v_upperBound_6338_, lean_object* v_next_6339_, lean_object* v_scopeNames_6340_, lean_object* v_idComponents_6341_, lean_object* v_a_6342_, uint8_t v_b_6343_){
_start:
{
uint8_t v___x_6344_; 
v___x_6344_ = lean_nat_dec_lt(v_a_6342_, v_upperBound_6338_);
if (v___x_6344_ == 0)
{
lean_dec(v_a_6342_);
return v_b_6343_;
}
else
{
uint8_t v___x_6345_; lean_object* v___x_6346_; lean_object* v___x_6347_; uint8_t v___x_6348_; 
v___x_6345_ = 0;
v___x_6346_ = lean_nat_add(v_next_6339_, v_a_6342_);
v___x_6347_ = lean_array_get_size(v_scopeNames_6340_);
v___x_6348_ = lean_nat_dec_lt(v___x_6346_, v___x_6347_);
if (v___x_6348_ == 0)
{
lean_dec(v___x_6346_);
lean_dec(v_a_6342_);
return v___x_6345_;
}
else
{
lean_object* v___x_6349_; lean_object* v___x_6350_; lean_object* v___x_6351_; uint8_t v___x_6352_; 
v___x_6349_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v___x_6350_ = lean_array_fget_borrowed(v_scopeNames_6340_, v___x_6346_);
lean_dec(v___x_6346_);
v___x_6351_ = lean_array_get_borrowed(v___x_6349_, v_idComponents_6341_, v_a_6342_);
v___x_6352_ = lean_string_dec_eq(v___x_6351_, v___x_6350_);
if (v___x_6352_ == 0)
{
lean_dec(v_a_6342_);
return v___x_6345_;
}
else
{
lean_object* v___x_6353_; lean_object* v___x_6354_; 
v___x_6353_ = lean_unsigned_to_nat(1u);
v___x_6354_ = lean_nat_add(v_a_6342_, v___x_6353_);
lean_dec(v_a_6342_);
v_a_6342_ = v___x_6354_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg___boxed(lean_object* v_upperBound_6356_, lean_object* v_next_6357_, lean_object* v_scopeNames_6358_, lean_object* v_idComponents_6359_, lean_object* v_a_6360_, lean_object* v_b_6361_){
_start:
{
uint8_t v_b_boxed_6362_; uint8_t v_res_6363_; lean_object* v_r_6364_; 
v_b_boxed_6362_ = lean_unbox(v_b_6361_);
v_res_6363_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(v_upperBound_6356_, v_next_6357_, v_scopeNames_6358_, v_idComponents_6359_, v_a_6360_, v_b_boxed_6362_);
lean_dec_ref(v_idComponents_6359_);
lean_dec_ref(v_scopeNames_6358_);
lean_dec(v_next_6357_);
lean_dec(v_upperBound_6356_);
v_r_6364_ = lean_box(v_res_6363_);
return v_r_6364_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(lean_object* v_upperBound_6365_, lean_object* v_idComponents_6366_, lean_object* v_scopeNames_6367_, lean_object* v_a_6368_, lean_object* v_b_6369_){
_start:
{
lean_object* v_a_6371_; uint8_t v___x_6375_; 
v___x_6375_ = lean_nat_dec_lt(v_a_6368_, v_upperBound_6365_);
if (v___x_6375_ == 0)
{
lean_dec(v_a_6368_);
lean_dec_ref(v_scopeNames_6367_);
return v_b_6369_;
}
else
{
lean_object* v___x_6376_; lean_object* v___x_6377_; lean_object* v___x_6378_; uint8_t v___x_6379_; 
v___x_6376_ = lean_array_get_size(v_idComponents_6366_);
v___x_6377_ = lean_unsigned_to_nat(1u);
v___x_6378_ = lean_nat_sub(v___x_6376_, v___x_6377_);
v___x_6379_ = lean_nat_dec_lt(v___x_6378_, v___x_6376_);
if (v___x_6379_ == 0)
{
lean_object* v___x_6380_; lean_object* v___x_6381_; 
lean_dec(v___x_6378_);
lean_inc(v_a_6368_);
lean_inc_ref(v_scopeNames_6367_);
v___x_6380_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate(v_scopeNames_6367_, v_a_6368_);
v___x_6381_ = lean_array_push(v_b_6369_, v___x_6380_);
v_a_6371_ = v___x_6381_;
goto v___jp_6370_;
}
else
{
lean_object* v___x_6382_; lean_object* v___x_6383_; lean_object* v___x_6384_; uint8_t v___x_6385_; 
v___x_6382_ = lean_nat_add(v_a_6368_, v___x_6376_);
v___x_6383_ = lean_nat_sub(v___x_6382_, v___x_6377_);
lean_dec(v___x_6382_);
v___x_6384_ = lean_array_get_size(v_scopeNames_6367_);
v___x_6385_ = lean_nat_dec_lt(v___x_6383_, v___x_6384_);
if (v___x_6385_ == 0)
{
lean_dec(v___x_6383_);
lean_dec(v___x_6378_);
v_a_6371_ = v_b_6369_;
goto v___jp_6370_;
}
else
{
lean_object* v___x_6386_; lean_object* v___x_6387_; uint8_t v___x_6388_; 
v___x_6386_ = lean_array_fget_borrowed(v_idComponents_6366_, v___x_6378_);
v___x_6387_ = lean_array_fget_borrowed(v_scopeNames_6367_, v___x_6383_);
v___x_6388_ = l_Lean_String_charactersIn(v___x_6386_, v___x_6387_);
if (v___x_6388_ == 0)
{
lean_dec(v___x_6383_);
lean_dec(v___x_6378_);
v_a_6371_ = v_b_6369_;
goto v___jp_6370_;
}
else
{
lean_object* v___x_6389_; uint8_t v___x_6390_; 
v___x_6389_ = lean_unsigned_to_nat(0u);
v___x_6390_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(v___x_6378_, v_a_6368_, v_scopeNames_6367_, v_idComponents_6366_, v___x_6389_, v___x_6375_);
lean_dec(v___x_6378_);
if (v___x_6390_ == 0)
{
lean_dec(v___x_6383_);
v_a_6371_ = v_b_6369_;
goto v___jp_6370_;
}
else
{
lean_object* v___x_6391_; lean_object* v___x_6392_; 
lean_inc_ref(v_scopeNames_6367_);
v___x_6391_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate(v_scopeNames_6367_, v___x_6383_);
v___x_6392_ = lean_array_push(v_b_6369_, v___x_6391_);
v_a_6371_ = v___x_6392_;
goto v___jp_6370_;
}
}
}
}
}
v___jp_6370_:
{
lean_object* v___x_6372_; lean_object* v___x_6373_; 
v___x_6372_ = lean_unsigned_to_nat(1u);
v___x_6373_ = lean_nat_add(v_a_6368_, v___x_6372_);
lean_dec(v_a_6368_);
v_a_6368_ = v___x_6373_;
v_b_6369_ = v_a_6371_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg___boxed(lean_object* v_upperBound_6393_, lean_object* v_idComponents_6394_, lean_object* v_scopeNames_6395_, lean_object* v_a_6396_, lean_object* v_b_6397_){
_start:
{
lean_object* v_res_6398_; 
v_res_6398_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(v_upperBound_6393_, v_idComponents_6394_, v_scopeNames_6395_, v_a_6396_, v_b_6397_);
lean_dec_ref(v_idComponents_6394_);
lean_dec(v_upperBound_6393_);
return v_res_6398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates(lean_object* v_idComponents_6399_, lean_object* v_scopeNames_6400_){
_start:
{
lean_object* v___x_6401_; lean_object* v___x_6402_; lean_object* v_r_6403_; lean_object* v___x_6404_; 
v___x_6401_ = lean_unsigned_to_nat(0u);
v___x_6402_ = lean_array_get_size(v_scopeNames_6400_);
v_r_6403_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0));
v___x_6404_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(v___x_6402_, v_idComponents_6399_, v_scopeNames_6400_, v___x_6401_, v_r_6403_);
return v___x_6404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates___boxed(lean_object* v_idComponents_6405_, lean_object* v_scopeNames_6406_){
_start:
{
lean_object* v_res_6407_; 
v_res_6407_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates(v_idComponents_6405_, v_scopeNames_6406_);
lean_dec_ref(v_idComponents_6405_);
return v_res_6407_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0(lean_object* v_upperBound_6408_, lean_object* v_next_6409_, lean_object* v_scopeNames_6410_, lean_object* v_idComponents_6411_, lean_object* v_inst_6412_, lean_object* v_R_6413_, lean_object* v_a_6414_, uint8_t v_b_6415_, lean_object* v_c_6416_){
_start:
{
uint8_t v___x_6417_; 
v___x_6417_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(v_upperBound_6408_, v_next_6409_, v_scopeNames_6410_, v_idComponents_6411_, v_a_6414_, v_b_6415_);
return v___x_6417_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___boxed(lean_object* v_upperBound_6418_, lean_object* v_next_6419_, lean_object* v_scopeNames_6420_, lean_object* v_idComponents_6421_, lean_object* v_inst_6422_, lean_object* v_R_6423_, lean_object* v_a_6424_, lean_object* v_b_6425_, lean_object* v_c_6426_){
_start:
{
uint8_t v_b_boxed_6427_; uint8_t v_res_6428_; lean_object* v_r_6429_; 
v_b_boxed_6427_ = lean_unbox(v_b_6425_);
v_res_6428_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0(v_upperBound_6418_, v_next_6419_, v_scopeNames_6420_, v_idComponents_6421_, v_inst_6422_, v_R_6423_, v_a_6424_, v_b_boxed_6427_, v_c_6426_);
lean_dec_ref(v_idComponents_6421_);
lean_dec_ref(v_scopeNames_6420_);
lean_dec(v_next_6419_);
lean_dec(v_upperBound_6418_);
v_r_6429_ = lean_box(v_res_6428_);
return v_r_6429_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1(lean_object* v_upperBound_6430_, lean_object* v_idComponents_6431_, lean_object* v_scopeNames_6432_, lean_object* v_inst_6433_, lean_object* v_R_6434_, lean_object* v_a_6435_, lean_object* v_b_6436_, lean_object* v_c_6437_){
_start:
{
lean_object* v___x_6438_; 
v___x_6438_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(v_upperBound_6430_, v_idComponents_6431_, v_scopeNames_6432_, v_a_6435_, v_b_6436_);
return v___x_6438_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___boxed(lean_object* v_upperBound_6439_, lean_object* v_idComponents_6440_, lean_object* v_scopeNames_6441_, lean_object* v_inst_6442_, lean_object* v_R_6443_, lean_object* v_a_6444_, lean_object* v_b_6445_, lean_object* v_c_6446_){
_start:
{
lean_object* v_res_6447_; 
v_res_6447_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1(v_upperBound_6439_, v_idComponents_6440_, v_scopeNames_6441_, v_inst_6442_, v_R_6443_, v_a_6444_, v_b_6445_, v_c_6446_);
lean_dec_ref(v_idComponents_6440_);
lean_dec(v_upperBound_6439_);
return v_res_6447_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_Completion_endSectionCompletion___lam__0(lean_object* v_x_6448_){
_start:
{
lean_object* v___x_6449_; lean_object* v___x_6450_; uint8_t v___x_6451_; 
v___x_6449_ = lean_string_utf8_byte_size(v_x_6448_);
v___x_6450_ = lean_unsigned_to_nat(0u);
v___x_6451_ = lean_nat_dec_eq(v___x_6449_, v___x_6450_);
if (v___x_6451_ == 0)
{
uint8_t v___x_6452_; 
v___x_6452_ = 1;
return v___x_6452_;
}
else
{
uint8_t v___x_6453_; 
v___x_6453_ = 0;
return v___x_6453_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion___lam__0___boxed(lean_object* v_x_6454_){
_start:
{
uint8_t v_res_6455_; lean_object* v_r_6456_; 
v_res_6455_ = l_Lean_Server_Completion_endSectionCompletion___lam__0(v_x_6454_);
lean_dec_ref(v_x_6454_);
v_r_6456_ = lean_box(v_res_6455_);
return v_r_6456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1___redArg(lean_object* v_a_6457_, lean_object* v_b_6458_){
_start:
{
lean_object* v_revComponents_6459_; lean_object* v_pos_6460_; lean_object* v___x_6462_; uint8_t v_isShared_6463_; uint8_t v_isSharedCheck_6476_; 
v_revComponents_6459_ = lean_ctor_get(v_a_6457_, 0);
v_pos_6460_ = lean_ctor_get(v_a_6457_, 1);
v_isSharedCheck_6476_ = !lean_is_exclusive(v_a_6457_);
if (v_isSharedCheck_6476_ == 0)
{
v___x_6462_ = v_a_6457_;
v_isShared_6463_ = v_isSharedCheck_6476_;
goto v_resetjp_6461_;
}
else
{
lean_inc(v_pos_6460_);
lean_inc(v_revComponents_6459_);
lean_dec(v_a_6457_);
v___x_6462_ = lean_box(0);
v_isShared_6463_ = v_isSharedCheck_6476_;
goto v_resetjp_6461_;
}
v_resetjp_6461_:
{
lean_object* v_zero_6464_; uint8_t v_isZero_6465_; 
v_zero_6464_ = lean_unsigned_to_nat(0u);
v_isZero_6465_ = lean_nat_dec_eq(v_pos_6460_, v_zero_6464_);
if (v_isZero_6465_ == 1)
{
lean_del_object(v___x_6462_);
lean_dec(v_pos_6460_);
lean_dec_ref(v_revComponents_6459_);
return v_b_6458_;
}
else
{
lean_object* v_one_6466_; lean_object* v_n_6467_; lean_object* v___x_6469_; 
v_one_6466_ = lean_unsigned_to_nat(1u);
v_n_6467_ = lean_nat_sub(v_pos_6460_, v_one_6466_);
lean_dec(v_pos_6460_);
lean_inc(v_n_6467_);
lean_inc_ref(v_revComponents_6459_);
if (v_isShared_6463_ == 0)
{
lean_ctor_set(v___x_6462_, 1, v_n_6467_);
v___x_6469_ = v___x_6462_;
goto v_reusejp_6468_;
}
else
{
lean_object* v_reuseFailAlloc_6475_; 
v_reuseFailAlloc_6475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6475_, 0, v_revComponents_6459_);
lean_ctor_set(v_reuseFailAlloc_6475_, 1, v_n_6467_);
v___x_6469_ = v_reuseFailAlloc_6475_;
goto v_reusejp_6468_;
}
v_reusejp_6468_:
{
lean_object* v___x_6470_; uint8_t v___x_6471_; lean_object* v___x_6472_; lean_object* v___x_6473_; 
v___x_6470_ = lean_array_fget(v_revComponents_6459_, v_n_6467_);
lean_dec(v_n_6467_);
lean_dec_ref(v_revComponents_6459_);
v___x_6471_ = 1;
v___x_6472_ = l_Lean_Name_toString(v___x_6470_, v___x_6471_);
v___x_6473_ = lean_array_push(v_b_6458_, v___x_6472_);
v_a_6457_ = v___x_6469_;
v_b_6458_ = v___x_6473_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0(lean_object* v_completionInfoPos_6477_, lean_object* v_uri_6478_, lean_object* v_pos_6479_, size_t v_sz_6480_, size_t v_i_6481_, lean_object* v_bs_6482_){
_start:
{
uint8_t v___x_6483_; 
v___x_6483_ = lean_usize_dec_lt(v_i_6481_, v_sz_6480_);
if (v___x_6483_ == 0)
{
lean_dec_ref(v_pos_6479_);
lean_dec_ref(v_uri_6478_);
lean_dec(v_completionInfoPos_6477_);
return v_bs_6482_;
}
else
{
lean_object* v_v_6484_; lean_object* v___x_6485_; lean_object* v_bs_x27_6486_; lean_object* v___x_6487_; lean_object* v___x_6488_; lean_object* v___x_6489_; lean_object* v___x_6490_; lean_object* v___x_6491_; lean_object* v___x_6492_; size_t v___x_6493_; size_t v___x_6494_; lean_object* v___x_6495_; 
v_v_6484_ = lean_array_uget(v_bs_6482_, v_i_6481_);
v___x_6485_ = lean_unsigned_to_nat(0u);
v_bs_x27_6486_ = lean_array_uset(v_bs_6482_, v_i_6481_, v___x_6485_);
v___x_6487_ = lean_box(0);
v___x_6488_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2));
lean_inc(v_completionInfoPos_6477_);
v___x_6489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6489_, 0, v_completionInfoPos_6477_);
lean_inc_ref(v_pos_6479_);
lean_inc_ref(v_uri_6478_);
v___x_6490_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6490_, 0, v_uri_6478_);
lean_ctor_set(v___x_6490_, 1, v_pos_6479_);
lean_ctor_set(v___x_6490_, 2, v___x_6489_);
lean_ctor_set(v___x_6490_, 3, v___x_6487_);
v___x_6491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6491_, 0, v___x_6490_);
v___x_6492_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_6492_, 0, v_v_6484_);
lean_ctor_set(v___x_6492_, 1, v___x_6487_);
lean_ctor_set(v___x_6492_, 2, v___x_6487_);
lean_ctor_set(v___x_6492_, 3, v___x_6488_);
lean_ctor_set(v___x_6492_, 4, v___x_6487_);
lean_ctor_set(v___x_6492_, 5, v___x_6487_);
lean_ctor_set(v___x_6492_, 6, v___x_6491_);
lean_ctor_set(v___x_6492_, 7, v___x_6487_);
v___x_6493_ = ((size_t)1ULL);
v___x_6494_ = lean_usize_add(v_i_6481_, v___x_6493_);
v___x_6495_ = lean_array_uset(v_bs_x27_6486_, v_i_6481_, v___x_6492_);
v_i_6481_ = v___x_6494_;
v_bs_6482_ = v___x_6495_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0___boxed(lean_object* v_completionInfoPos_6497_, lean_object* v_uri_6498_, lean_object* v_pos_6499_, lean_object* v_sz_6500_, lean_object* v_i_6501_, lean_object* v_bs_6502_){
_start:
{
size_t v_sz_boxed_6503_; size_t v_i_boxed_6504_; lean_object* v_res_6505_; 
v_sz_boxed_6503_ = lean_unbox_usize(v_sz_6500_);
lean_dec(v_sz_6500_);
v_i_boxed_6504_ = lean_unbox_usize(v_i_6501_);
lean_dec(v_i_6501_);
v_res_6505_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0(v_completionInfoPos_6497_, v_uri_6498_, v_pos_6499_, v_sz_boxed_6503_, v_i_boxed_6504_, v_bs_6502_);
return v_res_6505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion(lean_object* v_uri_6507_, lean_object* v_pos_6508_, lean_object* v_completionInfoPos_6509_, lean_object* v_id_x3f_6510_, uint8_t v_danglingDot_6511_, lean_object* v_scopeNames_6512_){
_start:
{
lean_object* v___f_6514_; lean_object* v_idComponents_6516_; lean_object* v___y_6527_; 
v___f_6514_ = ((lean_object*)(l_Lean_Server_Completion_endSectionCompletion___closed__0));
if (lean_obj_tag(v_id_x3f_6510_) == 0)
{
lean_object* v___x_6530_; 
v___x_6530_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0));
v___y_6527_ = v___x_6530_;
goto v___jp_6526_;
}
else
{
lean_object* v_val_6531_; lean_object* v___x_6532_; lean_object* v___x_6533_; lean_object* v___x_6534_; 
v_val_6531_ = lean_ctor_get(v_id_x3f_6510_, 0);
lean_inc(v_val_6531_);
lean_dec_ref_known(v_id_x3f_6510_, 1);
v___x_6532_ = l_Lean_Name_iter(v_val_6531_);
v___x_6533_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0));
v___x_6534_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1___redArg(v___x_6532_, v___x_6533_);
v___y_6527_ = v___x_6534_;
goto v___jp_6526_;
}
v___jp_6515_:
{
lean_object* v___x_6517_; lean_object* v___x_6518_; lean_object* v___x_6519_; lean_object* v_scopeNames_6520_; lean_object* v_candidates_6521_; size_t v_sz_6522_; size_t v___x_6523_; lean_object* v___x_6524_; lean_object* v___x_6525_; 
v___x_6517_ = lean_array_mk(v_scopeNames_6512_);
v___x_6518_ = lean_array_pop(v___x_6517_);
v___x_6519_ = l_Array_takeWhile___redArg(v___f_6514_, v___x_6518_);
lean_dec_ref(v___x_6518_);
v_scopeNames_6520_ = l_Array_reverse___redArg(v___x_6519_);
v_candidates_6521_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates(v_idComponents_6516_, v_scopeNames_6520_);
lean_dec_ref(v_idComponents_6516_);
v_sz_6522_ = lean_array_size(v_candidates_6521_);
v___x_6523_ = ((size_t)0ULL);
v___x_6524_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0(v_completionInfoPos_6509_, v_uri_6507_, v_pos_6508_, v_sz_6522_, v___x_6523_, v_candidates_6521_);
v___x_6525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6525_, 0, v___x_6524_);
return v___x_6525_;
}
v___jp_6526_:
{
if (v_danglingDot_6511_ == 0)
{
v_idComponents_6516_ = v___y_6527_;
goto v___jp_6515_;
}
else
{
lean_object* v___x_6528_; lean_object* v_idComponents_6529_; 
v___x_6528_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v_idComponents_6529_ = lean_array_push(v___y_6527_, v___x_6528_);
v_idComponents_6516_ = v_idComponents_6529_;
goto v___jp_6515_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion___boxed(lean_object* v_uri_6535_, lean_object* v_pos_6536_, lean_object* v_completionInfoPos_6537_, lean_object* v_id_x3f_6538_, lean_object* v_danglingDot_6539_, lean_object* v_scopeNames_6540_, lean_object* v_a_6541_){
_start:
{
uint8_t v_danglingDot_boxed_6542_; lean_object* v_res_6543_; 
v_danglingDot_boxed_6542_ = lean_unbox(v_danglingDot_6539_);
v_res_6543_ = l_Lean_Server_Completion_endSectionCompletion(v_uri_6535_, v_pos_6536_, v_completionInfoPos_6537_, v_id_x3f_6538_, v_danglingDot_boxed_6542_, v_scopeNames_6540_);
return v_res_6543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1(lean_object* v_inst_6544_, lean_object* v_R_6545_, lean_object* v_a_6546_, lean_object* v_b_6547_){
_start:
{
lean_object* v___x_6548_; 
v___x_6548_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1___redArg(v_a_6546_, v_b_6547_);
return v___x_6548_;
}
}
lean_object* runtime_initialize_Lean_Data_FuzzyMatching(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Doc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Completion_CompletionResolution(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Completion_EligibleHeaderDecls(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_RequestCancellation(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Completion_CompletionCollectors(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_FuzzyMatching(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_CompletionResolution(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_EligibleHeaderDecls(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_RequestCancellation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Completion_CompletionCollectors(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_FuzzyMatching(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Doc(uint8_t builtin);
lean_object* initialize_Lean_Server_Completion_CompletionResolution(uint8_t builtin);
lean_object* initialize_Lean_Server_Completion_EligibleHeaderDecls(uint8_t builtin);
lean_object* initialize_Lean_Server_RequestCancellation(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Completion_CompletionCollectors(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_FuzzyMatching(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Completion_CompletionResolution(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Completion_EligibleHeaderDecls(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_RequestCancellation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_CompletionCollectors(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Completion_CompletionCollectors(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Completion_CompletionCollectors(builtin);
}
#ifdef __cplusplus
}
#endif
