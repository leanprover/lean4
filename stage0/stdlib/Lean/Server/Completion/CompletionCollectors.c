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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Server_Completion_getCompletionKindForDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_getCompletionTagsForDecl___redArg(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
struct lean_results_1 l_Lean_Server_Completion_unfoldDefinitionGuarded_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
lean_object* l_Lean_getStructureFieldsFlattened(lean_object*, lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Server_RequestCancellation_requestCancelled;
uint8_t l_Lean_Name_isInternal(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Subarray_drop___redArg(lean_object*, lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_Zipper_prependNode___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_errorExplanationExt;
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_utf8PosToLspPos(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object*, uint8_t, uint8_t);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
struct lean_results_1 l_Lean_getOptionDecls();
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_DataValue_str(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
struct lean_results_1 l_Lean_Server_Completion_getDotCompletionTypeNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofArray___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfCoreUnfoldingAnnotations(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_getAliasState(lean_object*);
uint8_t l_Lean_Server_RequestCancellationToken_wasCancelledByCancelRequest(lean_object*);
uint8_t l_Lean_Meta_allowCompletion(lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_getCompletionKindForDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_getCompletionTagsForDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_getEligibleHeaderDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Server_Completion_getDotIdCompletionTypeNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Elab_Tactic_Doc_allTacticDocs(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_LocalContext_empty;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "keyword"};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__0_value)}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(13) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "namespace"};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__0_value)}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0_value;
static lean_once_cell_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_idCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_idCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotCompletion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotCompletion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotIdCompletion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotIdCompletion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotIdCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "field"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_fieldIdCompletion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Completion_fieldIdCompletion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Server_Completion_fieldIdCompletion___closed__0 = (const lean_object*)&l_Lean_Server_Completion_fieldIdCompletion___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_fieldIdCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_optionCompletion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_optionCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__2;
static lean_once_cell_t l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__3;
static const lean_array_object l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__4 = (const lean_object*)&l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_errorNameCompletion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_errorNameCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_tacticCompletion___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_tacticCompletion(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_endSectionCompletion(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(lean_object* v_item_3_, lean_object* v_id_x3f_4_, lean_object* v_a_5_, lean_object* v_a_6_){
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
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v_tag_30_; 
v___x_26_ = lean_st_ref_take(v_a_6_);
v___x_27_ = lean_array_push(v___x_26_, v___x_25_);
v___x_28_ = lean_st_ref_put(v_a_6_, v___x_27_);
v___x_29_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_30_ = 0;
struct lean_results_1 _res = {v___x_29_, v_tag_30_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___boxed(lean_object* v_item_34_, lean_object* v_id_x3f_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_34_, v_id_x3f_35_, v_a_36_, v_a_37_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem(lean_object* v_item_40_, lean_object* v_id_x3f_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_40_, v_id_x3f_41_, v_a_42_, v_a_43_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___boxed(lean_object* v_item_52_, lean_object* v_id_x3f_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_res_62_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem(v_item_52_, v_id_x3f_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
v_res_62_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_62_, 0, _res.v0);
}
lean_dec(v_a_60_);
lean_dec_ref(v_a_59_);
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
return v_res_62_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(lean_object* v_label_63_, lean_object* v_id_64_, uint8_t v_kind_65_, lean_object* v_tags_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
uint8_t v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v_item_76_; lean_object* v___x_77_; 
v___x_70_ = 1;
v___x_71_ = l_Lean_Name_toString(v_label_63_, v___x_70_);
v___x_72_ = lean_box(0);
v___x_73_ = lean_box(v_kind_65_);
v___x_74_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
v___x_75_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_75_, 0, v_tags_66_);
v_item_76_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_item_76_, 0, v___x_71_);
lean_ctor_set(v_item_76_, 1, v___x_72_);
lean_ctor_set(v_item_76_, 2, v___x_72_);
lean_ctor_set(v_item_76_, 3, v___x_74_);
lean_ctor_set(v_item_76_, 4, v___x_72_);
lean_ctor_set(v_item_76_, 5, v___x_72_);
lean_ctor_set(v_item_76_, 6, v___x_72_);
lean_ctor_set(v_item_76_, 7, v___x_75_);
v___x_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_77_, 0, v_id_64_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_76_, v___x_77_, v_a_67_, v_a_68_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg___boxed(lean_object* v_label_80_, lean_object* v_id_81_, lean_object* v_kind_82_, lean_object* v_tags_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_){
_start:
{
uint8_t v_kind_boxed_87_; lean_object* v_res_88_; 
v_kind_boxed_87_ = lean_unbox(v_kind_82_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_label_80_, v_id_81_, v_kind_boxed_87_, v_tags_83_, v_a_84_, v_a_85_);
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
lean_dec(v_a_85_);
lean_dec_ref(v_a_84_);
return v_res_88_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem(lean_object* v_label_89_, lean_object* v_id_90_, uint8_t v_kind_91_, lean_object* v_tags_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_label_89_, v_id_90_, v_kind_91_, v_tags_92_, v_a_93_, v_a_94_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___boxed(lean_object* v_label_103_, lean_object* v_id_104_, lean_object* v_kind_105_, lean_object* v_tags_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_){
_start:
{
uint8_t v_kind_boxed_115_; lean_object* v_res_116_; 
v_kind_boxed_115_ = lean_unbox(v_kind_105_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem(v_label_103_, v_id_104_, v_kind_boxed_115_, v_tags_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
v_res_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_116_, 0, _res.v0);
}
lean_dec(v_a_113_);
lean_dec_ref(v_a_112_);
lean_dec(v_a_111_);
lean_dec_ref(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
return v_res_116_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(lean_object* v_label_117_, lean_object* v_declName_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
lean_object* v___x_126_; lean_object* v_env_127_; uint8_t v___x_128_; lean_object* v___x_129_; 
v___x_126_ = lean_st_ref_get(v_a_124_);
v_env_127_ = lean_ctor_get(v___x_126_, 0);
lean_inc_ref(v_env_127_);
lean_dec(v___x_126_);
v___x_128_ = 0;
v___x_129_ = l_Lean_Environment_find_x3f(v_env_127_, v_declName_118_, v___x_128_);
lean_dec_ref(v_env_127_);
if (lean_obj_tag(v___x_129_) == 1)
{
lean_object* v_val_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_146_; 
v_val_130_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_146_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_146_ == 0)
{
v___x_132_ = v___x_129_;
v_isShared_133_ = v_isSharedCheck_146_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_val_130_);
lean_dec(v___x_129_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_146_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___y_134_; uint8_t v___y_135_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_getCompletionKindForDecl(v_val_130_, v_a_121_, v_a_122_, v_a_123_, v_a_124_);
v___y_134_ = _res.v0;
v___y_135_ = _res.v1;
}
lean_dec(v_val_130_);
if (v___y_135_ == 0)
{
lean_object* v___y_136_; uint8_t v___y_137_; 
lean_inc(v_declName_118_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_getCompletionTagsForDecl___redArg(v_declName_118_, v_a_124_);
v___y_136_ = _res.v0;
v___y_137_ = _res.v1;
}
if (v___y_137_ == 0)
{
lean_object* v___x_139_; 
if (v_isShared_133_ == 0)
{
lean_ctor_set_tag(v___x_132_, 0);
lean_ctor_set(v___x_132_, 0, v_declName_118_);
v___x_139_ = v___x_132_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v_declName_118_);
v___x_139_ = v_reuseFailAlloc_143_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
uint8_t v___x_140_; 
v___x_140_ = lean_unbox(v___y_134_);
lean_dec(v___y_134_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_label_117_, v___x_139_, v___x_140_, v___y_136_, v_a_119_, v_a_120_);
}
}
else
{
uint8_t v_tag_144_; 
lean_dec(v___y_134_);
lean_del_object(v___x_132_);
lean_dec(v_declName_118_);
lean_dec(v_label_117_);
v_tag_144_ = 1;
struct lean_results_1 _res = {v___y_136_, v_tag_144_};
return _res;
}
}
else
{
uint8_t v_tag_145_; 
lean_del_object(v___x_132_);
lean_dec(v_declName_118_);
lean_dec(v_label_117_);
v_tag_145_ = 1;
struct lean_results_1 _res = {v___y_134_, v_tag_145_};
return _res;
}
}
}
else
{
lean_object* v___x_147_; uint8_t v_tag_148_; 
lean_dec(v___x_129_);
lean_dec(v_declName_118_);
lean_dec(v_label_117_);
v___x_147_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_148_ = 0;
struct lean_results_1 _res = {v___x_147_, v_tag_148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg___boxed(lean_object* v_label_149_, lean_object* v_declName_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v_label_149_, v_declName_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
lean_dec(v_a_156_);
lean_dec_ref(v_a_155_);
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v_a_152_);
lean_dec_ref(v_a_151_);
return v_res_158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl(lean_object* v_label_159_, lean_object* v_declName_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v_label_159_, v_declName_160_, v_a_161_, v_a_162_, v_a_164_, v_a_165_, v_a_166_, v_a_167_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___boxed(lean_object* v_label_171_, lean_object* v_declName_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
lean_object* v_res_181_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl(v_label_171_, v_declName_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v_res_181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_181_, 0, _res.v0);
}
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
lean_dec_ref(v_a_175_);
lean_dec(v_a_174_);
lean_dec_ref(v_a_173_);
return v_res_181_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(lean_object* v_keyword_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v_item_195_; 
v___x_192_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__1));
v___x_193_ = lean_box(0);
v___x_194_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2));
v_item_195_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_item_195_, 0, v_keyword_188_);
lean_ctor_set(v_item_195_, 1, v___x_192_);
lean_ctor_set(v_item_195_, 2, v___x_193_);
lean_ctor_set(v_item_195_, 3, v___x_194_);
lean_ctor_set(v_item_195_, 4, v___x_193_);
lean_ctor_set(v_item_195_, 5, v___x_193_);
lean_ctor_set(v_item_195_, 6, v___x_193_);
lean_ctor_set(v_item_195_, 7, v___x_193_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_195_, v___x_193_, v_a_189_, v_a_190_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___boxed(lean_object* v_keyword_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(v_keyword_198_, v_a_199_, v_a_200_);
v_res_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_202_, 0, _res.v0);
}
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
return v_res_202_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem(lean_object* v_keyword_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(v_keyword_203_, v_a_204_, v_a_205_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___boxed(lean_object* v_keyword_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem(v_keyword_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
lean_dec_ref(v_a_217_);
lean_dec(v_a_216_);
lean_dec_ref(v_a_215_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(lean_object* v_ns_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
uint8_t v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v_item_239_; 
v___x_234_ = 1;
v___x_235_ = l_Lean_Name_toString(v_ns_230_, v___x_234_);
v___x_236_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__1));
v___x_237_ = lean_box(0);
v___x_238_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2));
v_item_239_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_item_239_, 0, v___x_235_);
lean_ctor_set(v_item_239_, 1, v___x_236_);
lean_ctor_set(v_item_239_, 2, v___x_237_);
lean_ctor_set(v_item_239_, 3, v___x_238_);
lean_ctor_set(v_item_239_, 4, v___x_237_);
lean_ctor_set(v_item_239_, 5, v___x_237_);
lean_ctor_set(v_item_239_, 6, v___x_237_);
lean_ctor_set(v_item_239_, 7, v___x_237_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v_item_239_, v___x_237_, v_a_231_, v_a_232_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___boxed(lean_object* v_ns_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(v_ns_242_, v_a_243_, v_a_244_);
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
lean_dec(v_a_244_);
lean_dec_ref(v_a_243_);
return v_res_246_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem(lean_object* v_ns_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(v_ns_247_, v_a_248_, v_a_249_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___boxed(lean_object* v_ns_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem(v_ns_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v_a_265_);
lean_dec_ref(v_a_264_);
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
lean_dec_ref(v_a_261_);
lean_dec(v_a_260_);
lean_dec_ref(v_a_259_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0(lean_object* v___x_268_, lean_object* v_x_269_, lean_object* v___x_270_, lean_object* v_a_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_277_ = lean_st_mk_ref(v___x_268_);
lean_inc_ref(v_a_271_);
lean_inc(v___x_277_);
v___x_278_ = lean_apply_8(v_x_269_, v___x_270_, v___x_277_, v_a_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_, lean_box(0));
if (lean_ptr_tag(v___x_278_) == 0)
{
lean_object* v_a_279_; 
v_a_279_ = lean_ctor_get(v___x_278_, 0);
lean_inc(v_a_279_);
lean_dec_ref_known(v___x_278_, 1);
if (lean_obj_tag(v_a_279_) == 0)
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_288_; 
lean_dec(v___x_277_);
v_a_280_ = lean_ctor_get(v_a_279_, 0);
v_isSharedCheck_288_ = !lean_is_exclusive(v_a_279_);
if (v_isSharedCheck_288_ == 0)
{
v___x_282_ = v_a_279_;
v_isShared_283_ = v_isSharedCheck_288_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v_a_279_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_288_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v_a_280_);
v___x_285_ = v_reuseFailAlloc_287_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
uint8_t v_tag_286_; 
v_tag_286_ = 0;
struct lean_results_1 _res = {v___x_285_, v_tag_286_};
return _res;
}
}
}
else
{
lean_object* v_a_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_299_; 
v_a_289_ = lean_ctor_get(v_a_279_, 0);
v_isSharedCheck_299_ = !lean_is_exclusive(v_a_279_);
if (v_isSharedCheck_299_ == 0)
{
v___x_291_ = v_a_279_;
v_isShared_292_ = v_isSharedCheck_299_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_a_289_);
lean_dec(v_a_279_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_299_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_296_; 
v___x_293_ = lean_st_ref_get(v___x_277_);
lean_dec(v___x_277_);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v_a_289_);
lean_ctor_set(v___x_294_, 1, v___x_293_);
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 0, v___x_294_);
v___x_296_ = v___x_291_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_294_);
v___x_296_ = v_reuseFailAlloc_298_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
uint8_t v_tag_297_; 
v_tag_297_ = 0;
struct lean_results_1 _res = {v___x_296_, v_tag_297_};
return _res;
}
}
}
}
else
{
lean_object* v_a_300_; uint8_t v_tag_301_; 
lean_dec(v___x_277_);
v_a_300_ = lean_ctor_get(v___x_278_, 0);
lean_inc(v_a_300_);
lean_dec_ref_known(v___x_278_, 1);
v_tag_301_ = 1;
struct lean_results_1 _res = {v_a_300_, v_tag_301_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0___boxed(lean_object* v___x_302_, lean_object* v_x_303_, lean_object* v___x_304_, lean_object* v_a_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_){
_start:
{
lean_object* v_res_311_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0(v___x_302_, v_x_303_, v___x_304_, v_a_305_, v___y_306_, v___y_307_, v___y_308_, v___y_309_);
v_res_311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_311_, 0, _res.v0);
}
lean_dec_ref(v_a_305_);
return v_res_311_;
}
}
static lean_object* _init_l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = l_Lean_Server_RequestCancellation_requestCancelled;
v___x_315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
return v___x_315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(lean_object* v_uri_316_, lean_object* v_pos_317_, lean_object* v_completionInfoPos_318_, lean_object* v_ctx_319_, lean_object* v_lctx_320_, lean_object* v_x_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___f_326_; lean_object* v___y_327_; uint8_t v___y_328_; 
v___x_324_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_324_, 0, v_uri_316_);
lean_ctor_set(v___x_324_, 1, v_pos_317_);
lean_ctor_set(v___x_324_, 2, v_completionInfoPos_318_);
v___x_325_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0));
lean_inc_ref(v_a_322_);
v___f_326_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___lam__0___boxed), 9, 4);
lean_closure_set(v___f_326_, 0, v___x_325_);
lean_closure_set(v___f_326_, 1, v_x_321_);
lean_closure_set(v___f_326_, 2, v___x_324_);
lean_closure_set(v___f_326_, 3, v_a_322_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_319_, v_lctx_320_, v___f_326_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
if (lean_obj_tag(v___y_327_) == 0)
{
lean_object* v___x_329_; uint8_t v_tag_330_; 
lean_dec_ref_known(v___y_327_, 1);
v___x_329_ = lean_obj_once(&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1, &l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1_once, _init_l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__1);
v_tag_330_ = 0;
struct lean_results_1 _res = {v___x_329_, v_tag_330_};
return _res;
}
else
{
lean_object* v_a_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_340_; 
v_a_331_ = lean_ctor_get(v___y_327_, 0);
v_isSharedCheck_340_ = !lean_is_exclusive(v___y_327_);
if (v_isSharedCheck_340_ == 0)
{
v___x_333_ = v___y_327_;
v_isShared_334_ = v_isSharedCheck_340_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_a_331_);
lean_dec(v___y_327_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_340_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v_snd_335_; lean_object* v___x_337_; 
v_snd_335_ = lean_ctor_get(v_a_331_, 1);
lean_inc(v_snd_335_);
lean_dec(v_a_331_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 0, v_snd_335_);
v___x_337_ = v___x_333_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_snd_335_);
v___x_337_ = v_reuseFailAlloc_339_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
uint8_t v_tag_338_; 
v_tag_338_ = 0;
struct lean_results_1 _res = {v___x_337_, v_tag_338_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_341_; 
v_tag_341_ = 1;
struct lean_results_1 _res = {v___y_327_, v_tag_341_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___boxed(lean_object* v_uri_342_, lean_object* v_pos_343_, lean_object* v_completionInfoPos_344_, lean_object* v_ctx_345_, lean_object* v_lctx_346_, lean_object* v_x_347_, lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v_res_350_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_342_, v_pos_343_, v_completionInfoPos_344_, v_ctx_345_, v_lctx_346_, v_x_347_, v_a_348_);
v_res_350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_350_, 0, _res.v0);
}
lean_dec_ref(v_a_348_);
return v_res_350_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(lean_object* v_declName_351_, lean_object* v_a_352_){
_start:
{
lean_object* v___x_354_; 
lean_inc(v_declName_351_);
v___x_354_ = l_Lean_privateToUserName_x3f(v_declName_351_);
if (!lean_is_scalar(v___x_354_))
{
lean_object* v_val_357_; lean_object* v___x_358_; lean_object* v_env_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v_val_357_ = lean_ctor_get(v___x_354_, 0);
v___x_358_ = lean_st_ref_get(v_a_352_);
v_env_359_ = lean_ctor_get(v___x_358_, 0);
lean_inc_ref(v_env_359_);
lean_dec(v___x_358_);
lean_inc(v_val_357_);
v___x_360_ = l_Lean_mkPrivateName(v_env_359_, v_val_357_);
lean_dec_ref(v_env_359_);
v___x_361_ = lean_name_eq(v___x_360_, v_declName_351_);
lean_dec(v_declName_351_);
lean_dec(v___x_360_);
if (v___x_361_ == 0)
{
lean_object* v___x_362_; uint8_t v_tag_363_; 
lean_dec_ref_known(v___x_354_, 1);
v___x_362_ = lean_box(0);
v_tag_363_ = 0;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
else
{
uint8_t v_tag_364_; 
v_tag_364_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_364_};
return _res;
}
}
else
{
lean_object* v___x_355_; uint8_t v_tag_356_; 
v___x_355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_355_, 0, v_declName_351_);
v_tag_356_ = 0;
struct lean_results_1 _res = {v___x_355_, v_tag_356_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg___boxed(lean_object* v_declName_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_365_, v_a_366_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v_a_366_);
return v_res_368_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f(lean_object* v_declName_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_369_, v_a_373_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___boxed(lean_object* v_declName_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f(v_declName_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
v_res_383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_383_, 0, _res.v0);
}
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
return v_res_383_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(lean_object* v_ns_384_, lean_object* v_id_385_, uint8_t v_danglingDot_386_, lean_object* v_declName_387_, lean_object* v_a_388_){
_start:
{
lean_object* v___y_393_; uint8_t v___y_394_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_387_, v_a_388_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
if (lean_obj_tag(v___y_393_) == 1)
{
lean_object* v_val_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_432_; 
v_val_395_ = lean_ctor_get(v___y_393_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v___y_393_);
if (v_isSharedCheck_432_ == 0)
{
v___x_397_ = v___y_393_;
v_isShared_398_ = v_isSharedCheck_432_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_val_395_);
lean_dec(v___y_393_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_432_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
uint8_t v___x_399_; 
v___x_399_ = l_Lean_Name_isPrefixOf(v_ns_384_, v_val_395_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; uint8_t v_tag_401_; 
lean_del_object(v___x_397_);
lean_dec(v_val_395_);
v___x_400_ = lean_box(0);
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_400_, v_tag_401_};
return _res;
}
else
{
lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_402_ = lean_box(0);
v___x_403_ = l_Lean_Name_replacePrefix(v_val_395_, v_ns_384_, v___x_402_);
if (v_danglingDot_386_ == 0)
{
if (lean_obj_tag(v_id_385_) == 1)
{
if (lean_obj_tag(v___x_403_) == 1)
{
lean_object* v_pre_404_; lean_object* v_str_405_; lean_object* v_pre_406_; lean_object* v_str_407_; uint8_t v___x_408_; 
v_pre_404_ = lean_ctor_get(v_id_385_, 0);
v_str_405_ = lean_ctor_get(v_id_385_, 1);
v_pre_406_ = lean_ctor_get(v___x_403_, 0);
v_str_407_ = lean_ctor_get(v___x_403_, 1);
v___x_408_ = lean_name_eq(v_pre_404_, v_pre_406_);
if (v___x_408_ == 0)
{
uint8_t v___x_409_; 
v___x_409_ = l_Lean_Name_isAnonymous(v_pre_404_);
if (v___x_409_ == 0)
{
lean_dec_ref_known(v___x_403_, 2);
lean_del_object(v___x_397_);
goto v___jp_390_;
}
else
{
uint8_t v___x_410_; 
v___x_410_ = l_Lean_String_charactersIn(v_str_405_, v_str_407_);
if (v___x_410_ == 0)
{
lean_object* v___x_411_; uint8_t v_tag_412_; 
lean_dec_ref_known(v___x_403_, 2);
lean_del_object(v___x_397_);
v___x_411_ = lean_box(0);
v_tag_412_ = 0;
struct lean_results_1 _res = {v___x_411_, v_tag_412_};
return _res;
}
else
{
lean_object* v___x_414_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 0, v___x_403_);
v___x_414_ = v___x_397_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v___x_403_);
v___x_414_ = v_reuseFailAlloc_416_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
uint8_t v_tag_415_; 
v_tag_415_ = 0;
struct lean_results_1 _res = {v___x_414_, v_tag_415_};
return _res;
}
}
}
}
else
{
uint8_t v___x_417_; 
lean_inc_ref(v_str_407_);
lean_dec_ref_known(v___x_403_, 2);
v___x_417_ = l_Lean_String_charactersIn(v_str_405_, v_str_407_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; uint8_t v_tag_419_; 
lean_dec_ref(v_str_407_);
lean_del_object(v___x_397_);
v___x_418_ = lean_box(0);
v_tag_419_ = 0;
struct lean_results_1 _res = {v___x_418_, v_tag_419_};
return _res;
}
else
{
lean_object* v___x_420_; lean_object* v___x_422_; 
v___x_420_ = l_Lean_Name_str___override(v___x_402_, v_str_407_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 0, v___x_420_);
v___x_422_ = v___x_397_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_420_);
v___x_422_ = v_reuseFailAlloc_424_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
uint8_t v_tag_423_; 
v_tag_423_ = 0;
struct lean_results_1 _res = {v___x_422_, v_tag_423_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_403_);
lean_del_object(v___x_397_);
goto v___jp_390_;
}
}
else
{
lean_dec(v___x_403_);
lean_del_object(v___x_397_);
goto v___jp_390_;
}
}
else
{
uint8_t v___x_425_; 
v___x_425_ = l_Lean_Name_isPrefixOf(v_id_385_, v___x_403_);
if (v___x_425_ == 0)
{
lean_dec(v___x_403_);
lean_del_object(v___x_397_);
goto v___jp_390_;
}
else
{
lean_object* v___x_426_; uint8_t v___x_427_; 
v___x_426_ = l_Lean_Name_replacePrefix(v___x_403_, v_id_385_, v___x_402_);
v___x_427_ = l_Lean_Name_hasSingleComponent(v___x_426_);
if (v___x_427_ == 0)
{
lean_dec(v___x_426_);
lean_del_object(v___x_397_);
goto v___jp_390_;
}
else
{
lean_object* v___x_429_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 0, v___x_426_);
v___x_429_ = v___x_397_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_426_);
v___x_429_ = v_reuseFailAlloc_431_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
uint8_t v_tag_430_; 
v_tag_430_ = 0;
struct lean_results_1 _res = {v___x_429_, v_tag_430_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v___x_433_; uint8_t v_tag_434_; 
lean_dec(v___y_393_);
v___x_433_ = lean_box(0);
v_tag_434_ = 0;
struct lean_results_1 _res = {v___x_433_, v_tag_434_};
return _res;
}
v___jp_390_:
{
lean_object* v___x_391_; uint8_t v_tag_392_; 
v___x_391_ = lean_box(0);
v_tag_392_ = 0;
struct lean_results_1 _res = {v___x_391_, v_tag_392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg___boxed(lean_object* v_ns_435_, lean_object* v_id_436_, lean_object* v_danglingDot_437_, lean_object* v_declName_438_, lean_object* v_a_439_, lean_object* v_a_440_){
_start:
{
uint8_t v_danglingDot_boxed_441_; lean_object* v_res_442_; 
v_danglingDot_boxed_441_ = lean_unbox(v_danglingDot_437_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_435_, v_id_436_, v_danglingDot_boxed_441_, v_declName_438_, v_a_439_);
v_res_442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_442_, 0, _res.v0);
}
lean_dec(v_a_439_);
lean_dec(v_id_436_);
lean_dec(v_ns_435_);
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f(lean_object* v_ns_443_, lean_object* v_id_444_, uint8_t v_danglingDot_445_, lean_object* v_declName_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_443_, v_id_444_, v_danglingDot_445_, v_declName_446_, v_a_450_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___boxed(lean_object* v_ns_454_, lean_object* v_id_455_, lean_object* v_danglingDot_456_, lean_object* v_declName_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
uint8_t v_danglingDot_boxed_463_; lean_object* v_res_464_; 
v_danglingDot_boxed_463_ = lean_unbox(v_danglingDot_456_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f(v_ns_454_, v_id_455_, v_danglingDot_boxed_463_, v_declName_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_id_455_);
lean_dec(v_ns_454_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__0(lean_object* v___y_465_, lean_object* v_toPure_466_, lean_object* v_a_467_){
_start:
{
lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_468_, 0, v_a_467_);
lean_ctor_set(v___x_468_, 1, v___y_465_);
v___x_469_ = lean_apply_2(v_toPure_466_, lean_box(0), v___x_468_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__1(lean_object* v_f_470_, lean_object* v_decl_471_, lean_object* v_ci_472_, lean_object* v_toPure_473_, lean_object* v_toBind_474_, lean_object* v_____r_475_, lean_object* v___y_476_){
_start:
{
lean_object* v___x_477_; lean_object* v___f_478_; lean_object* v___x_479_; 
v___x_477_ = lean_apply_2(v_f_470_, v_decl_471_, v_ci_472_);
v___f_478_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_478_, 0, v___y_476_);
lean_closure_set(v___f_478_, 1, v_toPure_473_);
v___x_479_ = lean_apply_4(v_toBind_474_, lean_box(0), lean_box(0), v___x_477_, v___f_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__2(lean_object* v___f_480_, lean_object* v_____x_481_){
_start:
{
lean_object* v_fst_482_; lean_object* v_snd_483_; lean_object* v___x_484_; 
v_fst_482_ = lean_ctor_get(v_____x_481_, 0);
lean_inc(v_fst_482_);
v_snd_483_ = lean_ctor_get(v_____x_481_, 1);
lean_inc(v_snd_483_);
lean_dec_ref(v_____x_481_);
v___x_484_ = lean_apply_2(v___f_480_, v_fst_482_, v_snd_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3(lean_object* v_toPure_488_, lean_object* v_toBind_489_, lean_object* v___f_490_, lean_object* v_____x_491_){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_492_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___closed__0));
v___x_493_ = lean_apply_2(v_toPure_488_, lean_box(0), v___x_492_);
v___x_494_ = lean_apply_4(v_toBind_489_, lean_box(0), lean_box(0), v___x_493_, v___f_490_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___boxed(lean_object* v_toPure_495_, lean_object* v_toBind_496_, lean_object* v___f_497_, lean_object* v_____x_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3(v_toPure_495_, v_toBind_496_, v___f_497_, v_____x_498_);
lean_dec_ref(v_____x_498_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__4(lean_object* v_snd_500_, lean_object* v_toPure_501_, lean_object* v_a_502_){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v_a_502_);
lean_ctor_set(v___x_503_, 1, v_snd_500_);
v___x_504_ = lean_apply_2(v_toPure_501_, lean_box(0), v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__5(lean_object* v___f_505_, lean_object* v_toPure_506_, lean_object* v_toBind_507_, lean_object* v_inst_508_, lean_object* v___f_509_, lean_object* v_____x_510_){
_start:
{
lean_object* v_fst_511_; lean_object* v_snd_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
v_fst_511_ = lean_ctor_get(v_____x_510_, 0);
lean_inc(v_fst_511_);
v_snd_512_ = lean_ctor_get(v_____x_510_, 1);
lean_inc(v_snd_512_);
lean_dec_ref(v_____x_510_);
v___x_513_ = lean_unsigned_to_nat(10000u);
v___x_514_ = lean_nat_dec_le(v___x_513_, v_fst_511_);
lean_dec(v_fst_511_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; 
lean_dec(v___f_509_);
lean_dec(v_inst_508_);
lean_dec(v_toBind_507_);
lean_dec(v_toPure_506_);
v___x_515_ = lean_box(0);
v___x_516_ = lean_apply_2(v___f_505_, v___x_515_, v_snd_512_);
return v___x_516_;
}
else
{
lean_object* v___f_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
lean_dec(v___f_505_);
v___f_517_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__4), 3, 2);
lean_closure_set(v___f_517_, 0, v_snd_512_);
lean_closure_set(v___f_517_, 1, v_toPure_506_);
lean_inc(v_toBind_507_);
v___x_518_ = lean_apply_4(v_toBind_507_, lean_box(0), lean_box(0), v_inst_508_, v___f_517_);
v___x_519_ = lean_apply_4(v_toBind_507_, lean_box(0), lean_box(0), v___x_518_, v___f_509_);
return v___x_519_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__6(lean_object* v_toPure_520_, lean_object* v_toBind_521_, lean_object* v___f_522_, lean_object* v_____x_523_){
_start:
{
lean_object* v_snd_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_533_; 
v_snd_524_ = lean_ctor_get(v_____x_523_, 1);
v_isSharedCheck_533_ = !lean_is_exclusive(v_____x_523_);
if (v_isSharedCheck_533_ == 0)
{
lean_object* v_unused_534_; 
v_unused_534_ = lean_ctor_get(v_____x_523_, 0);
lean_dec(v_unused_534_);
v___x_526_ = v_____x_523_;
v_isShared_527_ = v_isSharedCheck_533_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_snd_524_);
lean_dec(v_____x_523_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_533_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_529_; 
lean_inc(v_snd_524_);
if (v_isShared_527_ == 0)
{
lean_ctor_set(v___x_526_, 0, v_snd_524_);
v___x_529_ = v___x_526_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_snd_524_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v_snd_524_);
v___x_529_ = v_reuseFailAlloc_532_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_530_ = lean_apply_2(v_toPure_520_, lean_box(0), v___x_529_);
v___x_531_ = lean_apply_4(v_toBind_521_, lean_box(0), lean_box(0), v___x_530_, v___f_522_);
return v___x_531_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7(lean_object* v_f_535_, lean_object* v_toPure_536_, lean_object* v_toBind_537_, lean_object* v_inst_538_, lean_object* v_decl_539_, lean_object* v_ci_540_, lean_object* v___y_541_){
_start:
{
lean_object* v___f_542_; lean_object* v___f_543_; lean_object* v___f_544_; lean_object* v___f_545_; lean_object* v___f_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
lean_inc_n(v_toBind_537_, 4);
lean_inc_n(v_toPure_536_, 4);
v___f_542_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__1), 7, 5);
lean_closure_set(v___f_542_, 0, v_f_535_);
lean_closure_set(v___f_542_, 1, v_decl_539_);
lean_closure_set(v___f_542_, 2, v_ci_540_);
lean_closure_set(v___f_542_, 3, v_toPure_536_);
lean_closure_set(v___f_542_, 4, v_toBind_537_);
lean_inc_ref(v___f_542_);
v___f_543_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_543_, 0, v___f_542_);
v___f_544_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_544_, 0, v_toPure_536_);
lean_closure_set(v___f_544_, 1, v_toBind_537_);
lean_closure_set(v___f_544_, 2, v___f_543_);
v___f_545_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__5), 6, 5);
lean_closure_set(v___f_545_, 0, v___f_542_);
lean_closure_set(v___f_545_, 1, v_toPure_536_);
lean_closure_set(v___f_545_, 2, v_toBind_537_);
lean_closure_set(v___f_545_, 3, v_inst_538_);
lean_closure_set(v___f_545_, 4, v___f_544_);
v___f_546_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__6), 4, 3);
lean_closure_set(v___f_546_, 0, v_toPure_536_);
lean_closure_set(v___f_546_, 1, v_toBind_537_);
lean_closure_set(v___f_546_, 2, v___f_545_);
v___x_547_ = lean_box(0);
v___x_548_ = lean_unsigned_to_nat(1u);
v___x_549_ = lean_nat_add(v___y_541_, v___x_548_);
v___x_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_550_, 0, v___x_547_);
lean_ctor_set(v___x_550_, 1, v___x_549_);
v___x_551_ = lean_apply_2(v_toPure_536_, lean_box(0), v___x_550_);
v___x_552_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_551_, v___f_546_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7___boxed(lean_object* v_f_553_, lean_object* v_toPure_554_, lean_object* v_toBind_555_, lean_object* v_inst_556_, lean_object* v_decl_557_, lean_object* v_ci_558_, lean_object* v___y_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7(v_f_553_, v_toPure_554_, v_toBind_555_, v_inst_556_, v_decl_557_, v_ci_558_, v___y_559_);
lean_dec(v___y_559_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8(lean_object* v_toPure_561_, lean_object* v_____x_562_){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = lean_box(0);
v___x_564_ = lean_apply_2(v_toPure_561_, lean_box(0), v___x_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8___boxed(lean_object* v_toPure_565_, lean_object* v_____x_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8(v_toPure_565_, v_____x_566_);
lean_dec_ref(v_____x_566_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg(lean_object* v_inst_568_, lean_object* v_inst_569_, lean_object* v_inst_570_, lean_object* v_inst_571_, lean_object* v_f_572_){
_start:
{
lean_object* v_toApplicative_573_; lean_object* v_toBind_574_; lean_object* v___f_575_; lean_object* v___f_576_; lean_object* v___f_577_; lean_object* v___f_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v_getEnv_585_; lean_object* v_modifyEnv_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_604_; 
v_toApplicative_573_ = lean_ctor_get(v_inst_568_, 0);
lean_inc_ref(v_toApplicative_573_);
v_toBind_574_ = lean_ctor_get(v_inst_568_, 1);
lean_inc(v_toBind_574_);
lean_inc_ref_n(v_inst_568_, 7);
v___f_575_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_575_, 0, v_inst_568_);
v___f_576_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_576_, 0, v_inst_568_);
v___f_577_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_577_, 0, v_inst_568_);
v___f_578_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_578_, 0, v_inst_568_);
v___x_579_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_579_, 0, lean_box(0));
lean_closure_set(v___x_579_, 1, lean_box(0));
lean_closure_set(v___x_579_, 2, v_inst_568_);
v___x_580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
lean_ctor_set(v___x_580_, 1, v___f_575_);
v___x_581_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_581_, 0, lean_box(0));
lean_closure_set(v___x_581_, 1, lean_box(0));
lean_closure_set(v___x_581_, 2, v_inst_568_);
v___x_582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_582_, 0, v___x_580_);
lean_ctor_set(v___x_582_, 1, v___x_581_);
lean_ctor_set(v___x_582_, 2, v___f_576_);
lean_ctor_set(v___x_582_, 3, v___f_577_);
lean_ctor_set(v___x_582_, 4, v___f_578_);
v___x_583_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_583_, 0, lean_box(0));
lean_closure_set(v___x_583_, 1, lean_box(0));
lean_closure_set(v___x_583_, 2, v_inst_568_);
v___x_584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_584_, 0, v___x_582_);
lean_ctor_set(v___x_584_, 1, v___x_583_);
v_getEnv_585_ = lean_ctor_get(v_inst_569_, 0);
v_modifyEnv_586_ = lean_ctor_get(v_inst_569_, 1);
v_isSharedCheck_604_ = !lean_is_exclusive(v_inst_569_);
if (v_isSharedCheck_604_ == 0)
{
v___x_588_ = v_inst_569_;
v_isShared_589_ = v_isSharedCheck_604_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_modifyEnv_586_);
lean_inc(v_getEnv_585_);
lean_dec(v_inst_569_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_604_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_590_; lean_object* v___f_591_; lean_object* v___x_592_; lean_object* v___x_594_; 
lean_inc_ref(v_inst_568_);
v___x_590_ = lean_alloc_closure((void*)(l_StateT_lift), 6, 3);
lean_closure_set(v___x_590_, 0, lean_box(0));
lean_closure_set(v___x_590_, 1, lean_box(0));
lean_closure_set(v___x_590_, 2, v_inst_568_);
lean_inc_ref(v___x_590_);
v___f_591_ = lean_alloc_closure((void*)(l_Lean_instMonadEnvOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_591_, 0, v_modifyEnv_586_);
lean_closure_set(v___f_591_, 1, v___x_590_);
v___x_592_ = lean_alloc_closure((void*)(l_StateT_lift), 6, 5);
lean_closure_set(v___x_592_, 0, lean_box(0));
lean_closure_set(v___x_592_, 1, lean_box(0));
lean_closure_set(v___x_592_, 2, v_inst_568_);
lean_closure_set(v___x_592_, 3, lean_box(0));
lean_closure_set(v___x_592_, 4, v_getEnv_585_);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 1, v___f_591_);
lean_ctor_set(v___x_588_, 0, v___x_592_);
v___x_594_ = v___x_588_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v___f_591_);
v___x_594_ = v_reuseFailAlloc_603_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
lean_object* v_toPure_595_; lean_object* v___f_596_; lean_object* v___f_597_; lean_object* v___f_598_; lean_object* v___x_599_; lean_object* v___x_360__overap_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v_toPure_595_ = lean_ctor_get(v_toApplicative_573_, 1);
lean_inc_n(v_toPure_595_, 2);
lean_dec_ref(v_toApplicative_573_);
lean_inc(v_toBind_574_);
v___f_596_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__7___boxed), 7, 4);
lean_closure_set(v___f_596_, 0, v_f_572_);
lean_closure_set(v___f_596_, 1, v_toPure_595_);
lean_closure_set(v___f_596_, 2, v_toBind_574_);
lean_closure_set(v___f_596_, 3, v_inst_571_);
v___f_597_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_597_, 0, v_inst_570_);
lean_closure_set(v___f_597_, 1, v___x_590_);
v___f_598_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_598_, 0, v_toPure_595_);
v___x_599_ = lean_unsigned_to_nat(0u);
v___x_360__overap_600_ = l_Lean_Server_Completion_forEligibleDeclsM___redArg(v___x_584_, v___x_594_, v___f_597_, v___f_596_);
v___x_601_ = lean_apply_1(v___x_360__overap_600_, v___x_599_);
v___x_602_ = lean_apply_4(v_toBind_574_, lean_box(0), lean_box(0), v___x_601_, v___f_598_);
return v___x_602_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM(lean_object* v_m_605_, lean_object* v_inst_606_, lean_object* v_inst_607_, lean_object* v_inst_608_, lean_object* v_inst_609_, lean_object* v_f_610_){
_start:
{
lean_object* v___x_611_; 
v___x_611_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___redArg(v_inst_606_, v_inst_607_, v_inst_608_, v_inst_609_, v_f_610_);
return v___x_611_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(lean_object* v_id_612_, lean_object* v_declName_613_, uint8_t v_danglingDot_614_){
_start:
{
if (v_danglingDot_614_ == 0)
{
if (lean_obj_tag(v_id_612_) == 1)
{
lean_object* v_pre_615_; 
v_pre_615_ = lean_ctor_get(v_id_612_, 0);
if (lean_obj_tag(v_pre_615_) == 0)
{
if (lean_obj_tag(v_declName_613_) == 1)
{
lean_object* v_pre_616_; 
v_pre_616_ = lean_ctor_get(v_declName_613_, 0);
if (lean_obj_tag(v_pre_616_) == 0)
{
lean_object* v_str_617_; lean_object* v_str_618_; uint8_t v___x_619_; 
v_str_617_ = lean_ctor_get(v_id_612_, 1);
v_str_618_ = lean_ctor_get(v_declName_613_, 1);
v___x_619_ = l_Lean_String_charactersIn(v_str_617_, v_str_618_);
return v___x_619_;
}
else
{
return v_danglingDot_614_;
}
}
else
{
return v_danglingDot_614_;
}
}
else
{
return v_danglingDot_614_;
}
}
else
{
return v_danglingDot_614_;
}
}
else
{
uint8_t v___x_620_; 
v___x_620_ = 0;
return v___x_620_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic___boxed(lean_object* v_id_621_, lean_object* v_declName_622_, lean_object* v_danglingDot_623_){
_start:
{
uint8_t v_danglingDot_boxed_624_; uint8_t v_res_625_; lean_object* v_r_626_; 
v_danglingDot_boxed_624_ = lean_unbox(v_danglingDot_623_);
v_res_625_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_621_, v_declName_622_, v_danglingDot_boxed_624_);
lean_dec(v_declName_622_);
lean_dec(v_id_621_);
v_r_626_ = lean_box(v_res_625_);
return v_r_626_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0(lean_object* v_msg_630_){
_start:
{
lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_631_ = ((lean_object*)(l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0___closed__0));
v___x_632_ = lean_panic_fn_borrowed(v___x_631_, v_msg_630_);
return v___x_632_;
}
}
static lean_object* _init_l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3(void){
_start:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_636_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__2));
v___x_637_ = lean_unsigned_to_nat(26u);
v___x_638_ = lean_unsigned_to_nat(177u);
v___x_639_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__1));
v___x_640_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__0));
v___x_641_ = l_mkPanicMessageWithDecl(v___x_640_, v___x_639_, v___x_638_, v___x_637_, v___x_636_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go(lean_object* v_newLen_642_, lean_object* v_id_643_){
_start:
{
switch(lean_obj_tag(v_id_643_))
{
case 0:
{
lean_object* v___x_644_; lean_object* v___x_645_; 
lean_dec(v_newLen_642_);
v___x_644_ = lean_unsigned_to_nat(0u);
v___x_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_645_, 0, v_id_643_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
return v___x_645_;
}
case 1:
{
lean_object* v_pre_646_; lean_object* v_str_647_; lean_object* v___x_648_; lean_object* v_snd_649_; lean_object* v___y_651_; lean_object* v___x_663_; lean_object* v___x_664_; uint8_t v___x_665_; 
v_pre_646_ = lean_ctor_get(v_id_643_, 0);
v_str_647_ = lean_ctor_get(v_id_643_, 1);
lean_inc(v_pre_646_);
lean_inc(v_newLen_642_);
v___x_648_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go(v_newLen_642_, v_pre_646_);
v_snd_649_ = lean_ctor_get(v___x_648_, 1);
v___x_663_ = lean_unsigned_to_nat(1u);
v___x_664_ = lean_nat_add(v_snd_649_, v___x_663_);
v___x_665_ = lean_nat_dec_le(v_newLen_642_, v___x_664_);
lean_dec(v___x_664_);
if (v___x_665_ == 0)
{
uint8_t v___x_666_; 
lean_inc(v_snd_649_);
lean_dec_ref(v___x_648_);
v___x_666_ = l_Lean_Name_isAnonymous(v_pre_646_);
if (v___x_666_ == 0)
{
v___y_651_ = v___x_663_;
goto v___jp_650_;
}
else
{
lean_object* v___x_667_; 
v___x_667_ = lean_unsigned_to_nat(0u);
v___y_651_ = v___x_667_;
goto v___jp_650_;
}
}
else
{
lean_dec_ref_known(v_id_643_, 2);
lean_dec(v_newLen_642_);
return v___x_648_;
}
v___jp_650_:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v_len_x27_654_; uint8_t v___x_655_; 
v___x_652_ = lean_nat_add(v_snd_649_, v___y_651_);
v___x_653_ = lean_string_length(v_str_647_);
v_len_x27_654_ = lean_nat_add(v___x_652_, v___x_653_);
lean_dec(v___x_652_);
v___x_655_ = lean_nat_dec_le(v_len_x27_654_, v_newLen_642_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
lean_inc_ref(v_str_647_);
lean_inc(v_pre_646_);
lean_dec(v_len_x27_654_);
lean_dec_ref_known(v_id_643_, 2);
v___x_656_ = lean_unsigned_to_nat(0u);
v___x_657_ = lean_nat_sub(v_newLen_642_, v___y_651_);
v___x_658_ = lean_nat_sub(v___x_657_, v_snd_649_);
lean_dec(v_snd_649_);
lean_dec(v___x_657_);
v___x_659_ = lean_string_utf8_extract(v_str_647_, v___x_656_, v___x_658_);
lean_dec(v___x_658_);
lean_dec_ref(v_str_647_);
v___x_660_ = l_Lean_Name_str___override(v_pre_646_, v___x_659_);
v___x_661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_661_, 0, v___x_660_);
lean_ctor_set(v___x_661_, 1, v_newLen_642_);
return v___x_661_;
}
else
{
lean_object* v___x_662_; 
lean_dec(v_snd_649_);
lean_dec(v_newLen_642_);
v___x_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_662_, 0, v_id_643_);
lean_ctor_set(v___x_662_, 1, v_len_x27_654_);
return v___x_662_;
}
}
}
case 2:
{
lean_object* v___x_668_; lean_object* v___x_669_; 
lean_dec_ref_known(v_id_643_, 2);
lean_dec(v_newLen_642_);
v___x_668_ = lean_obj_once(&l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3, &l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3_once, _init_l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go___closed__3);
v___x_669_ = l_panic___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go_spec__0(v___x_668_);
return v___x_669_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate(lean_object* v_id_670_, lean_object* v_newLen_671_){
_start:
{
lean_object* v___x_672_; lean_object* v_fst_673_; 
v___x_672_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate_go(v_newLen_671_, v_id_670_);
v_fst_673_ = lean_ctor_get(v___x_672_, 0);
lean_inc(v_fst_673_);
lean_dec_ref(v___x_672_);
return v_fst_673_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces(lean_object* v_matchUsingNamespace_674_, lean_object* v_ns_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_){
_start:
{
if (lean_obj_tag(v_ns_675_) == 1)
{
lean_object* v_pre_685_; lean_object* v___x_686_; 
v_pre_685_ = lean_ctor_get(v_ns_675_, 0);
lean_inc(v_pre_685_);
lean_inc_ref(v_matchUsingNamespace_674_);
lean_inc(v_a_683_);
lean_inc_ref(v_a_682_);
lean_inc(v_a_681_);
lean_inc_ref(v_a_680_);
lean_inc_ref(v_a_679_);
lean_inc(v_a_678_);
lean_inc_ref(v_a_677_);
v___x_686_ = lean_apply_10(v_matchUsingNamespace_674_, v_ns_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, lean_box(0));
if (lean_ptr_tag(v___x_686_) == 0)
{
lean_object* v_a_687_; 
v_a_687_ = lean_ctor_get(v___x_686_, 0);
lean_inc(v_a_687_);
if (lean_obj_tag(v_a_687_) == 0)
{
lean_dec_ref_known(v_a_687_, 1);
lean_dec(v_pre_685_);
lean_dec_ref(v_matchUsingNamespace_674_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_686_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_686_);
lean_dec_ref(v___x_686_);
return _res;
}
else
{
lean_object* v_a_688_; lean_object* v_snd_689_; 
lean_dec_ref_known(v___x_686_, 1);
v_a_688_ = lean_ctor_get(v_a_687_, 0);
lean_inc(v_a_688_);
lean_dec_ref_known(v_a_687_, 1);
v_snd_689_ = lean_ctor_get(v_a_688_, 1);
lean_inc(v_snd_689_);
lean_dec(v_a_688_);
v_ns_675_ = v_pre_685_;
v_a_676_ = v_snd_689_;
goto _start;
}
}
else
{
lean_dec(v_pre_685_);
lean_dec_ref(v_matchUsingNamespace_674_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_686_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_686_);
lean_dec_ref(v___x_686_);
return _res;
}
}
else
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; uint8_t v_tag_695_; 
lean_dec(v_ns_675_);
lean_dec_ref(v_matchUsingNamespace_674_);
v___x_692_ = lean_box(0);
v___x_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
lean_ctor_set(v___x_693_, 1, v_a_676_);
v___x_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
v_tag_695_ = 0;
struct lean_results_1 _res = {v___x_694_, v_tag_695_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces___boxed(lean_object* v_matchUsingNamespace_696_, lean_object* v_ns_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_){
_start:
{
lean_object* v_res_707_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces(v_matchUsingNamespace_696_, v_ns_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_, v_a_705_);
v_res_707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_707_, 0, _res.v0);
}
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
lean_dec(v_a_703_);
lean_dec_ref(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
return v_res_707_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0(lean_object* v_id_708_, uint8_t v_danglingDot_709_, lean_object* v_declName_710_, lean_object* v_ns_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
lean_object* v___y_721_; uint8_t v___y_722_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_711_, v_id_708_, v_danglingDot_709_, v_declName_710_, v___y_719_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
if (lean_obj_tag(v___y_721_) == 1)
{
lean_object* v_val_723_; lean_object* v___x_724_; lean_object* v___y_726_; 
v_val_723_ = lean_ctor_get(v___y_721_, 0);
v___x_724_ = lean_box(0);
if (!lean_is_scalar(v___y_712_))
{
lean_object* v_val_730_; uint8_t v___x_731_; 
v_val_730_ = lean_ctor_get(v___y_712_, 0);
v___x_731_ = l_Lean_Name_isSuffixOf(v_val_723_, v_val_730_);
if (v___x_731_ == 0)
{
lean_dec_ref_known(v___y_721_, 1);
v___y_726_ = v___y_712_;
goto v___jp_725_;
}
else
{
lean_dec_ref_known(v___y_712_, 1);
v___y_726_ = v___y_721_;
goto v___jp_725_;
}
}
else
{
v___y_726_ = v___y_721_;
goto v___jp_725_;
}
v___jp_725_:
{
lean_object* v___x_727_; lean_object* v___x_728_; uint8_t v_tag_729_; 
v___x_727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_727_, 0, v___x_724_);
lean_ctor_set(v___x_727_, 1, v___y_726_);
v___x_728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_728_, 0, v___x_727_);
v_tag_729_ = 0;
struct lean_results_1 _res = {v___x_728_, v_tag_729_};
return _res;
}
}
else
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v_tag_735_; 
lean_dec(v___y_721_);
v___x_732_ = lean_box(0);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v___x_732_);
lean_ctor_set(v___x_733_, 1, v___y_712_);
v___x_734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
v_tag_735_ = 0;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0___boxed(lean_object* v_id_736_, lean_object* v_danglingDot_737_, lean_object* v_declName_738_, lean_object* v_ns_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
uint8_t v_danglingDot_boxed_749_; lean_object* v_res_750_; 
v_danglingDot_boxed_749_ = lean_unbox(v_danglingDot_737_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0(v_id_736_, v_danglingDot_boxed_749_, v_declName_738_, v_ns_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
v_res_750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_750_, 0, _res.v0);
}
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec_ref(v___y_743_);
lean_dec(v___y_742_);
lean_dec_ref(v___y_741_);
lean_dec(v_ns_739_);
lean_dec(v_id_736_);
return v_res_750_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(lean_object* v_a_751_, lean_object* v_x_752_){
_start:
{
if (!lean_is_scalar(v_x_752_))
{
lean_object* v_head_754_; lean_object* v_tail_755_; uint8_t v___x_756_; 
v_head_754_ = lean_ctor_get(v_x_752_, 0);
v_tail_755_ = lean_ctor_get(v_x_752_, 1);
v___x_756_ = lean_name_eq(v_a_751_, v_head_754_);
if (v___x_756_ == 0)
{
v_x_752_ = v_tail_755_;
goto _start;
}
else
{
return v___x_756_;
}
}
else
{
uint8_t v___x_753_; 
v___x_753_ = 0;
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0___boxed(lean_object* v_a_758_, lean_object* v_x_759_){
_start:
{
uint8_t v_res_760_; lean_object* v_r_761_; 
v_res_760_ = l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(v_a_758_, v_x_759_);
lean_dec(v_x_759_);
lean_dec(v_a_758_);
v_r_761_ = lean_box(v_res_760_);
return v_r_761_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(lean_object* v_declName_762_, lean_object* v_id_763_, uint8_t v_danglingDot_764_, lean_object* v_as_x27_765_, lean_object* v_b_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
if (!lean_is_scalar(v_as_x27_765_))
{
lean_object* v_head_773_; lean_object* v_tail_774_; lean_object* v___x_775_; 
v_head_773_ = lean_ctor_get(v_as_x27_765_, 0);
v_tail_774_ = lean_ctor_get(v_as_x27_765_, 1);
v___x_775_ = lean_box(0);
if (lean_obj_tag(v_head_773_) == 0)
{
lean_object* v_ns_776_; lean_object* v_except_777_; uint8_t v___x_778_; 
v_ns_776_ = lean_ctor_get(v_head_773_, 0);
v_except_777_ = lean_ctor_get(v_head_773_, 1);
v___x_778_ = l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(v_declName_762_, v_except_777_);
if (v___x_778_ == 0)
{
lean_object* v___y_779_; uint8_t v___y_780_; 
lean_inc(v_declName_762_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_776_, v_id_763_, v_danglingDot_764_, v_declName_762_, v___y_768_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
if (lean_obj_tag(v___y_779_) == 1)
{
if (!lean_is_scalar(v___y_767_))
{
lean_object* v_val_783_; lean_object* v_val_784_; uint8_t v___x_785_; 
v_val_783_ = lean_ctor_get(v___y_779_, 0);
v_val_784_ = lean_ctor_get(v___y_767_, 0);
v___x_785_ = l_Lean_Name_isSuffixOf(v_val_783_, v_val_784_);
if (v___x_785_ == 0)
{
lean_dec_ref_known(v___y_779_, 1);
v_as_x27_765_ = v_tail_774_;
v_b_766_ = v___x_775_;
goto _start;
}
else
{
lean_dec_ref_known(v___y_767_, 1);
v_as_x27_765_ = v_tail_774_;
v_b_766_ = v___x_775_;
v___y_767_ = v___y_779_;
goto _start;
}
}
else
{
v_as_x27_765_ = v_tail_774_;
v_b_766_ = v___x_775_;
v___y_767_ = v___y_779_;
goto _start;
}
}
else
{
lean_dec(v___y_779_);
v_as_x27_765_ = v_tail_774_;
v_b_766_ = v___x_775_;
goto _start;
}
}
else
{
v_as_x27_765_ = v_tail_774_;
v_b_766_ = v___x_775_;
goto _start;
}
}
else
{
v_as_x27_765_ = v_tail_774_;
v_b_766_ = v___x_775_;
goto _start;
}
}
else
{
lean_object* v___x_770_; lean_object* v___x_771_; uint8_t v_tag_772_; 
lean_dec(v_declName_762_);
v___x_770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_770_, 0, v_b_766_);
lean_ctor_set(v___x_770_, 1, v___y_767_);
v___x_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_771_, 0, v___x_770_);
v_tag_772_ = 0;
struct lean_results_1 _res = {v___x_771_, v_tag_772_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_declName_796_, lean_object* v_id_797_, lean_object* v_danglingDot_798_, lean_object* v_as_x27_799_, lean_object* v_b_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_){
_start:
{
uint8_t v_danglingDot_boxed_804_; lean_object* v_res_805_; 
v_danglingDot_boxed_804_ = lean_unbox(v_danglingDot_798_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_796_, v_id_797_, v_danglingDot_boxed_804_, v_as_x27_799_, v_b_800_, v___y_801_, v___y_802_);
v_res_805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_805_, 0, _res.v0);
}
lean_dec(v___y_802_);
lean_dec(v_as_x27_799_);
lean_dec(v_id_797_);
return v_res_805_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(lean_object* v_declName_806_, lean_object* v_id_807_, uint8_t v_danglingDot_808_, lean_object* v_as_809_, lean_object* v_as_x27_810_, lean_object* v_b_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
if (!lean_is_scalar(v_as_x27_810_))
{
lean_object* v_head_824_; lean_object* v_tail_825_; lean_object* v___x_826_; 
v_head_824_ = lean_ctor_get(v_as_x27_810_, 0);
v_tail_825_ = lean_ctor_get(v_as_x27_810_, 1);
v___x_826_ = lean_box(0);
if (lean_obj_tag(v_head_824_) == 0)
{
lean_object* v_ns_827_; lean_object* v_except_828_; uint8_t v___x_829_; 
v_ns_827_ = lean_ctor_get(v_head_824_, 0);
v_except_828_ = lean_ctor_get(v_head_824_, 1);
v___x_829_ = l_List_elem___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__0(v_declName_806_, v_except_828_);
if (v___x_829_ == 0)
{
lean_object* v___y_830_; uint8_t v___y_831_; 
lean_inc(v_declName_806_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v_ns_827_, v_id_807_, v_danglingDot_808_, v_declName_806_, v___y_819_);
v___y_830_ = _res.v0;
v___y_831_ = _res.v1;
}
if (lean_obj_tag(v___y_830_) == 1)
{
if (!lean_is_scalar(v___y_812_))
{
lean_object* v_val_834_; lean_object* v_val_835_; uint8_t v___x_836_; 
v_val_834_ = lean_ctor_get(v___y_830_, 0);
v_val_835_ = lean_ctor_get(v___y_812_, 0);
v___x_836_ = l_Lean_Name_isSuffixOf(v_val_834_, v_val_835_);
if (v___x_836_ == 0)
{
lean_dec_ref_known(v___y_830_, 1);
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_806_, v_id_807_, v_danglingDot_808_, v_tail_825_, v___x_826_, v___y_812_, v___y_819_);
}
else
{
lean_dec_ref_known(v___y_812_, 1);
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_806_, v_id_807_, v_danglingDot_808_, v_tail_825_, v___x_826_, v___y_830_, v___y_819_);
}
}
else
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_806_, v_id_807_, v_danglingDot_808_, v_tail_825_, v___x_826_, v___y_830_, v___y_819_);
}
}
else
{
lean_dec(v___y_830_);
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_806_, v_id_807_, v_danglingDot_808_, v_tail_825_, v___x_826_, v___y_812_, v___y_819_);
}
}
else
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_806_, v_id_807_, v_danglingDot_808_, v_tail_825_, v___x_826_, v___y_812_, v___y_819_);
}
}
else
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_806_, v_id_807_, v_danglingDot_808_, v_tail_825_, v___x_826_, v___y_812_, v___y_819_);
}
}
else
{
lean_object* v___x_821_; lean_object* v___x_822_; uint8_t v_tag_823_; 
lean_dec(v_declName_806_);
v___x_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_821_, 0, v_b_811_);
lean_ctor_set(v___x_821_, 1, v___y_812_);
v___x_822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_822_, 0, v___x_821_);
v_tag_823_ = 0;
struct lean_results_1 _res = {v___x_822_, v_tag_823_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg___boxed(lean_object* v_declName_847_, lean_object* v_id_848_, lean_object* v_danglingDot_849_, lean_object* v_as_850_, lean_object* v_as_x27_851_, lean_object* v_b_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
uint8_t v_danglingDot_boxed_862_; lean_object* v_res_863_; 
v_danglingDot_boxed_862_ = lean_unbox(v_danglingDot_849_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(v_declName_847_, v_id_848_, v_danglingDot_boxed_862_, v_as_850_, v_as_x27_851_, v_b_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v_as_x27_851_);
lean_dec(v_as_850_);
lean_dec(v_id_848_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(lean_object* v_ctx_864_, lean_object* v_declName_865_, lean_object* v_id_866_, uint8_t v_danglingDot_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v_a_877_; lean_object* v_toCommandContextInfo_880_; lean_object* v_currNamespace_881_; lean_object* v_openDecls_882_; lean_object* v___x_883_; lean_object* v_matchUsingNamespace_884_; lean_object* v___x_885_; lean_object* v___y_886_; uint8_t v___y_887_; 
v_toCommandContextInfo_880_ = lean_ctor_get(v_ctx_864_, 0);
lean_inc_ref(v_toCommandContextInfo_880_);
lean_dec_ref(v_ctx_864_);
v_currNamespace_881_ = lean_ctor_get(v_toCommandContextInfo_880_, 5);
lean_inc(v_currNamespace_881_);
v_openDecls_882_ = lean_ctor_get(v_toCommandContextInfo_880_, 6);
lean_inc(v_openDecls_882_);
lean_dec_ref(v_toCommandContextInfo_880_);
v___x_883_ = lean_box(v_danglingDot_867_);
lean_inc(v_declName_865_);
lean_inc(v_id_866_);
v_matchUsingNamespace_884_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0___boxed), 13, 3);
lean_closure_set(v_matchUsingNamespace_884_, 0, v_id_866_);
lean_closure_set(v_matchUsingNamespace_884_, 1, v___x_883_);
lean_closure_set(v_matchUsingNamespace_884_, 2, v_declName_865_);
v___x_885_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_visitNamespaces(v_matchUsingNamespace_884_, v_currNamespace_881_, v___x_885_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v___y_886_ = _res.v0;
v___y_887_ = _res.v1;
}
if (v___y_887_ == 0)
{
if (lean_obj_tag(v___y_886_) == 0)
{
lean_object* v_a_888_; 
lean_dec(v_openDecls_882_);
lean_dec(v_id_866_);
lean_dec(v_declName_865_);
v_a_888_ = lean_ctor_get(v___y_886_, 0);
lean_inc(v_a_888_);
lean_dec_ref_known(v___y_886_, 1);
v_a_877_ = v_a_888_;
goto v___jp_876_;
}
else
{
lean_object* v_a_889_; lean_object* v_snd_890_; lean_object* v___x_891_; lean_object* v___y_892_; uint8_t v___y_893_; 
v_a_889_ = lean_ctor_get(v___y_886_, 0);
lean_inc(v_a_889_);
lean_dec_ref_known(v___y_886_, 1);
v_snd_890_ = lean_ctor_get(v_a_889_, 1);
lean_inc(v_snd_890_);
lean_dec(v_a_889_);
v___x_891_ = lean_box(0);
lean_inc(v_declName_865_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(v_declName_865_, v_id_866_, v_danglingDot_867_, v_openDecls_882_, v_openDecls_882_, v___x_891_, v_snd_890_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v___y_892_ = _res.v0;
v___y_893_ = _res.v1;
}
lean_dec(v_openDecls_882_);
if (v___y_893_ == 0)
{
lean_object* v_a_894_; lean_object* v_snd_895_; lean_object* v___x_896_; lean_object* v___y_897_; uint8_t v___y_898_; 
v_a_894_ = lean_ctor_get(v___y_892_, 0);
lean_inc(v_a_894_);
lean_dec(v___y_892_);
v_snd_895_ = lean_ctor_get(v_a_894_, 1);
lean_inc(v_snd_895_);
lean_dec(v_a_894_);
v___x_896_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___lam__0(v_id_866_, v_danglingDot_867_, v_declName_865_, v___x_896_, v_snd_895_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v___y_897_ = _res.v0;
v___y_898_ = _res.v1;
}
lean_dec(v_id_866_);
if (v___y_898_ == 0)
{
lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_908_; 
v_a_899_ = lean_ctor_get(v___y_897_, 0);
v_isSharedCheck_908_ = !lean_is_exclusive(v___y_897_);
if (v_isSharedCheck_908_ == 0)
{
v___x_901_ = v___y_897_;
v_isShared_902_ = v_isSharedCheck_908_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_dec(v___y_897_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_908_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v_snd_903_; lean_object* v___x_905_; 
v_snd_903_ = lean_ctor_get(v_a_899_, 1);
lean_inc(v_snd_903_);
lean_dec(v_a_899_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 0, v_snd_903_);
v___x_905_ = v___x_901_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v_snd_903_);
v___x_905_ = v_reuseFailAlloc_907_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
uint8_t v_tag_906_; 
v_tag_906_ = 0;
struct lean_results_1 _res = {v___x_905_, v_tag_906_};
return _res;
}
}
}
else
{
uint8_t v_tag_909_; 
v_tag_909_ = 1;
struct lean_results_1 _res = {v___y_897_, v_tag_909_};
return _res;
}
}
else
{
uint8_t v_tag_910_; 
lean_dec(v_id_866_);
lean_dec(v_declName_865_);
v_tag_910_ = 1;
struct lean_results_1 _res = {v___y_892_, v_tag_910_};
return _res;
}
}
}
else
{
uint8_t v_tag_911_; 
lean_dec(v_openDecls_882_);
lean_dec(v_id_866_);
lean_dec(v_declName_865_);
v_tag_911_ = 1;
struct lean_results_1 _res = {v___y_886_, v_tag_911_};
return _res;
}
v___jp_876_:
{
lean_object* v___x_878_; uint8_t v_tag_879_; 
v___x_878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_878_, 0, v_a_877_);
v_tag_879_ = 0;
struct lean_results_1 _res = {v___x_878_, v_tag_879_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f___boxed(lean_object* v_ctx_912_, lean_object* v_declName_913_, lean_object* v_id_914_, lean_object* v_danglingDot_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_){
_start:
{
uint8_t v_danglingDot_boxed_924_; lean_object* v_res_925_; 
v_danglingDot_boxed_924_ = lean_unbox(v_danglingDot_915_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(v_ctx_912_, v_declName_913_, v_id_914_, v_danglingDot_boxed_924_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_);
v_res_925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_925_, 0, _res.v0);
}
lean_dec(v_a_922_);
lean_dec_ref(v_a_921_);
lean_dec(v_a_920_);
lean_dec_ref(v_a_919_);
lean_dec_ref(v_a_918_);
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
return v_res_925_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1(lean_object* v_declName_926_, lean_object* v_id_927_, uint8_t v_danglingDot_928_, lean_object* v_as_929_, lean_object* v_as_x27_930_, lean_object* v_b_931_, lean_object* v_a_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___redArg(v_declName_926_, v_id_927_, v_danglingDot_928_, v_as_929_, v_as_x27_930_, v_b_931_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1___boxed(lean_object* v_declName_944_, lean_object* v_id_945_, lean_object* v_danglingDot_946_, lean_object* v_as_947_, lean_object* v_as_x27_948_, lean_object* v_b_949_, lean_object* v_a_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
uint8_t v_danglingDot_boxed_960_; lean_object* v_res_961_; 
v_danglingDot_boxed_960_ = lean_unbox(v_danglingDot_946_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1(v_declName_944_, v_id_945_, v_danglingDot_boxed_960_, v_as_947_, v_as_x27_948_, v_b_949_, v_a_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v_res_961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_961_, 0, _res.v0);
}
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
lean_dec(v_as_x27_948_);
lean_dec(v_as_947_);
lean_dec(v_id_945_);
return v_res_961_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1(lean_object* v_declName_962_, lean_object* v_id_963_, uint8_t v_danglingDot_964_, lean_object* v_as_965_, lean_object* v_as_x27_966_, lean_object* v_b_967_, lean_object* v_a_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___redArg(v_declName_962_, v_id_963_, v_danglingDot_964_, v_as_x27_966_, v_b_967_, v___y_969_, v___y_976_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1___boxed(lean_object* v_declName_980_, lean_object* v_id_981_, lean_object* v_danglingDot_982_, lean_object* v_as_983_, lean_object* v_as_x27_984_, lean_object* v_b_985_, lean_object* v_a_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_){
_start:
{
uint8_t v_danglingDot_boxed_996_; lean_object* v_res_997_; 
v_danglingDot_boxed_996_ = lean_unbox(v_danglingDot_982_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f_spec__1_spec__1(v_declName_980_, v_id_981_, v_danglingDot_boxed_996_, v_as_983_, v_as_x27_984_, v_b_985_, v_a_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v_res_997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_997_, 0, _res.v0);
}
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v___y_992_);
lean_dec_ref(v___y_991_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_989_);
lean_dec_ref(v___y_988_);
lean_dec(v_as_x27_984_);
lean_dec(v_as_983_);
lean_dec(v_id_981_);
return v_res_997_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(lean_object* v___x_998_, lean_object* v_ctx_999_, lean_object* v_id_1000_, uint8_t v_danglingDot_1001_, lean_object* v_a_1002_, lean_object* v_b_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_a_1013_; lean_object* v_it_1017_; lean_object* v___x_1021_; lean_object* v_it_1023_; lean_object* v_fst_1024_; lean_object* v_it_1046_; lean_object* v_fst_1047_; 
v___x_1021_ = lean_box(0);
if (lean_ptr_tag(v_a_1002_) == 0)
{
lean_object* v_a_1049_; lean_object* v_a_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1119_; 
v_a_1049_ = lean_ctor_get(v_a_1002_, 0);
v_a_1050_ = lean_ctor_get(v_a_1002_, 1);
v_isSharedCheck_1119_ = !lean_is_exclusive(v_a_1002_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1052_ = v_a_1002_;
v_isShared_1053_ = v_isSharedCheck_1119_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_a_1050_);
lean_inc(v_a_1049_);
lean_dec(v_a_1002_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1119_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v_it_1055_; lean_object* v_it_u2082_1061_; 
v_it_u2082_1061_ = lean_ctor_get(v_a_1049_, 1);
lean_inc(v_it_u2082_1061_);
if (!lean_is_scalar(v_it_u2082_1061_))
{
lean_object* v_val_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1118_; 
v_val_1089_ = lean_ctor_get(v_it_u2082_1061_, 0);
v_isSharedCheck_1118_ = !lean_is_exclusive(v_it_u2082_1061_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1091_ = v_it_u2082_1061_;
v_isShared_1092_ = v_isSharedCheck_1118_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_val_1089_);
lean_dec(v_it_u2082_1061_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1118_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
if (!lean_is_scalar(v_val_1089_))
{
lean_object* v_it_u2081_1103_; lean_object* v___x_1105_; uint8_t v_isShared_1106_; uint8_t v_isSharedCheck_1116_; 
lean_del_object(v___x_1052_);
v_it_u2081_1103_ = lean_ctor_get(v_a_1049_, 0);
v_isSharedCheck_1116_ = !lean_is_exclusive(v_a_1049_);
if (v_isSharedCheck_1116_ == 0)
{
lean_object* v_unused_1117_; 
v_unused_1117_ = lean_ctor_get(v_a_1049_, 1);
lean_dec(v_unused_1117_);
v___x_1105_ = v_a_1049_;
v_isShared_1106_ = v_isSharedCheck_1116_;
goto v_resetjp_1104_;
}
else
{
lean_inc(v_it_u2081_1103_);
lean_dec(v_a_1049_);
v___x_1105_ = lean_box(0);
v_isShared_1106_ = v_isSharedCheck_1116_;
goto v_resetjp_1104_;
}
v_resetjp_1104_:
{
lean_object* v_key_1107_; lean_object* v_tail_1108_; lean_object* v___x_1110_; 
v_key_1107_ = lean_ctor_get(v_val_1089_, 0);
lean_inc(v_key_1107_);
v_tail_1108_ = lean_ctor_get(v_val_1089_, 2);
lean_inc(v_tail_1108_);
lean_dec_ref_known(v_val_1089_, 3);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 0, v_tail_1108_);
v___x_1110_ = v___x_1091_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_tail_1108_);
v___x_1110_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
lean_object* v___x_1112_; 
if (v_isShared_1106_ == 0)
{
lean_ctor_set(v___x_1105_, 1, v___x_1110_);
v___x_1112_ = v___x_1105_;
goto v_reusejp_1111_;
}
else
{
lean_object* v_reuseFailAlloc_1114_; 
v_reuseFailAlloc_1114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1114_, 0, v_it_u2081_1103_);
lean_ctor_set(v_reuseFailAlloc_1114_, 1, v___x_1110_);
v___x_1112_ = v_reuseFailAlloc_1114_;
goto v_reusejp_1111_;
}
v_reusejp_1111_:
{
lean_object* v___x_1113_; 
v___x_1113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1112_);
lean_ctor_set(v___x_1113_, 1, v_a_1050_);
v_it_1023_ = v___x_1113_;
v_fst_1024_ = v_key_1107_;
goto v___jp_1022_;
}
}
}
}
else
{
lean_object* v_it_u2081_1093_; lean_object* v___x_1095_; uint8_t v_isShared_1096_; uint8_t v_isSharedCheck_1101_; 
lean_del_object(v___x_1091_);
v_it_u2081_1093_ = lean_ctor_get(v_a_1049_, 0);
v_isSharedCheck_1101_ = !lean_is_exclusive(v_a_1049_);
if (v_isSharedCheck_1101_ == 0)
{
lean_object* v_unused_1102_; 
v_unused_1102_ = lean_ctor_get(v_a_1049_, 1);
lean_dec(v_unused_1102_);
v___x_1095_ = v_a_1049_;
v_isShared_1096_ = v_isSharedCheck_1101_;
goto v_resetjp_1094_;
}
else
{
lean_inc(v_it_u2081_1093_);
lean_dec(v_a_1049_);
v___x_1095_ = lean_box(0);
v_isShared_1096_ = v_isSharedCheck_1101_;
goto v_resetjp_1094_;
}
v_resetjp_1094_:
{
lean_object* v___x_1097_; lean_object* v___x_1099_; 
v___x_1097_ = lean_box(0);
if (v_isShared_1096_ == 0)
{
lean_ctor_set(v___x_1095_, 1, v___x_1097_);
v___x_1099_ = v___x_1095_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v_it_u2081_1093_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v___x_1097_);
v___x_1099_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
v_it_1055_ = v___x_1099_;
goto v___jp_1054_;
}
}
}
}
}
else
{
lean_object* v_it_u2081_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1087_; 
v_it_u2081_1062_ = lean_ctor_get(v_a_1049_, 0);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_a_1049_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; 
v_unused_1088_ = lean_ctor_get(v_a_1049_, 1);
lean_dec(v_unused_1088_);
v___x_1064_ = v_a_1049_;
v_isShared_1065_ = v_isSharedCheck_1087_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_it_u2081_1062_);
lean_dec(v_a_1049_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1087_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v_array_1066_; lean_object* v_pos_1067_; lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1086_; 
v_array_1066_ = lean_ctor_get(v_it_u2081_1062_, 0);
v_pos_1067_ = lean_ctor_get(v_it_u2081_1062_, 1);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_it_u2081_1062_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1069_ = v_it_u2081_1062_;
v_isShared_1070_ = v_isSharedCheck_1086_;
goto v_resetjp_1068_;
}
else
{
lean_inc(v_pos_1067_);
lean_inc(v_array_1066_);
lean_dec(v_it_u2081_1062_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1086_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v___x_1071_; uint8_t v___x_1072_; 
v___x_1071_ = lean_array_get_size(v_array_1066_);
v___x_1072_ = lean_nat_dec_lt(v_pos_1067_, v___x_1071_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1073_; 
lean_del_object(v___x_1069_);
lean_dec(v_pos_1067_);
lean_dec_ref(v_array_1066_);
lean_del_object(v___x_1064_);
lean_del_object(v___x_1052_);
v___x_1073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1073_, 0, v_a_1050_);
v_a_1002_ = v___x_1073_;
goto _start;
}
else
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1079_; 
v___x_1076_ = lean_unsigned_to_nat(1u);
v___x_1077_ = lean_nat_add(v_pos_1067_, v___x_1076_);
lean_inc_ref(v_array_1066_);
if (v_isShared_1070_ == 0)
{
lean_ctor_set(v___x_1069_, 1, v___x_1077_);
v___x_1079_ = v___x_1069_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v_array_1066_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v___x_1077_);
v___x_1079_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1083_; 
v___x_1080_ = lean_array_fget(v_array_1066_, v_pos_1067_);
lean_dec(v_pos_1067_);
lean_dec_ref(v_array_1066_);
v___x_1081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1080_);
if (v_isShared_1065_ == 0)
{
lean_ctor_set(v___x_1064_, 1, v___x_1081_);
lean_ctor_set(v___x_1064_, 0, v___x_1079_);
v___x_1083_ = v___x_1064_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1079_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v___x_1081_);
v___x_1083_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
v_it_1055_ = v___x_1083_;
goto v___jp_1054_;
}
}
}
}
}
}
v___jp_1054_:
{
lean_object* v___x_1057_; 
if (v_isShared_1053_ == 0)
{
lean_ctor_set(v___x_1052_, 0, v_it_1055_);
v___x_1057_ = v___x_1052_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v_it_1055_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_a_1050_);
v___x_1057_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
v_a_1002_ = v___x_1057_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1120_; 
v_a_1120_ = lean_ctor_get(v_a_1002_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v_a_1002_, 1);
switch(lean_obj_tag(v_a_1120_))
{
case 0:
{
lean_object* v___x_1121_; uint8_t v_tag_1122_; 
lean_dec(v_id_1000_);
lean_dec_ref(v_ctx_999_);
v___x_1121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1121_, 0, v_b_1003_);
v_tag_1122_ = 0;
struct lean_results_1 _res = {v___x_1121_, v_tag_1122_};
return _res;
}
case 1:
{
lean_object* v_a_1123_; lean_object* v_a_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1142_; 
v_a_1123_ = lean_ctor_get(v_a_1120_, 0);
v_a_1124_ = lean_ctor_get(v_a_1120_, 1);
v_isSharedCheck_1142_ = !lean_is_exclusive(v_a_1120_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1126_ = v_a_1120_;
v_isShared_1127_ = v_isSharedCheck_1142_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_a_1124_);
lean_inc(v_a_1123_);
lean_dec(v_a_1120_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1142_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v_start_1128_; lean_object* v_stop_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v_start_1128_ = lean_ctor_get(v_a_1123_, 1);
v_stop_1129_ = lean_ctor_get(v_a_1123_, 2);
v___x_1130_ = lean_unsigned_to_nat(0u);
v___x_1131_ = lean_nat_sub(v_stop_1129_, v_start_1128_);
v___x_1132_ = lean_nat_dec_lt(v___x_1130_, v___x_1131_);
lean_dec(v___x_1131_);
if (v___x_1132_ == 0)
{
lean_del_object(v___x_1126_);
lean_dec_ref(v_a_1123_);
v_it_1017_ = v_a_1124_;
goto v___jp_1016_;
}
else
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v_z_1136_; 
v___x_1133_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_a_1123_);
v___x_1134_ = l_Subarray_drop___redArg(v_a_1123_, v___x_1133_);
if (v_isShared_1127_ == 0)
{
lean_ctor_set(v___x_1126_, 0, v___x_1134_);
v_z_1136_ = v___x_1126_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v___x_1134_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v_a_1124_);
v_z_1136_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
lean_object* v___x_1137_; 
v___x_1137_ = l_Subarray_get___redArg(v_a_1123_, v___x_1130_);
lean_dec_ref(v_a_1123_);
switch(lean_obj_tag(v___x_1137_))
{
case 0:
{
lean_object* v_key_1138_; 
v_key_1138_ = lean_ctor_get(v___x_1137_, 0);
lean_inc(v_key_1138_);
lean_dec_ref_known(v___x_1137_, 2);
v_it_1046_ = v_z_1136_;
v_fst_1047_ = v_key_1138_;
goto v___jp_1045_;
}
case 1:
{
lean_object* v_node_1139_; lean_object* v___x_1140_; 
v_node_1139_ = lean_ctor_get(v___x_1137_, 0);
lean_inc(v_node_1139_);
lean_dec_ref_known(v___x_1137_, 1);
v___x_1140_ = l_Lean_PersistentHashMap_Zipper_prependNode___redArg(v_node_1139_, v_z_1136_);
v_it_1017_ = v___x_1140_;
goto v___jp_1016_;
}
case 2:
{
v_it_1017_ = v_z_1136_;
goto v___jp_1016_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
case 2:
{
lean_object* v_vals_1143_; lean_object* v_keys_1144_; lean_object* v_a_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1161_; 
v_vals_1143_ = lean_ctor_get(v_a_1120_, 1);
v_keys_1144_ = lean_ctor_get(v_a_1120_, 0);
v_a_1145_ = lean_ctor_get(v_a_1120_, 2);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_a_1120_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1147_ = v_a_1120_;
v_isShared_1148_ = v_isSharedCheck_1161_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_a_1145_);
lean_inc(v_vals_1143_);
lean_inc(v_keys_1144_);
lean_dec(v_a_1120_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1161_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v_start_1149_; lean_object* v_stop_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v_start_1149_ = lean_ctor_get(v_vals_1143_, 1);
v_stop_1150_ = lean_ctor_get(v_vals_1143_, 2);
v___x_1151_ = lean_unsigned_to_nat(0u);
v___x_1152_ = lean_nat_sub(v_stop_1150_, v_start_1149_);
v___x_1153_ = lean_nat_dec_lt(v___x_1151_, v___x_1152_);
lean_dec(v___x_1152_);
if (v___x_1153_ == 0)
{
lean_del_object(v___x_1147_);
lean_dec_ref(v_keys_1144_);
lean_dec_ref(v_vals_1143_);
v_it_1017_ = v_a_1145_;
goto v___jp_1016_;
}
else
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1158_; 
v___x_1154_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_keys_1144_);
v___x_1155_ = l_Subarray_drop___redArg(v_keys_1144_, v___x_1154_);
v___x_1156_ = l_Subarray_drop___redArg(v_vals_1143_, v___x_1154_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 1, v___x_1156_);
lean_ctor_set(v___x_1147_, 0, v___x_1155_);
v___x_1158_ = v___x_1147_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v___x_1155_);
lean_ctor_set(v_reuseFailAlloc_1160_, 1, v___x_1156_);
lean_ctor_set(v_reuseFailAlloc_1160_, 2, v_a_1145_);
v___x_1158_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1159_; 
v___x_1159_ = l_Subarray_get___redArg(v_keys_1144_, v___x_1151_);
lean_dec_ref(v_keys_1144_);
v_it_1046_ = v___x_1158_;
v_fst_1047_ = v___x_1159_;
goto v___jp_1045_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1012_:
{
lean_object* v___x_1014_; uint8_t v_tag_1015_; 
v___x_1014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1014_, 0, v_a_1013_);
v_tag_1015_ = 0;
struct lean_results_1 _res = {v___x_1014_, v_tag_1015_};
return _res;
}
v___jp_1016_:
{
lean_object* v___x_1018_; 
v___x_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1018_, 0, v_it_1017_);
v_a_1002_ = v___x_1018_;
goto _start;
}
v___jp_1022_:
{
uint8_t v___x_1025_; 
v___x_1025_ = l_Lean_Name_isInternal(v_fst_1024_);
if (v___x_1025_ == 0)
{
uint8_t v___x_1026_; uint8_t v___x_1027_; 
v___x_1026_ = 1;
v___x_1027_ = l_Lean_Environment_contains(v___x_998_, v_fst_1024_, v___x_1026_);
if (v___x_1027_ == 0)
{
lean_object* v___y_1028_; uint8_t v___y_1029_; 
lean_inc(v_id_1000_);
lean_inc_ref(v_ctx_999_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(v_ctx_999_, v_fst_1024_, v_id_1000_, v_danglingDot_1001_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
v___y_1028_ = _res.v0;
v___y_1029_ = _res.v1;
}
if (v___y_1029_ == 0)
{
if (lean_obj_tag(v___y_1028_) == 0)
{
lean_object* v_a_1030_; 
lean_dec_ref(v_it_1023_);
lean_dec(v_id_1000_);
lean_dec_ref(v_ctx_999_);
v_a_1030_ = lean_ctor_get(v___y_1028_, 0);
lean_inc(v_a_1030_);
lean_dec_ref_known(v___y_1028_, 1);
v_a_1013_ = v_a_1030_;
goto v___jp_1012_;
}
else
{
lean_object* v_a_1031_; 
v_a_1031_ = lean_ctor_get(v___y_1028_, 0);
lean_inc(v_a_1031_);
lean_dec_ref_known(v___y_1028_, 1);
if (lean_obj_tag(v_a_1031_) == 1)
{
lean_object* v_val_1032_; lean_object* v___y_1033_; uint8_t v___y_1034_; 
v_val_1032_ = lean_ctor_get(v_a_1031_, 0);
lean_inc(v_val_1032_);
lean_dec_ref_known(v_a_1031_, 1);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg(v_val_1032_, v___y_1004_, v___y_1005_);
v___y_1033_ = _res.v0;
v___y_1034_ = _res.v1;
}
if (v___y_1034_ == 0)
{
if (lean_obj_tag(v___y_1033_) == 0)
{
lean_object* v_a_1035_; 
lean_dec_ref(v_it_1023_);
lean_dec(v_id_1000_);
lean_dec_ref(v_ctx_999_);
v_a_1035_ = lean_ctor_get(v___y_1033_, 0);
lean_inc(v_a_1035_);
lean_dec_ref_known(v___y_1033_, 1);
v_a_1013_ = v_a_1035_;
goto v___jp_1012_;
}
else
{
lean_dec_ref_known(v___y_1033_, 1);
v_a_1002_ = v_it_1023_;
v_b_1003_ = v___x_1021_;
goto _start;
}
}
else
{
lean_dec_ref(v_it_1023_);
lean_dec(v_id_1000_);
lean_dec_ref(v_ctx_999_);
struct lean_results_1 _res = {v___y_1033_, v___y_1034_};
return _res;
}
}
else
{
lean_dec(v_a_1031_);
v_a_1002_ = v_it_1023_;
v_b_1003_ = v___x_1021_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1040_; 
lean_dec_ref(v_it_1023_);
lean_dec(v_id_1000_);
lean_dec_ref(v_ctx_999_);
v_tag_1040_ = 1;
struct lean_results_1 _res = {v___y_1028_, v_tag_1040_};
return _res;
}
}
else
{
lean_dec(v_fst_1024_);
v_a_1002_ = v_it_1023_;
v_b_1003_ = v___x_1021_;
goto _start;
}
}
else
{
lean_dec(v_fst_1024_);
v_a_1002_ = v_it_1023_;
v_b_1003_ = v___x_1021_;
goto _start;
}
}
v___jp_1045_:
{
lean_object* v___x_1048_; 
v___x_1048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1048_, 0, v_it_1046_);
v_it_1023_ = v___x_1048_;
v_fst_1024_ = v_fst_1047_;
goto v___jp_1022_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg___boxed(lean_object* v___x_1162_, lean_object* v_ctx_1163_, lean_object* v_id_1164_, lean_object* v_danglingDot_1165_, lean_object* v_a_1166_, lean_object* v_b_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
uint8_t v_danglingDot_boxed_1176_; lean_object* v_res_1177_; 
v_danglingDot_boxed_1176_ = lean_unbox(v_danglingDot_1165_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(v___x_1162_, v_ctx_1163_, v_id_1164_, v_danglingDot_boxed_1176_, v_a_1166_, v_b_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v_res_1177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1177_, 0, _res.v0);
}
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec_ref(v___y_1170_);
lean_dec(v___y_1169_);
lean_dec_ref(v___y_1168_);
lean_dec_ref(v___x_1162_);
return v_res_1177_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(lean_object* v_ctx_1178_, lean_object* v_id_1179_, uint8_t v_danglingDot_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_){
_start:
{
lean_object* v___x_1189_; lean_object* v_env_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___y_1193_; uint8_t v___y_1194_; 
v___x_1189_ = lean_st_ref_get(v_a_1187_);
v_env_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc_ref(v_env_1190_);
lean_dec(v___x_1189_);
v___x_1191_ = l_Lean_Environment_getNamespaces(v_env_1190_);
v___x_1192_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(v_env_1190_, v_ctx_1178_, v_id_1179_, v_danglingDot_1180_, v___x_1191_, v___x_1192_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_);
v___y_1193_ = _res.v0;
v___y_1194_ = _res.v1;
}
lean_dec_ref(v_env_1190_);
if (v___y_1194_ == 0)
{
if (lean_obj_tag(v___y_1193_) == 0)
{
struct lean_results_1 _res = {v___y_1193_, v___y_1194_};
return _res;
}
else
{
lean_object* v___x_1195_; uint8_t v_tag_1196_; 
lean_dec_ref_known(v___y_1193_, 1);
v___x_1195_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_1196_ = 0;
struct lean_results_1 _res = {v___x_1195_, v_tag_1196_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1193_, v___y_1194_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces___boxed(lean_object* v_ctx_1197_, lean_object* v_id_1198_, lean_object* v_danglingDot_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_){
_start:
{
uint8_t v_danglingDot_boxed_1208_; lean_object* v_res_1209_; 
v_danglingDot_boxed_1208_ = lean_unbox(v_danglingDot_1199_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_1197_, v_id_1198_, v_danglingDot_boxed_1208_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_);
v_res_1209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1209_, 0, _res.v0);
}
lean_dec(v_a_1206_);
lean_dec_ref(v_a_1205_);
lean_dec(v_a_1204_);
lean_dec_ref(v_a_1203_);
lean_dec_ref(v_a_1202_);
lean_dec(v_a_1201_);
lean_dec_ref(v_a_1200_);
return v_res_1209_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0(lean_object* v___x_1210_, lean_object* v_ctx_1211_, lean_object* v_id_1212_, uint8_t v_danglingDot_1213_, lean_object* v_inst_1214_, lean_object* v_R_1215_, lean_object* v_a_1216_, lean_object* v_b_1217_, lean_object* v_c_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___redArg(v___x_1210_, v_ctx_1211_, v_id_1212_, v_danglingDot_1213_, v_a_1216_, v_b_1217_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0___boxed(lean_object** _args){
lean_object* v___x_1229_ = _args[0];
lean_object* v_ctx_1230_ = _args[1];
lean_object* v_id_1231_ = _args[2];
lean_object* v_danglingDot_1232_ = _args[3];
lean_object* v_inst_1233_ = _args[4];
lean_object* v_R_1234_ = _args[5];
lean_object* v_a_1235_ = _args[6];
lean_object* v_b_1236_ = _args[7];
lean_object* v_c_1237_ = _args[8];
lean_object* v___y_1238_ = _args[9];
lean_object* v___y_1239_ = _args[10];
lean_object* v___y_1240_ = _args[11];
lean_object* v___y_1241_ = _args[12];
lean_object* v___y_1242_ = _args[13];
lean_object* v___y_1243_ = _args[14];
lean_object* v___y_1244_ = _args[15];
lean_object* v___y_1245_ = _args[16];
_start:
{
uint8_t v_danglingDot_boxed_1246_; lean_object* v_res_1247_; 
v_danglingDot_boxed_1246_ = lean_unbox(v_danglingDot_1232_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces_spec__0(v___x_1229_, v_ctx_1230_, v_id_1231_, v_danglingDot_boxed_1246_, v_inst_1233_, v_R_1234_, v_a_1235_, v_b_1236_, v_c_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_);
v_res_1247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1247_, 0, _res.v0);
}
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec_ref(v___x_1229_);
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(lean_object* v_n_1248_){
_start:
{
if (lean_obj_tag(v_n_1248_) == 2)
{
lean_object* v_pre_1249_; lean_object* v_i_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v_pre_1249_ = lean_ctor_get(v_n_1248_, 0);
v_i_1250_ = lean_ctor_get(v_n_1248_, 1);
v___x_1251_ = lean_unsigned_to_nat(0u);
v___x_1252_ = lean_nat_dec_eq(v_i_1250_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_inc_ref(v_n_1248_);
return v_n_1248_;
}
else
{
uint8_t v___x_1253_; 
v___x_1253_ = l___private_Lean_PrivateName_0__Lean_isPrivatePrefix_go(v_pre_1249_);
if (v___x_1253_ == 0)
{
lean_inc_ref(v_n_1248_);
return v_n_1248_;
}
else
{
lean_object* v___x_1254_; 
v___x_1254_ = lean_box(0);
return v___x_1254_;
}
}
}
else
{
lean_inc(v_n_1248_);
return v_n_1248_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix___boxed(lean_object* v_n_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(v_n_1255_);
lean_dec(v_n_1255_);
return v_res_1256_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(lean_object* v_n_u2081_1257_, lean_object* v_n_u2082_1258_){
_start:
{
lean_object* v_n_u2081_1259_; lean_object* v_n_u2082_1260_; 
v_n_u2081_1259_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(v_n_u2081_1257_);
lean_dec(v_n_u2081_1257_);
v_n_u2082_1260_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_stripPrivatePrefix(v_n_u2082_1258_);
lean_dec(v_n_u2082_1258_);
switch(lean_obj_tag(v_n_u2081_1259_))
{
case 0:
{
if (lean_obj_tag(v_n_u2082_1260_) == 0)
{
uint8_t v___x_1261_; 
v___x_1261_ = 1;
return v___x_1261_;
}
else
{
uint8_t v___x_1262_; 
lean_dec(v_n_u2082_1260_);
v___x_1262_ = 0;
return v___x_1262_;
}
}
case 1:
{
if (lean_obj_tag(v_n_u2082_1260_) == 1)
{
lean_object* v_pre_1263_; lean_object* v_str_1264_; lean_object* v_pre_1265_; lean_object* v_str_1266_; uint8_t v___x_1267_; 
v_pre_1263_ = lean_ctor_get(v_n_u2081_1259_, 0);
lean_inc(v_pre_1263_);
v_str_1264_ = lean_ctor_get(v_n_u2081_1259_, 1);
lean_inc_ref(v_str_1264_);
lean_dec_ref_known(v_n_u2081_1259_, 2);
v_pre_1265_ = lean_ctor_get(v_n_u2082_1260_, 0);
lean_inc(v_pre_1265_);
v_str_1266_ = lean_ctor_get(v_n_u2082_1260_, 1);
lean_inc_ref(v_str_1266_);
lean_dec_ref_known(v_n_u2082_1260_, 2);
v___x_1267_ = lean_string_compare(v_str_1264_, v_str_1266_);
lean_dec_ref(v_str_1266_);
lean_dec_ref(v_str_1264_);
if (v___x_1267_ == 1)
{
v_n_u2081_1257_ = v_pre_1263_;
v_n_u2082_1258_ = v_pre_1265_;
goto _start;
}
else
{
lean_dec(v_pre_1265_);
lean_dec(v_pre_1263_);
return v___x_1267_;
}
}
else
{
uint8_t v___x_1269_; 
lean_dec_ref_known(v_n_u2081_1259_, 2);
lean_dec(v_n_u2082_1260_);
v___x_1269_ = 2;
return v___x_1269_;
}
}
case 2:
{
switch(lean_obj_tag(v_n_u2082_1260_))
{
case 0:
{
uint8_t v___x_1270_; 
lean_dec_ref_known(v_n_u2081_1259_, 2);
v___x_1270_ = 2;
return v___x_1270_;
}
case 1:
{
uint8_t v___x_1271_; 
lean_dec_ref_known(v_n_u2082_1260_, 2);
lean_dec_ref_known(v_n_u2081_1259_, 2);
v___x_1271_ = 0;
return v___x_1271_;
}
case 2:
{
lean_object* v_pre_1272_; lean_object* v_i_1273_; lean_object* v_pre_1274_; lean_object* v_i_1275_; uint8_t v___x_1276_; 
v_pre_1272_ = lean_ctor_get(v_n_u2081_1259_, 0);
lean_inc(v_pre_1272_);
v_i_1273_ = lean_ctor_get(v_n_u2081_1259_, 1);
lean_inc(v_i_1273_);
lean_dec_ref_known(v_n_u2081_1259_, 2);
v_pre_1274_ = lean_ctor_get(v_n_u2082_1260_, 0);
lean_inc(v_pre_1274_);
v_i_1275_ = lean_ctor_get(v_n_u2082_1260_, 1);
lean_inc(v_i_1275_);
lean_dec_ref_known(v_n_u2082_1260_, 2);
v___x_1276_ = lean_nat_dec_lt(v_i_1273_, v_i_1275_);
if (v___x_1276_ == 0)
{
uint8_t v___x_1277_; 
v___x_1277_ = lean_nat_dec_eq(v_i_1273_, v_i_1275_);
lean_dec(v_i_1275_);
lean_dec(v_i_1273_);
if (v___x_1277_ == 0)
{
uint8_t v___x_1278_; 
lean_dec(v_pre_1274_);
lean_dec(v_pre_1272_);
v___x_1278_ = 2;
return v___x_1278_;
}
else
{
v_n_u2081_1257_ = v_pre_1272_;
v_n_u2082_1258_ = v_pre_1274_;
goto _start;
}
}
else
{
uint8_t v___x_1280_; 
lean_dec(v_i_1275_);
lean_dec(v_pre_1274_);
lean_dec(v_i_1273_);
lean_dec(v_pre_1272_);
v___x_1280_ = 0;
return v___x_1280_;
}
}
default: LEAN_UNREACHABLE();
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate___boxed(lean_object* v_n_u2081_1281_, lean_object* v_n_u2082_1282_){
_start:
{
uint8_t v_res_1283_; lean_object* v_r_1284_; 
v_res_1283_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(v_n_u2081_1281_, v_n_u2082_1282_);
v_r_1284_ = lean_box(v_res_1283_);
return v_r_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray(lean_object* v_names_1286_){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray___closed__0));
v___x_1288_ = l_Std_TreeSet_ofArray___redArg(v_names_1286_, v___x_1287_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray___boxed(lean_object* v_names_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray(v_names_1289_);
lean_dec_ref(v_names_1289_);
return v_res_1290_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(lean_object* v_k_1291_, lean_object* v_t_1292_){
_start:
{
if (!lean_is_scalar(v_t_1292_))
{
lean_object* v_k_1293_; lean_object* v_l_1294_; lean_object* v_r_1295_; uint8_t v___x_1296_; 
v_k_1293_ = lean_ctor_get(v_t_1292_, 1);
lean_inc(v_k_1293_);
v_l_1294_ = lean_ctor_get(v_t_1292_, 3);
lean_inc(v_l_1294_);
v_r_1295_ = lean_ctor_get(v_t_1292_, 4);
lean_inc(v_r_1295_);
lean_dec_ref_known(v_t_1292_, 5);
lean_inc(v_k_1291_);
v___x_1296_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(v_k_1291_, v_k_1293_);
switch(v___x_1296_)
{
case 0:
{
lean_dec(v_r_1295_);
v_t_1292_ = v_l_1294_;
goto _start;
}
case 1:
{
uint8_t v___x_1298_; 
lean_dec(v_r_1295_);
lean_dec(v_l_1294_);
lean_dec(v_k_1291_);
v___x_1298_ = 1;
return v___x_1298_;
}
case 2:
{
lean_dec(v_l_1294_);
v_t_1292_ = v_r_1295_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1300_; 
lean_dec(v_k_1291_);
v___x_1300_ = 0;
return v___x_1300_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg___boxed(lean_object* v_k_1301_, lean_object* v_t_1302_){
_start:
{
uint8_t v_res_1303_; lean_object* v_r_1304_; 
v_res_1303_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_k_1301_, v_t_1302_);
v_r_1304_ = lean_box(v_res_1303_);
return v_r_1304_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(lean_object* v_k_1305_, lean_object* v_v_1306_, lean_object* v_t_1307_){
_start:
{
if (!lean_is_scalar(v_t_1307_))
{
lean_object* v_size_1308_; lean_object* v_k_1309_; lean_object* v_v_1310_; lean_object* v_l_1311_; lean_object* v_r_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1574_; 
v_size_1308_ = lean_ctor_get(v_t_1307_, 0);
v_k_1309_ = lean_ctor_get(v_t_1307_, 1);
v_v_1310_ = lean_ctor_get(v_t_1307_, 2);
v_l_1311_ = lean_ctor_get(v_t_1307_, 3);
v_r_1312_ = lean_ctor_get(v_t_1307_, 4);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_t_1307_);
if (v_isSharedCheck_1574_ == 0)
{
v___x_1314_ = v_t_1307_;
v_isShared_1315_ = v_isSharedCheck_1574_;
goto v_resetjp_1313_;
}
else
{
lean_inc(v_r_1312_);
lean_inc(v_l_1311_);
lean_inc(v_v_1310_);
lean_inc(v_k_1309_);
lean_inc(v_size_1308_);
lean_dec(v_t_1307_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1574_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
uint8_t v___x_1316_; 
lean_inc(v_k_1309_);
lean_inc(v_k_1305_);
v___x_1316_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_cmpModPrivate(v_k_1305_, v_k_1309_);
switch(v___x_1316_)
{
case 0:
{
lean_object* v_impl_1317_; lean_object* v___x_1318_; 
lean_dec(v_size_1308_);
v_impl_1317_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(v_k_1305_, v_v_1306_, v_l_1311_);
v___x_1318_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_1312_))
{
lean_object* v_size_1319_; lean_object* v_size_1320_; lean_object* v_k_1321_; lean_object* v_v_1322_; lean_object* v_l_1323_; lean_object* v_r_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; uint8_t v___x_1327_; 
v_size_1319_ = lean_ctor_get(v_r_1312_, 0);
v_size_1320_ = lean_ctor_get(v_impl_1317_, 0);
v_k_1321_ = lean_ctor_get(v_impl_1317_, 1);
v_v_1322_ = lean_ctor_get(v_impl_1317_, 2);
v_l_1323_ = lean_ctor_get(v_impl_1317_, 3);
v_r_1324_ = lean_ctor_get(v_impl_1317_, 4);
lean_inc(v_r_1324_);
v___x_1325_ = lean_unsigned_to_nat(3u);
v___x_1326_ = lean_nat_mul(v___x_1325_, v_size_1319_);
v___x_1327_ = lean_nat_dec_lt(v___x_1326_, v_size_1320_);
lean_dec(v___x_1326_);
if (v___x_1327_ == 0)
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1331_; 
lean_dec(v_r_1324_);
v___x_1328_ = lean_nat_add(v___x_1318_, v_size_1320_);
v___x_1329_ = lean_nat_add(v___x_1328_, v_size_1319_);
lean_dec(v___x_1328_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 3, v_impl_1317_);
lean_ctor_set(v___x_1314_, 0, v___x_1329_);
v___x_1331_ = v___x_1314_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1332_; 
v_reuseFailAlloc_1332_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1332_, 0, v___x_1329_);
lean_ctor_set(v_reuseFailAlloc_1332_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1332_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1332_, 3, v_impl_1317_);
lean_ctor_set(v_reuseFailAlloc_1332_, 4, v_r_1312_);
v___x_1331_ = v_reuseFailAlloc_1332_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
return v___x_1331_;
}
}
else
{
lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1389_; 
lean_inc(v_l_1323_);
lean_inc(v_v_1322_);
lean_inc(v_k_1321_);
lean_inc(v_size_1320_);
v_isSharedCheck_1389_ = !lean_is_exclusive(v_impl_1317_);
if (v_isSharedCheck_1389_ == 0)
{
lean_object* v_unused_1390_; lean_object* v_unused_1391_; lean_object* v_unused_1392_; lean_object* v_unused_1393_; lean_object* v_unused_1394_; 
v_unused_1390_ = lean_ctor_get(v_impl_1317_, 4);
lean_dec(v_unused_1390_);
v_unused_1391_ = lean_ctor_get(v_impl_1317_, 3);
lean_dec(v_unused_1391_);
v_unused_1392_ = lean_ctor_get(v_impl_1317_, 2);
lean_dec(v_unused_1392_);
v_unused_1393_ = lean_ctor_get(v_impl_1317_, 1);
lean_dec(v_unused_1393_);
v_unused_1394_ = lean_ctor_get(v_impl_1317_, 0);
lean_dec(v_unused_1394_);
v___x_1334_ = v_impl_1317_;
v_isShared_1335_ = v_isSharedCheck_1389_;
goto v_resetjp_1333_;
}
else
{
lean_dec(v_impl_1317_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1389_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v_size_1336_; lean_object* v_size_1337_; lean_object* v_k_1338_; lean_object* v_v_1339_; lean_object* v_l_1340_; lean_object* v_r_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; uint8_t v___x_1344_; 
v_size_1336_ = lean_ctor_get(v_l_1323_, 0);
v_size_1337_ = lean_ctor_get(v_r_1324_, 0);
v_k_1338_ = lean_ctor_get(v_r_1324_, 1);
v_v_1339_ = lean_ctor_get(v_r_1324_, 2);
v_l_1340_ = lean_ctor_get(v_r_1324_, 3);
v_r_1341_ = lean_ctor_get(v_r_1324_, 4);
v___x_1342_ = lean_unsigned_to_nat(2u);
v___x_1343_ = lean_nat_mul(v___x_1342_, v_size_1336_);
v___x_1344_ = lean_nat_dec_lt(v_size_1337_, v___x_1343_);
lean_dec(v___x_1343_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1373_; 
lean_inc(v_r_1341_);
lean_inc(v_l_1340_);
lean_inc(v_v_1339_);
lean_inc(v_k_1338_);
v_isSharedCheck_1373_ = !lean_is_exclusive(v_r_1324_);
if (v_isSharedCheck_1373_ == 0)
{
lean_object* v_unused_1374_; lean_object* v_unused_1375_; lean_object* v_unused_1376_; lean_object* v_unused_1377_; lean_object* v_unused_1378_; 
v_unused_1374_ = lean_ctor_get(v_r_1324_, 4);
lean_dec(v_unused_1374_);
v_unused_1375_ = lean_ctor_get(v_r_1324_, 3);
lean_dec(v_unused_1375_);
v_unused_1376_ = lean_ctor_get(v_r_1324_, 2);
lean_dec(v_unused_1376_);
v_unused_1377_ = lean_ctor_get(v_r_1324_, 1);
lean_dec(v_unused_1377_);
v_unused_1378_ = lean_ctor_get(v_r_1324_, 0);
lean_dec(v_unused_1378_);
v___x_1346_ = v_r_1324_;
v_isShared_1347_ = v_isSharedCheck_1373_;
goto v_resetjp_1345_;
}
else
{
lean_dec(v_r_1324_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1373_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___x_1361_; lean_object* v___y_1363_; 
v___x_1348_ = lean_nat_add(v___x_1318_, v_size_1320_);
lean_dec(v_size_1320_);
v___x_1349_ = lean_nat_add(v___x_1348_, v_size_1319_);
lean_dec(v___x_1348_);
v___x_1361_ = lean_nat_add(v___x_1318_, v_size_1336_);
if (!lean_is_scalar(v_l_1340_))
{
lean_object* v_size_1371_; 
v_size_1371_ = lean_ctor_get(v_l_1340_, 0);
lean_inc(v_size_1371_);
v___y_1363_ = v_size_1371_;
goto v___jp_1362_;
}
else
{
lean_object* v___x_1372_; 
v___x_1372_ = lean_unsigned_to_nat(0u);
v___y_1363_ = v___x_1372_;
goto v___jp_1362_;
}
v___jp_1350_:
{
lean_object* v___x_1354_; lean_object* v___x_1356_; 
v___x_1354_ = lean_nat_add(v___y_1351_, v___y_1353_);
lean_dec(v___y_1353_);
lean_dec(v___y_1351_);
if (v_isShared_1347_ == 0)
{
lean_ctor_set(v___x_1346_, 4, v_r_1312_);
lean_ctor_set(v___x_1346_, 3, v_r_1341_);
lean_ctor_set(v___x_1346_, 2, v_v_1310_);
lean_ctor_set(v___x_1346_, 1, v_k_1309_);
lean_ctor_set(v___x_1346_, 0, v___x_1354_);
v___x_1356_ = v___x_1346_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v___x_1354_);
lean_ctor_set(v_reuseFailAlloc_1360_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1360_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1360_, 3, v_r_1341_);
lean_ctor_set(v_reuseFailAlloc_1360_, 4, v_r_1312_);
v___x_1356_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
lean_object* v___x_1358_; 
if (v_isShared_1335_ == 0)
{
lean_ctor_set(v___x_1334_, 4, v___x_1356_);
lean_ctor_set(v___x_1334_, 3, v___y_1352_);
lean_ctor_set(v___x_1334_, 2, v_v_1339_);
lean_ctor_set(v___x_1334_, 1, v_k_1338_);
lean_ctor_set(v___x_1334_, 0, v___x_1349_);
v___x_1358_ = v___x_1334_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v___x_1349_);
lean_ctor_set(v_reuseFailAlloc_1359_, 1, v_k_1338_);
lean_ctor_set(v_reuseFailAlloc_1359_, 2, v_v_1339_);
lean_ctor_set(v_reuseFailAlloc_1359_, 3, v___y_1352_);
lean_ctor_set(v_reuseFailAlloc_1359_, 4, v___x_1356_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
return v___x_1358_;
}
}
}
v___jp_1362_:
{
lean_object* v___x_1364_; lean_object* v___x_1366_; 
v___x_1364_ = lean_nat_add(v___x_1361_, v___y_1363_);
lean_dec(v___y_1363_);
lean_dec(v___x_1361_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v_l_1340_);
lean_ctor_set(v___x_1314_, 3, v_l_1323_);
lean_ctor_set(v___x_1314_, 2, v_v_1322_);
lean_ctor_set(v___x_1314_, 1, v_k_1321_);
lean_ctor_set(v___x_1314_, 0, v___x_1364_);
v___x_1366_ = v___x_1314_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v___x_1364_);
lean_ctor_set(v_reuseFailAlloc_1370_, 1, v_k_1321_);
lean_ctor_set(v_reuseFailAlloc_1370_, 2, v_v_1322_);
lean_ctor_set(v_reuseFailAlloc_1370_, 3, v_l_1323_);
lean_ctor_set(v_reuseFailAlloc_1370_, 4, v_l_1340_);
v___x_1366_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
lean_object* v___x_1367_; 
v___x_1367_ = lean_nat_add(v___x_1318_, v_size_1319_);
if (!lean_is_scalar(v_r_1341_))
{
lean_object* v_size_1368_; 
v_size_1368_ = lean_ctor_get(v_r_1341_, 0);
lean_inc(v_size_1368_);
v___y_1351_ = v___x_1367_;
v___y_1352_ = v___x_1366_;
v___y_1353_ = v_size_1368_;
goto v___jp_1350_;
}
else
{
lean_object* v___x_1369_; 
v___x_1369_ = lean_unsigned_to_nat(0u);
v___y_1351_ = v___x_1367_;
v___y_1352_ = v___x_1366_;
v___y_1353_ = v___x_1369_;
goto v___jp_1350_;
}
}
}
}
}
else
{
lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1384_; 
v___x_1379_ = lean_nat_add(v___x_1318_, v_size_1320_);
lean_dec(v_size_1320_);
v___x_1380_ = lean_nat_add(v___x_1379_, v_size_1319_);
lean_dec(v___x_1379_);
v___x_1381_ = lean_nat_add(v___x_1318_, v_size_1319_);
v___x_1382_ = lean_nat_add(v___x_1381_, v_size_1337_);
lean_dec(v___x_1381_);
if (v_isShared_1335_ == 0)
{
lean_ctor_set(v___x_1334_, 4, v_r_1312_);
lean_ctor_set(v___x_1334_, 3, v_r_1324_);
lean_ctor_set(v___x_1334_, 2, v_v_1310_);
lean_ctor_set(v___x_1334_, 1, v_k_1309_);
lean_ctor_set(v___x_1334_, 0, v___x_1382_);
v___x_1384_ = v___x_1334_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v___x_1382_);
lean_ctor_set(v_reuseFailAlloc_1388_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1388_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1388_, 3, v_r_1324_);
lean_ctor_set(v_reuseFailAlloc_1388_, 4, v_r_1312_);
v___x_1384_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
lean_object* v___x_1386_; 
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v___x_1384_);
lean_ctor_set(v___x_1314_, 3, v_l_1323_);
lean_ctor_set(v___x_1314_, 2, v_v_1322_);
lean_ctor_set(v___x_1314_, 1, v_k_1321_);
lean_ctor_set(v___x_1314_, 0, v___x_1380_);
v___x_1386_ = v___x_1314_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v___x_1380_);
lean_ctor_set(v_reuseFailAlloc_1387_, 1, v_k_1321_);
lean_ctor_set(v_reuseFailAlloc_1387_, 2, v_v_1322_);
lean_ctor_set(v_reuseFailAlloc_1387_, 3, v_l_1323_);
lean_ctor_set(v_reuseFailAlloc_1387_, 4, v___x_1384_);
v___x_1386_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
return v___x_1386_;
}
}
}
}
}
}
else
{
lean_object* v_l_1395_; 
v_l_1395_ = lean_ctor_get(v_impl_1317_, 3);
if (!lean_is_scalar(v_l_1395_))
{
lean_object* v_r_1396_; lean_object* v_k_1397_; lean_object* v_v_1398_; lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1409_; 
lean_inc_ref(v_l_1395_);
v_r_1396_ = lean_ctor_get(v_impl_1317_, 4);
v_k_1397_ = lean_ctor_get(v_impl_1317_, 1);
v_v_1398_ = lean_ctor_get(v_impl_1317_, 2);
v_isSharedCheck_1409_ = !lean_is_exclusive(v_impl_1317_);
if (v_isSharedCheck_1409_ == 0)
{
lean_object* v_unused_1410_; lean_object* v_unused_1411_; 
v_unused_1410_ = lean_ctor_get(v_impl_1317_, 3);
lean_dec(v_unused_1410_);
v_unused_1411_ = lean_ctor_get(v_impl_1317_, 0);
lean_dec(v_unused_1411_);
v___x_1400_ = v_impl_1317_;
v_isShared_1401_ = v_isSharedCheck_1409_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_r_1396_);
lean_inc(v_v_1398_);
lean_inc(v_k_1397_);
lean_dec(v_impl_1317_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1409_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v___x_1402_; lean_object* v___x_1404_; 
v___x_1402_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1396_);
if (v_isShared_1401_ == 0)
{
lean_ctor_set(v___x_1400_, 3, v_r_1396_);
lean_ctor_set(v___x_1400_, 2, v_v_1310_);
lean_ctor_set(v___x_1400_, 1, v_k_1309_);
lean_ctor_set(v___x_1400_, 0, v___x_1318_);
v___x_1404_ = v___x_1400_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v___x_1318_);
lean_ctor_set(v_reuseFailAlloc_1408_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1408_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1408_, 3, v_r_1396_);
lean_ctor_set(v_reuseFailAlloc_1408_, 4, v_r_1396_);
v___x_1404_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
lean_object* v___x_1406_; 
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v___x_1404_);
lean_ctor_set(v___x_1314_, 3, v_l_1395_);
lean_ctor_set(v___x_1314_, 2, v_v_1398_);
lean_ctor_set(v___x_1314_, 1, v_k_1397_);
lean_ctor_set(v___x_1314_, 0, v___x_1402_);
v___x_1406_ = v___x_1314_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v___x_1402_);
lean_ctor_set(v_reuseFailAlloc_1407_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1407_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1407_, 3, v_l_1395_);
lean_ctor_set(v_reuseFailAlloc_1407_, 4, v___x_1404_);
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
else
{
lean_object* v_r_1412_; 
v_r_1412_ = lean_ctor_get(v_impl_1317_, 4);
lean_inc(v_r_1412_);
if (!lean_is_scalar(v_r_1412_))
{
lean_object* v_k_1413_; lean_object* v_v_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1437_; 
lean_inc(v_l_1395_);
v_k_1413_ = lean_ctor_get(v_impl_1317_, 1);
v_v_1414_ = lean_ctor_get(v_impl_1317_, 2);
v_isSharedCheck_1437_ = !lean_is_exclusive(v_impl_1317_);
if (v_isSharedCheck_1437_ == 0)
{
lean_object* v_unused_1438_; lean_object* v_unused_1439_; lean_object* v_unused_1440_; 
v_unused_1438_ = lean_ctor_get(v_impl_1317_, 4);
lean_dec(v_unused_1438_);
v_unused_1439_ = lean_ctor_get(v_impl_1317_, 3);
lean_dec(v_unused_1439_);
v_unused_1440_ = lean_ctor_get(v_impl_1317_, 0);
lean_dec(v_unused_1440_);
v___x_1416_ = v_impl_1317_;
v_isShared_1417_ = v_isSharedCheck_1437_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_v_1414_);
lean_inc(v_k_1413_);
lean_dec(v_impl_1317_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1437_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v_k_1418_; lean_object* v_v_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1433_; 
v_k_1418_ = lean_ctor_get(v_r_1412_, 1);
v_v_1419_ = lean_ctor_get(v_r_1412_, 2);
v_isSharedCheck_1433_ = !lean_is_exclusive(v_r_1412_);
if (v_isSharedCheck_1433_ == 0)
{
lean_object* v_unused_1434_; lean_object* v_unused_1435_; lean_object* v_unused_1436_; 
v_unused_1434_ = lean_ctor_get(v_r_1412_, 4);
lean_dec(v_unused_1434_);
v_unused_1435_ = lean_ctor_get(v_r_1412_, 3);
lean_dec(v_unused_1435_);
v_unused_1436_ = lean_ctor_get(v_r_1412_, 0);
lean_dec(v_unused_1436_);
v___x_1421_ = v_r_1412_;
v_isShared_1422_ = v_isSharedCheck_1433_;
goto v_resetjp_1420_;
}
else
{
lean_inc(v_v_1419_);
lean_inc(v_k_1418_);
lean_dec(v_r_1412_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1433_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v___x_1423_; lean_object* v___x_1425_; 
v___x_1423_ = lean_unsigned_to_nat(3u);
if (v_isShared_1422_ == 0)
{
lean_ctor_set(v___x_1421_, 4, v_l_1395_);
lean_ctor_set(v___x_1421_, 3, v_l_1395_);
lean_ctor_set(v___x_1421_, 2, v_v_1414_);
lean_ctor_set(v___x_1421_, 1, v_k_1413_);
lean_ctor_set(v___x_1421_, 0, v___x_1318_);
v___x_1425_ = v___x_1421_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1318_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v_k_1413_);
lean_ctor_set(v_reuseFailAlloc_1432_, 2, v_v_1414_);
lean_ctor_set(v_reuseFailAlloc_1432_, 3, v_l_1395_);
lean_ctor_set(v_reuseFailAlloc_1432_, 4, v_l_1395_);
v___x_1425_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
lean_object* v___x_1427_; 
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v_l_1395_);
lean_ctor_set(v___x_1416_, 2, v_v_1310_);
lean_ctor_set(v___x_1416_, 1, v_k_1309_);
lean_ctor_set(v___x_1416_, 0, v___x_1318_);
v___x_1427_ = v___x_1416_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v___x_1318_);
lean_ctor_set(v_reuseFailAlloc_1431_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1431_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1431_, 3, v_l_1395_);
lean_ctor_set(v_reuseFailAlloc_1431_, 4, v_l_1395_);
v___x_1427_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
lean_object* v___x_1429_; 
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v___x_1427_);
lean_ctor_set(v___x_1314_, 3, v___x_1425_);
lean_ctor_set(v___x_1314_, 2, v_v_1419_);
lean_ctor_set(v___x_1314_, 1, v_k_1418_);
lean_ctor_set(v___x_1314_, 0, v___x_1423_);
v___x_1429_ = v___x_1314_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v___x_1423_);
lean_ctor_set(v_reuseFailAlloc_1430_, 1, v_k_1418_);
lean_ctor_set(v_reuseFailAlloc_1430_, 2, v_v_1419_);
lean_ctor_set(v_reuseFailAlloc_1430_, 3, v___x_1425_);
lean_ctor_set(v_reuseFailAlloc_1430_, 4, v___x_1427_);
v___x_1429_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
return v___x_1429_;
}
}
}
}
}
}
else
{
lean_object* v___x_1441_; lean_object* v___x_1443_; 
v___x_1441_ = lean_unsigned_to_nat(2u);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v_r_1412_);
lean_ctor_set(v___x_1314_, 3, v_impl_1317_);
lean_ctor_set(v___x_1314_, 0, v___x_1441_);
v___x_1443_ = v___x_1314_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v___x_1441_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1444_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1444_, 3, v_impl_1317_);
lean_ctor_set(v_reuseFailAlloc_1444_, 4, v_r_1412_);
v___x_1443_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
return v___x_1443_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1446_; 
lean_dec(v_v_1310_);
lean_dec(v_k_1309_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 2, v_v_1306_);
lean_ctor_set(v___x_1314_, 1, v_k_1305_);
v___x_1446_ = v___x_1314_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v_size_1308_);
lean_ctor_set(v_reuseFailAlloc_1447_, 1, v_k_1305_);
lean_ctor_set(v_reuseFailAlloc_1447_, 2, v_v_1306_);
lean_ctor_set(v_reuseFailAlloc_1447_, 3, v_l_1311_);
lean_ctor_set(v_reuseFailAlloc_1447_, 4, v_r_1312_);
v___x_1446_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
return v___x_1446_;
}
}
case 2:
{
lean_object* v_impl_1448_; lean_object* v___x_1449_; 
lean_dec(v_size_1308_);
v_impl_1448_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(v_k_1305_, v_v_1306_, v_r_1312_);
v___x_1449_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_1311_))
{
lean_object* v_size_1450_; lean_object* v_size_1451_; lean_object* v_k_1452_; lean_object* v_v_1453_; lean_object* v_l_1454_; lean_object* v_r_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v___x_1458_; 
v_size_1450_ = lean_ctor_get(v_l_1311_, 0);
v_size_1451_ = lean_ctor_get(v_impl_1448_, 0);
v_k_1452_ = lean_ctor_get(v_impl_1448_, 1);
v_v_1453_ = lean_ctor_get(v_impl_1448_, 2);
v_l_1454_ = lean_ctor_get(v_impl_1448_, 3);
lean_inc(v_l_1454_);
v_r_1455_ = lean_ctor_get(v_impl_1448_, 4);
v___x_1456_ = lean_unsigned_to_nat(3u);
v___x_1457_ = lean_nat_mul(v___x_1456_, v_size_1450_);
v___x_1458_ = lean_nat_dec_lt(v___x_1457_, v_size_1451_);
lean_dec(v___x_1457_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1462_; 
lean_dec(v_l_1454_);
v___x_1459_ = lean_nat_add(v___x_1449_, v_size_1450_);
v___x_1460_ = lean_nat_add(v___x_1459_, v_size_1451_);
lean_dec(v___x_1459_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v_impl_1448_);
lean_ctor_set(v___x_1314_, 0, v___x_1460_);
v___x_1462_ = v___x_1314_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1463_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1463_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1463_, 3, v_l_1311_);
lean_ctor_set(v_reuseFailAlloc_1463_, 4, v_impl_1448_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
else
{
lean_object* v___x_1465_; uint8_t v_isShared_1466_; uint8_t v_isSharedCheck_1518_; 
lean_inc(v_r_1455_);
lean_inc(v_v_1453_);
lean_inc(v_k_1452_);
lean_inc(v_size_1451_);
v_isSharedCheck_1518_ = !lean_is_exclusive(v_impl_1448_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; lean_object* v_unused_1520_; lean_object* v_unused_1521_; lean_object* v_unused_1522_; lean_object* v_unused_1523_; 
v_unused_1519_ = lean_ctor_get(v_impl_1448_, 4);
lean_dec(v_unused_1519_);
v_unused_1520_ = lean_ctor_get(v_impl_1448_, 3);
lean_dec(v_unused_1520_);
v_unused_1521_ = lean_ctor_get(v_impl_1448_, 2);
lean_dec(v_unused_1521_);
v_unused_1522_ = lean_ctor_get(v_impl_1448_, 1);
lean_dec(v_unused_1522_);
v_unused_1523_ = lean_ctor_get(v_impl_1448_, 0);
lean_dec(v_unused_1523_);
v___x_1465_ = v_impl_1448_;
v_isShared_1466_ = v_isSharedCheck_1518_;
goto v_resetjp_1464_;
}
else
{
lean_dec(v_impl_1448_);
v___x_1465_ = lean_box(0);
v_isShared_1466_ = v_isSharedCheck_1518_;
goto v_resetjp_1464_;
}
v_resetjp_1464_:
{
lean_object* v_size_1467_; lean_object* v_k_1468_; lean_object* v_v_1469_; lean_object* v_l_1470_; lean_object* v_r_1471_; lean_object* v_size_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; uint8_t v___x_1475_; 
v_size_1467_ = lean_ctor_get(v_l_1454_, 0);
v_k_1468_ = lean_ctor_get(v_l_1454_, 1);
v_v_1469_ = lean_ctor_get(v_l_1454_, 2);
v_l_1470_ = lean_ctor_get(v_l_1454_, 3);
v_r_1471_ = lean_ctor_get(v_l_1454_, 4);
v_size_1472_ = lean_ctor_get(v_r_1455_, 0);
v___x_1473_ = lean_unsigned_to_nat(2u);
v___x_1474_ = lean_nat_mul(v___x_1473_, v_size_1472_);
v___x_1475_ = lean_nat_dec_lt(v_size_1467_, v___x_1474_);
lean_dec(v___x_1474_);
if (v___x_1475_ == 0)
{
lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1503_; 
lean_inc(v_r_1471_);
lean_inc(v_l_1470_);
lean_inc(v_v_1469_);
lean_inc(v_k_1468_);
v_isSharedCheck_1503_ = !lean_is_exclusive(v_l_1454_);
if (v_isSharedCheck_1503_ == 0)
{
lean_object* v_unused_1504_; lean_object* v_unused_1505_; lean_object* v_unused_1506_; lean_object* v_unused_1507_; lean_object* v_unused_1508_; 
v_unused_1504_ = lean_ctor_get(v_l_1454_, 4);
lean_dec(v_unused_1504_);
v_unused_1505_ = lean_ctor_get(v_l_1454_, 3);
lean_dec(v_unused_1505_);
v_unused_1506_ = lean_ctor_get(v_l_1454_, 2);
lean_dec(v_unused_1506_);
v_unused_1507_ = lean_ctor_get(v_l_1454_, 1);
lean_dec(v_unused_1507_);
v_unused_1508_ = lean_ctor_get(v_l_1454_, 0);
lean_dec(v_unused_1508_);
v___x_1477_ = v_l_1454_;
v_isShared_1478_ = v_isSharedCheck_1503_;
goto v_resetjp_1476_;
}
else
{
lean_dec(v_l_1454_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1503_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___y_1482_; lean_object* v___y_1483_; lean_object* v___y_1484_; lean_object* v___y_1493_; 
v___x_1479_ = lean_nat_add(v___x_1449_, v_size_1450_);
v___x_1480_ = lean_nat_add(v___x_1479_, v_size_1451_);
lean_dec(v_size_1451_);
if (!lean_is_scalar(v_l_1470_))
{
lean_object* v_size_1501_; 
v_size_1501_ = lean_ctor_get(v_l_1470_, 0);
lean_inc(v_size_1501_);
v___y_1493_ = v_size_1501_;
goto v___jp_1492_;
}
else
{
lean_object* v___x_1502_; 
v___x_1502_ = lean_unsigned_to_nat(0u);
v___y_1493_ = v___x_1502_;
goto v___jp_1492_;
}
v___jp_1481_:
{
lean_object* v___x_1485_; lean_object* v___x_1487_; 
v___x_1485_ = lean_nat_add(v___y_1483_, v___y_1484_);
lean_dec(v___y_1484_);
lean_dec(v___y_1483_);
if (v_isShared_1478_ == 0)
{
lean_ctor_set(v___x_1477_, 4, v_r_1455_);
lean_ctor_set(v___x_1477_, 3, v_r_1471_);
lean_ctor_set(v___x_1477_, 2, v_v_1453_);
lean_ctor_set(v___x_1477_, 1, v_k_1452_);
lean_ctor_set(v___x_1477_, 0, v___x_1485_);
v___x_1487_ = v___x_1477_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v___x_1485_);
lean_ctor_set(v_reuseFailAlloc_1491_, 1, v_k_1452_);
lean_ctor_set(v_reuseFailAlloc_1491_, 2, v_v_1453_);
lean_ctor_set(v_reuseFailAlloc_1491_, 3, v_r_1471_);
lean_ctor_set(v_reuseFailAlloc_1491_, 4, v_r_1455_);
v___x_1487_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
lean_object* v___x_1489_; 
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 4, v___x_1487_);
lean_ctor_set(v___x_1465_, 3, v___y_1482_);
lean_ctor_set(v___x_1465_, 2, v_v_1469_);
lean_ctor_set(v___x_1465_, 1, v_k_1468_);
lean_ctor_set(v___x_1465_, 0, v___x_1480_);
v___x_1489_ = v___x_1465_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v___x_1480_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v_k_1468_);
lean_ctor_set(v_reuseFailAlloc_1490_, 2, v_v_1469_);
lean_ctor_set(v_reuseFailAlloc_1490_, 3, v___y_1482_);
lean_ctor_set(v_reuseFailAlloc_1490_, 4, v___x_1487_);
v___x_1489_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
return v___x_1489_;
}
}
}
v___jp_1492_:
{
lean_object* v___x_1494_; lean_object* v___x_1496_; 
v___x_1494_ = lean_nat_add(v___x_1479_, v___y_1493_);
lean_dec(v___y_1493_);
lean_dec(v___x_1479_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v_l_1470_);
lean_ctor_set(v___x_1314_, 0, v___x_1494_);
v___x_1496_ = v___x_1314_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v___x_1494_);
lean_ctor_set(v_reuseFailAlloc_1500_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1500_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1500_, 3, v_l_1311_);
lean_ctor_set(v_reuseFailAlloc_1500_, 4, v_l_1470_);
v___x_1496_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
lean_object* v___x_1497_; 
v___x_1497_ = lean_nat_add(v___x_1449_, v_size_1472_);
if (!lean_is_scalar(v_r_1471_))
{
lean_object* v_size_1498_; 
v_size_1498_ = lean_ctor_get(v_r_1471_, 0);
lean_inc(v_size_1498_);
v___y_1482_ = v___x_1496_;
v___y_1483_ = v___x_1497_;
v___y_1484_ = v_size_1498_;
goto v___jp_1481_;
}
else
{
lean_object* v___x_1499_; 
v___x_1499_ = lean_unsigned_to_nat(0u);
v___y_1482_ = v___x_1496_;
v___y_1483_ = v___x_1497_;
v___y_1484_ = v___x_1499_;
goto v___jp_1481_;
}
}
}
}
}
else
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1513_; 
v___x_1509_ = lean_nat_add(v___x_1449_, v_size_1450_);
v___x_1510_ = lean_nat_add(v___x_1509_, v_size_1451_);
lean_dec(v_size_1451_);
v___x_1511_ = lean_nat_add(v___x_1509_, v_size_1467_);
lean_dec(v___x_1509_);
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 4, v_l_1454_);
lean_ctor_set(v___x_1465_, 3, v_l_1311_);
lean_ctor_set(v___x_1465_, 2, v_v_1310_);
lean_ctor_set(v___x_1465_, 1, v_k_1309_);
lean_ctor_set(v___x_1465_, 0, v___x_1511_);
v___x_1513_ = v___x_1465_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___x_1511_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1517_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1517_, 3, v_l_1311_);
lean_ctor_set(v_reuseFailAlloc_1517_, 4, v_l_1454_);
v___x_1513_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
lean_object* v___x_1515_; 
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v_r_1455_);
lean_ctor_set(v___x_1314_, 3, v___x_1513_);
lean_ctor_set(v___x_1314_, 2, v_v_1453_);
lean_ctor_set(v___x_1314_, 1, v_k_1452_);
lean_ctor_set(v___x_1314_, 0, v___x_1510_);
v___x_1515_ = v___x_1314_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1510_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_k_1452_);
lean_ctor_set(v_reuseFailAlloc_1516_, 2, v_v_1453_);
lean_ctor_set(v_reuseFailAlloc_1516_, 3, v___x_1513_);
lean_ctor_set(v_reuseFailAlloc_1516_, 4, v_r_1455_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
}
}
}
}
}
}
else
{
lean_object* v_l_1524_; 
v_l_1524_ = lean_ctor_get(v_impl_1448_, 3);
lean_inc(v_l_1524_);
if (!lean_is_scalar(v_l_1524_))
{
lean_object* v_r_1525_; lean_object* v_k_1526_; lean_object* v_v_1527_; lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1550_; 
v_r_1525_ = lean_ctor_get(v_impl_1448_, 4);
v_k_1526_ = lean_ctor_get(v_impl_1448_, 1);
v_v_1527_ = lean_ctor_get(v_impl_1448_, 2);
v_isSharedCheck_1550_ = !lean_is_exclusive(v_impl_1448_);
if (v_isSharedCheck_1550_ == 0)
{
lean_object* v_unused_1551_; lean_object* v_unused_1552_; 
v_unused_1551_ = lean_ctor_get(v_impl_1448_, 3);
lean_dec(v_unused_1551_);
v_unused_1552_ = lean_ctor_get(v_impl_1448_, 0);
lean_dec(v_unused_1552_);
v___x_1529_ = v_impl_1448_;
v_isShared_1530_ = v_isSharedCheck_1550_;
goto v_resetjp_1528_;
}
else
{
lean_inc(v_r_1525_);
lean_inc(v_v_1527_);
lean_inc(v_k_1526_);
lean_dec(v_impl_1448_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1550_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
lean_object* v_k_1531_; lean_object* v_v_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1546_; 
v_k_1531_ = lean_ctor_get(v_l_1524_, 1);
v_v_1532_ = lean_ctor_get(v_l_1524_, 2);
v_isSharedCheck_1546_ = !lean_is_exclusive(v_l_1524_);
if (v_isSharedCheck_1546_ == 0)
{
lean_object* v_unused_1547_; lean_object* v_unused_1548_; lean_object* v_unused_1549_; 
v_unused_1547_ = lean_ctor_get(v_l_1524_, 4);
lean_dec(v_unused_1547_);
v_unused_1548_ = lean_ctor_get(v_l_1524_, 3);
lean_dec(v_unused_1548_);
v_unused_1549_ = lean_ctor_get(v_l_1524_, 0);
lean_dec(v_unused_1549_);
v___x_1534_ = v_l_1524_;
v_isShared_1535_ = v_isSharedCheck_1546_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_v_1532_);
lean_inc(v_k_1531_);
lean_dec(v_l_1524_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1546_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1536_; lean_object* v___x_1538_; 
v___x_1536_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1525_, 2);
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 4, v_r_1525_);
lean_ctor_set(v___x_1534_, 3, v_r_1525_);
lean_ctor_set(v___x_1534_, 2, v_v_1310_);
lean_ctor_set(v___x_1534_, 1, v_k_1309_);
lean_ctor_set(v___x_1534_, 0, v___x_1449_);
v___x_1538_ = v___x_1534_;
goto v_reusejp_1537_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v___x_1449_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1545_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1545_, 3, v_r_1525_);
lean_ctor_set(v_reuseFailAlloc_1545_, 4, v_r_1525_);
v___x_1538_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1537_;
}
v_reusejp_1537_:
{
lean_object* v___x_1540_; 
lean_inc(v_r_1525_);
if (v_isShared_1530_ == 0)
{
lean_ctor_set(v___x_1529_, 3, v_r_1525_);
lean_ctor_set(v___x_1529_, 0, v___x_1449_);
v___x_1540_ = v___x_1529_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v___x_1449_);
lean_ctor_set(v_reuseFailAlloc_1544_, 1, v_k_1526_);
lean_ctor_set(v_reuseFailAlloc_1544_, 2, v_v_1527_);
lean_ctor_set(v_reuseFailAlloc_1544_, 3, v_r_1525_);
lean_ctor_set(v_reuseFailAlloc_1544_, 4, v_r_1525_);
v___x_1540_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
lean_object* v___x_1542_; 
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v___x_1540_);
lean_ctor_set(v___x_1314_, 3, v___x_1538_);
lean_ctor_set(v___x_1314_, 2, v_v_1532_);
lean_ctor_set(v___x_1314_, 1, v_k_1531_);
lean_ctor_set(v___x_1314_, 0, v___x_1536_);
v___x_1542_ = v___x_1314_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v___x_1536_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v_k_1531_);
lean_ctor_set(v_reuseFailAlloc_1543_, 2, v_v_1532_);
lean_ctor_set(v_reuseFailAlloc_1543_, 3, v___x_1538_);
lean_ctor_set(v_reuseFailAlloc_1543_, 4, v___x_1540_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
return v___x_1542_;
}
}
}
}
}
}
else
{
lean_object* v_r_1553_; 
v_r_1553_ = lean_ctor_get(v_impl_1448_, 4);
lean_inc(v_r_1553_);
if (!lean_is_scalar(v_r_1553_))
{
lean_object* v_k_1554_; lean_object* v_v_1555_; lean_object* v___x_1557_; uint8_t v_isShared_1558_; uint8_t v_isSharedCheck_1566_; 
v_k_1554_ = lean_ctor_get(v_impl_1448_, 1);
v_v_1555_ = lean_ctor_get(v_impl_1448_, 2);
v_isSharedCheck_1566_ = !lean_is_exclusive(v_impl_1448_);
if (v_isSharedCheck_1566_ == 0)
{
lean_object* v_unused_1567_; lean_object* v_unused_1568_; lean_object* v_unused_1569_; 
v_unused_1567_ = lean_ctor_get(v_impl_1448_, 4);
lean_dec(v_unused_1567_);
v_unused_1568_ = lean_ctor_get(v_impl_1448_, 3);
lean_dec(v_unused_1568_);
v_unused_1569_ = lean_ctor_get(v_impl_1448_, 0);
lean_dec(v_unused_1569_);
v___x_1557_ = v_impl_1448_;
v_isShared_1558_ = v_isSharedCheck_1566_;
goto v_resetjp_1556_;
}
else
{
lean_inc(v_v_1555_);
lean_inc(v_k_1554_);
lean_dec(v_impl_1448_);
v___x_1557_ = lean_box(0);
v_isShared_1558_ = v_isSharedCheck_1566_;
goto v_resetjp_1556_;
}
v_resetjp_1556_:
{
lean_object* v___x_1559_; lean_object* v___x_1561_; 
v___x_1559_ = lean_unsigned_to_nat(3u);
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 4, v_l_1524_);
lean_ctor_set(v___x_1557_, 2, v_v_1310_);
lean_ctor_set(v___x_1557_, 1, v_k_1309_);
lean_ctor_set(v___x_1557_, 0, v___x_1449_);
v___x_1561_ = v___x_1557_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v___x_1449_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1565_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1565_, 3, v_l_1524_);
lean_ctor_set(v_reuseFailAlloc_1565_, 4, v_l_1524_);
v___x_1561_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
lean_object* v___x_1563_; 
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v_r_1553_);
lean_ctor_set(v___x_1314_, 3, v___x_1561_);
lean_ctor_set(v___x_1314_, 2, v_v_1555_);
lean_ctor_set(v___x_1314_, 1, v_k_1554_);
lean_ctor_set(v___x_1314_, 0, v___x_1559_);
v___x_1563_ = v___x_1314_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v___x_1559_);
lean_ctor_set(v_reuseFailAlloc_1564_, 1, v_k_1554_);
lean_ctor_set(v_reuseFailAlloc_1564_, 2, v_v_1555_);
lean_ctor_set(v_reuseFailAlloc_1564_, 3, v___x_1561_);
lean_ctor_set(v_reuseFailAlloc_1564_, 4, v_r_1553_);
v___x_1563_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
return v___x_1563_;
}
}
}
}
else
{
lean_object* v___x_1570_; lean_object* v___x_1572_; 
v___x_1570_ = lean_unsigned_to_nat(2u);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 4, v_impl_1448_);
lean_ctor_set(v___x_1314_, 3, v_r_1553_);
lean_ctor_set(v___x_1314_, 0, v___x_1570_);
v___x_1572_ = v___x_1314_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v___x_1570_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v_k_1309_);
lean_ctor_set(v_reuseFailAlloc_1573_, 2, v_v_1310_);
lean_ctor_set(v_reuseFailAlloc_1573_, 3, v_r_1553_);
lean_ctor_set(v_reuseFailAlloc_1573_, 4, v_impl_1448_);
v___x_1572_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
return v___x_1572_;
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
lean_object* v___x_1575_; lean_object* v___x_1576_; 
v___x_1575_ = lean_unsigned_to_nat(1u);
v___x_1576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1575_);
lean_ctor_set(v___x_1576_, 1, v_k_1305_);
lean_ctor_set(v___x_1576_, 2, v_v_1306_);
lean_ctor_set(v___x_1576_, 3, v_t_1307_);
lean_ctor_set(v___x_1576_, 4, v_t_1307_);
return v___x_1576_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(lean_object* v_as_1577_, size_t v_sz_1578_, size_t v_i_1579_, lean_object* v_b_1580_){
_start:
{
lean_object* v___y_1583_; uint8_t v___x_1588_; 
v___x_1588_ = lean_usize_dec_lt(v_i_1579_, v_sz_1578_);
if (v___x_1588_ == 0)
{
uint8_t v_tag_1589_; 
v_tag_1589_ = 0;
struct lean_results_1 _res = {v_b_1580_, v_tag_1589_};
return _res;
}
else
{
lean_object* v_a_1590_; uint8_t v___x_1591_; 
v_a_1590_ = lean_array_uget_borrowed(v_as_1577_, v_i_1579_);
lean_inc(v_b_1580_);
lean_inc(v_a_1590_);
v___x_1591_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_a_1590_, v_b_1580_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1592_ = lean_box(0);
lean_inc(v_a_1590_);
v___x_1593_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(v_a_1590_, v___x_1592_, v_b_1580_);
v___y_1583_ = v___x_1593_;
goto v___jp_1582_;
}
else
{
v___y_1583_ = v_b_1580_;
goto v___jp_1582_;
}
}
v___jp_1582_:
{
size_t v___x_1584_; size_t v___x_1585_; 
v___x_1584_ = ((size_t)1ULL);
v___x_1585_ = lean_usize_add(v_i_1579_, v___x_1584_);
v_i_1579_ = v___x_1585_;
v_b_1580_ = v___y_1583_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg___boxed(lean_object* v_as_1594_, lean_object* v_sz_1595_, lean_object* v_i_1596_, lean_object* v_b_1597_, lean_object* v___y_1598_){
_start:
{
size_t v_sz_boxed_1599_; size_t v_i_boxed_1600_; lean_object* v_res_1601_; 
v_sz_boxed_1599_ = lean_unbox_usize(v_sz_1595_);
lean_dec(v_sz_1595_);
v_i_boxed_1600_ = lean_unbox_usize(v_i_1596_);
lean_dec(v_i_1596_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(v_as_1594_, v_sz_boxed_1599_, v_i_boxed_1600_, v_b_1597_);
v_res_1601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1601_, 0, _res.v0);
}
lean_dec_ref(v_as_1594_);
return v_res_1601_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet(lean_object* v_type_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_){
_start:
{
lean_object* v_set_1608_; lean_object* v___y_1609_; uint8_t v___y_1610_; 
v_set_1608_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Server_Completion_getDotCompletionTypeNames(v_type_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_);
v___y_1609_ = _res.v0;
v___y_1610_ = _res.v1;
}
if (v___y_1610_ == 0)
{
size_t v_sz_1611_; size_t v___x_1612_; lean_object* v___y_1613_; uint8_t v___y_1614_; 
v_sz_1611_ = lean_array_size(v___y_1609_);
v___x_1612_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(v___y_1609_, v_sz_1611_, v___x_1612_, v_set_1608_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
lean_dec(v___y_1609_);
struct lean_results_1 _res = {v___y_1613_, v___y_1614_};
return _res;
}
else
{
uint8_t v_tag_1615_; 
v_tag_1615_ = 1;
struct lean_results_1 _res = {v___y_1609_, v_tag_1615_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet___boxed(lean_object* v_type_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_){
_start:
{
lean_object* v_res_1622_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet(v_type_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_);
v_res_1622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1622_, 0, _res.v0);
}
lean_dec(v_a_1620_);
lean_dec_ref(v_a_1619_);
lean_dec(v_a_1618_);
lean_dec_ref(v_a_1617_);
return v_res_1622_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0(lean_object* v_00_u03b2_1623_, lean_object* v_k_1624_, lean_object* v_t_1625_){
_start:
{
uint8_t v___x_1626_; 
v___x_1626_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_k_1624_, v_t_1625_);
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___boxed(lean_object* v_00_u03b2_1627_, lean_object* v_k_1628_, lean_object* v_t_1629_){
_start:
{
uint8_t v_res_1630_; lean_object* v_r_1631_; 
v_res_1630_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0(v_00_u03b2_1627_, v_k_1628_, v_t_1629_);
v_r_1631_ = lean_box(v_res_1630_);
return v_r_1631_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1(lean_object* v_00_u03b2_1632_, lean_object* v_k_1633_, lean_object* v_v_1634_, lean_object* v_t_1635_, lean_object* v_hl_1636_){
_start:
{
lean_object* v___x_1637_; 
v___x_1637_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__1___redArg(v_k_1633_, v_v_1634_, v_t_1635_);
return v___x_1637_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2(lean_object* v_as_1638_, size_t v_sz_1639_, size_t v_i_1640_, lean_object* v_b_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___redArg(v_as_1638_, v_sz_1639_, v_i_1640_, v_b_1641_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2___boxed(lean_object* v_as_1649_, lean_object* v_sz_1650_, lean_object* v_i_1651_, lean_object* v_b_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
size_t v_sz_boxed_1658_; size_t v_i_boxed_1659_; lean_object* v_res_1660_; 
v_sz_boxed_1658_ = lean_unbox_usize(v_sz_1650_);
lean_dec(v_sz_1650_);
v_i_boxed_1659_ = lean_unbox_usize(v_i_1651_);
lean_dec(v_i_1651_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__2(v_as_1649_, v_sz_boxed_1658_, v_i_boxed_1659_, v_b_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
v_res_1660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1660_, 0, _res.v0);
}
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
lean_dec_ref(v_as_1649_);
return v_res_1660_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf(lean_object* v_e_1661_, lean_object* v_declName_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_){
_start:
{
uint8_t v___y_1669_; uint8_t v___y_1679_; lean_object* v___x_1682_; 
v___x_1682_ = l_Lean_Expr_getAppFn(v_e_1661_);
if (lean_ptr_tag(v___x_1682_) == 4)
{
lean_object* v_declName_1683_; lean_object* v___x_1684_; 
v_declName_1683_ = lean_ctor_get(v___x_1682_, 0);
lean_inc_n(v_declName_1683_, 2);
lean_dec_ref_known(v___x_1682_, 2);
v___x_1684_ = l_Lean_privateToUserName_x3f(v_declName_1683_);
if (!lean_is_scalar(v___x_1684_))
{
lean_object* v_val_1686_; uint8_t v___x_1687_; 
lean_dec(v_declName_1683_);
v_val_1686_ = lean_ctor_get(v___x_1684_, 0);
lean_inc(v_val_1686_);
lean_dec_ref_known(v___x_1684_, 1);
v___x_1687_ = lean_name_eq(v_val_1686_, v_declName_1662_);
lean_dec(v_val_1686_);
v___y_1679_ = v___x_1687_;
goto v___jp_1678_;
}
else
{
uint8_t v___x_1685_; 
v___x_1685_ = lean_name_eq(v_declName_1683_, v_declName_1662_);
lean_dec(v_declName_1683_);
v___y_1679_ = v___x_1685_;
goto v___jp_1678_;
}
}
else
{
uint8_t v___x_1688_; 
lean_dec_ref(v___x_1682_);
v___x_1688_ = 0;
v___y_1669_ = v___x_1688_;
goto v___jp_1668_;
}
v___jp_1668_:
{
lean_object* v___y_1670_; uint8_t v___y_1671_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_unfoldDefinitionGuarded_x3f(v_e_1661_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_);
v___y_1670_ = _res.v0;
v___y_1671_ = _res.v1;
}
if (v___y_1671_ == 0)
{
if (lean_obj_tag(v___y_1670_) == 1)
{
lean_object* v_val_1672_; 
v_val_1672_ = lean_ctor_get(v___y_1670_, 0);
lean_inc(v_val_1672_);
lean_dec_ref_known(v___y_1670_, 1);
v_e_1661_ = v_val_1672_;
goto _start;
}
else
{
uint8_t v_tag_1675_; lean_object* v___x_1676_; 
lean_dec(v___y_1670_);
v_tag_1675_ = 0;
v___x_1676_ = lean_box(v___y_1669_);
struct lean_results_1 _res = {v___x_1676_, v_tag_1675_};
return _res;
}
}
else
{
uint8_t v_tag_1677_; 
v_tag_1677_ = 1;
struct lean_results_1 _res = {v___y_1670_, v_tag_1677_};
return _res;
}
}
v___jp_1678_:
{
if (v___y_1679_ == 0)
{
v___y_1669_ = v___y_1679_;
goto v___jp_1668_;
}
else
{
uint8_t v_tag_1680_; lean_object* v___x_1681_; 
lean_dec_ref(v_e_1661_);
v_tag_1680_ = 0;
v___x_1681_ = lean_box(v___y_1679_);
struct lean_results_1 _res = {v___x_1681_, v_tag_1680_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf___boxed(lean_object* v_e_1689_, lean_object* v_declName_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_){
_start:
{
lean_object* v_res_1696_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf(v_e_1689_, v_declName_1690_, v_a_1691_, v_a_1692_, v_a_1693_, v_a_1694_);
v_res_1696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1696_, 0, _res.v0);
}
lean_dec(v_a_1694_);
lean_dec_ref(v_a_1693_);
lean_dec(v_a_1692_);
lean_dec_ref(v_a_1691_);
lean_dec(v_declName_1690_);
return v_res_1696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0(lean_object* v_k_1697_, lean_object* v_b_1698_, lean_object* v_c_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_){
_start:
{
lean_object* v___x_1705_; 
lean_inc(v___y_1703_);
lean_inc_ref(v___y_1702_);
lean_inc(v___y_1701_);
lean_inc_ref(v___y_1700_);
v___x_1705_ = lean_apply_7(v_k_1697_, v_b_1698_, v_c_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1705_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1705_);
lean_dec_ref(v___x_1705_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0___boxed(lean_object* v_k_1706_, lean_object* v_b_1707_, lean_object* v_c_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_){
_start:
{
lean_object* v_res_1714_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0(v_k_1706_, v_b_1707_, v_c_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v_res_1714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1714_, 0, _res.v0);
}
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
lean_dec(v___y_1710_);
lean_dec_ref(v___y_1709_);
return v_res_1714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(lean_object* v_type_1715_, lean_object* v_k_1716_, uint8_t v_cleanupAnnotations_1717_, uint8_t v_whnfType_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_){
_start:
{
lean_object* v___f_1724_; lean_object* v___y_1725_; uint8_t v___y_1726_; 
v___f_1724_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1724_, 0, v_k_1716_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_1715_, v___f_1724_, v_cleanupAnnotations_1717_, v_whnfType_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
if (v___y_1726_ == 0)
{
uint8_t v_tag_1727_; 
v_tag_1727_ = 0;
struct lean_results_1 _res = {v___y_1725_, v_tag_1727_};
return _res;
}
else
{
uint8_t v_tag_1728_; 
v_tag_1728_ = 1;
struct lean_results_1 _res = {v___y_1725_, v_tag_1728_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___boxed(lean_object* v_type_1729_, lean_object* v_k_1730_, lean_object* v_cleanupAnnotations_1731_, lean_object* v_whnfType_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1738_; uint8_t v_whnfType_boxed_1739_; lean_object* v_res_1740_; 
v_cleanupAnnotations_boxed_1738_ = lean_unbox(v_cleanupAnnotations_1731_);
v_whnfType_boxed_1739_ = lean_unbox(v_whnfType_1732_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(v_type_1729_, v_k_1730_, v_cleanupAnnotations_boxed_1738_, v_whnfType_boxed_1739_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v_res_1740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1740_, 0, _res.v0);
}
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
return v_res_1740_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1(lean_object* v_00_u03b1_1741_, lean_object* v_type_1742_, lean_object* v_k_1743_, uint8_t v_cleanupAnnotations_1744_, uint8_t v_whnfType_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(v_type_1742_, v_k_1743_, v_cleanupAnnotations_1744_, v_whnfType_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___boxed(lean_object* v_00_u03b1_1753_, lean_object* v_type_1754_, lean_object* v_k_1755_, lean_object* v_cleanupAnnotations_1756_, lean_object* v_whnfType_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1763_; uint8_t v_whnfType_boxed_1764_; lean_object* v_res_1765_; 
v_cleanupAnnotations_boxed_1763_ = lean_unbox(v_cleanupAnnotations_1756_);
v_whnfType_boxed_1764_ = lean_unbox(v_whnfType_1757_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1(v_00_u03b1_1753_, v_type_1754_, v_k_1755_, v_cleanupAnnotations_boxed_1763_, v_whnfType_boxed_1764_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_);
v_res_1765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1765_, 0, _res.v0);
}
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
return v_res_1765_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0(lean_object* v_typeName_1769_, lean_object* v_as_1770_, size_t v_sz_1771_, size_t v_i_1772_, lean_object* v_b_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
uint8_t v___x_1779_; 
v___x_1779_ = lean_usize_dec_lt(v_i_1772_, v_sz_1771_);
if (v___x_1779_ == 0)
{
uint8_t v_tag_1780_; 
v_tag_1780_ = 0;
struct lean_results_1 _res = {v_b_1773_, v_tag_1780_};
return _res;
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v_a_1783_; lean_object* v___x_1784_; lean_object* v___y_1785_; uint8_t v___y_1786_; 
lean_dec_ref(v_b_1773_);
v___x_1781_ = lean_box(0);
v___x_1782_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0));
v_a_1783_ = lean_array_uget_borrowed(v_as_1770_, v_i_1772_);
v___x_1784_ = l_Lean_Expr_fvarId_x21(v_a_1783_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_1784_, v___y_1774_, v___y_1776_, v___y_1777_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
if (v___y_1786_ == 0)
{
lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___y_1789_; uint8_t v___y_1790_; 
v___x_1787_ = l_Lean_LocalDecl_type(v___y_1785_);
lean_dec(v___y_1785_);
v___x_1788_ = l_Lean_Expr_consumeMData(v___x_1787_);
lean_dec_ref(v___x_1787_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDefEqToAppOf(v___x_1788_, v_typeName_1769_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
v___y_1789_ = _res.v0;
v___y_1790_ = _res.v1;
}
if (v___y_1790_ == 0)
{
uint8_t v___x_1791_; 
v___x_1791_ = lean_unbox(v___y_1789_);
if (v___x_1791_ == 0)
{
size_t v___x_1792_; size_t v___x_1793_; 
lean_dec(v___y_1789_);
v___x_1792_ = ((size_t)1ULL);
v___x_1793_ = lean_usize_add(v_i_1772_, v___x_1792_);
v_i_1772_ = v___x_1793_;
v_b_1773_ = v___x_1782_;
goto _start;
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; uint8_t v_tag_1798_; 
v___x_1796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1796_, 0, v___y_1789_);
v___x_1797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1797_, 0, v___x_1796_);
lean_ctor_set(v___x_1797_, 1, v___x_1781_);
v_tag_1798_ = 0;
struct lean_results_1 _res = {v___x_1797_, v_tag_1798_};
return _res;
}
}
else
{
uint8_t v_tag_1799_; 
v_tag_1799_ = 1;
struct lean_results_1 _res = {v___y_1789_, v_tag_1799_};
return _res;
}
}
else
{
uint8_t v_tag_1800_; 
v_tag_1800_ = 1;
struct lean_results_1 _res = {v___y_1785_, v_tag_1800_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___boxed(lean_object* v_typeName_1801_, lean_object* v_as_1802_, lean_object* v_sz_1803_, lean_object* v_i_1804_, lean_object* v_b_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_){
_start:
{
size_t v_sz_boxed_1811_; size_t v_i_boxed_1812_; lean_object* v_res_1813_; 
v_sz_boxed_1811_ = lean_unbox_usize(v_sz_1803_);
lean_dec(v_sz_1803_);
v_i_boxed_1812_ = lean_unbox_usize(v_i_1804_);
lean_dec(v_i_1804_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0(v_typeName_1801_, v_as_1802_, v_sz_boxed_1811_, v_i_boxed_1812_, v_b_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_);
v_res_1813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1813_, 0, _res.v0);
}
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
lean_dec_ref(v_as_1802_);
lean_dec(v_typeName_1801_);
return v_res_1813_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0(lean_object* v_typeName_1814_, lean_object* v_xs_1815_, lean_object* v_x_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_){
_start:
{
lean_object* v___x_1822_; size_t v_sz_1823_; size_t v___x_1824_; lean_object* v___y_1825_; uint8_t v___y_1826_; 
v___x_1822_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0___closed__0));
v_sz_1823_ = lean_array_size(v_xs_1815_);
v___x_1824_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__0(v_typeName_1814_, v_xs_1815_, v_sz_1823_, v___x_1824_, v___x_1822_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_);
v___y_1825_ = _res.v0;
v___y_1826_ = _res.v1;
}
if (v___y_1826_ == 0)
{
lean_object* v_fst_1827_; 
v_fst_1827_ = lean_ctor_get(v___y_1825_, 0);
lean_inc(v_fst_1827_);
lean_dec(v___y_1825_);
if (!lean_is_scalar(v_fst_1827_))
{
lean_object* v_val_1831_; uint8_t v_tag_1832_; 
v_val_1831_ = lean_ctor_get(v_fst_1827_, 0);
lean_inc(v_val_1831_);
lean_dec_ref_known(v_fst_1827_, 1);
v_tag_1832_ = 0;
struct lean_results_1 _res = {v_val_1831_, v_tag_1832_};
return _res;
}
else
{
uint8_t v___x_1828_; uint8_t v_tag_1829_; lean_object* v___x_1830_; 
v___x_1828_ = 0;
v_tag_1829_ = 0;
v___x_1830_ = lean_box(v___x_1828_);
struct lean_results_1 _res = {v___x_1830_, v_tag_1829_};
return _res;
}
}
else
{
uint8_t v_tag_1833_; 
v_tag_1833_ = 1;
struct lean_results_1 _res = {v___y_1825_, v_tag_1833_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0___boxed(lean_object* v_typeName_1834_, lean_object* v_xs_1835_, lean_object* v_x_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_){
_start:
{
lean_object* v_res_1842_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0(v_typeName_1834_, v_xs_1835_, v_x_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v_res_1842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1842_, 0, _res.v0);
}
lean_dec(v___y_1840_);
lean_dec_ref(v___y_1839_);
lean_dec(v___y_1838_);
lean_dec_ref(v___y_1837_);
lean_dec_ref(v_x_1836_);
lean_dec_ref(v_xs_1835_);
lean_dec(v_typeName_1834_);
return v_res_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod(lean_object* v_typeName_1843_, lean_object* v_info_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_){
_start:
{
lean_object* v___f_1850_; lean_object* v___x_1851_; uint8_t v___x_1852_; 
v___f_1850_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1850_, 0, v_typeName_1843_);
v___x_1851_ = l_Lean_ConstantInfo_type(v_info_1844_);
v___x_1852_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg(v___x_1851_, v___f_1850_, v___x_1852_, v___x_1852_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod___boxed(lean_object* v_typeName_1855_, lean_object* v_info_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v_res_1862_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod(v_typeName_1855_, v_info_1856_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_);
v_res_1862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1862_, 0, _res.v0);
}
lean_dec(v_a_1860_);
lean_dec_ref(v_a_1859_);
lean_dec(v_a_1858_);
lean_dec_ref(v_a_1857_);
lean_dec_ref(v_info_1856_);
return v_res_1862_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(lean_object* v_e_1863_, lean_object* v___y_1864_){
_start:
{
uint8_t v___x_1866_; 
v___x_1866_ = l_Lean_Expr_hasMVar(v_e_1863_);
if (v___x_1866_ == 0)
{
uint8_t v_tag_1867_; 
v_tag_1867_ = 0;
struct lean_results_1 _res = {v_e_1863_, v_tag_1867_};
return _res;
}
else
{
lean_object* v___x_1868_; lean_object* v_mctx_1869_; lean_object* v___x_1870_; lean_object* v_fst_1871_; lean_object* v_snd_1872_; lean_object* v___x_1873_; lean_object* v_cache_1874_; lean_object* v_zetaDeltaFVarIds_1875_; lean_object* v_postponed_1876_; lean_object* v_diag_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1886_; 
v___x_1868_ = lean_st_ref_get(v___y_1864_);
v_mctx_1869_ = lean_ctor_get(v___x_1868_, 0);
lean_inc_ref(v_mctx_1869_);
lean_dec(v___x_1868_);
v___x_1870_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1863_, v_mctx_1869_);
v_fst_1871_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_fst_1871_);
v_snd_1872_ = lean_ctor_get(v___x_1870_, 1);
lean_inc(v_snd_1872_);
lean_dec_ref(v___x_1870_);
v___x_1873_ = lean_st_ref_take(v___y_1864_);
v_cache_1874_ = lean_ctor_get(v___x_1873_, 1);
v_zetaDeltaFVarIds_1875_ = lean_ctor_get(v___x_1873_, 2);
v_postponed_1876_ = lean_ctor_get(v___x_1873_, 3);
v_diag_1877_ = lean_ctor_get(v___x_1873_, 4);
v_isSharedCheck_1886_ = !lean_is_exclusive(v___x_1873_);
if (v_isSharedCheck_1886_ == 0)
{
lean_object* v_unused_1887_; 
v_unused_1887_ = lean_ctor_get(v___x_1873_, 0);
lean_dec(v_unused_1887_);
v___x_1879_ = v___x_1873_;
v_isShared_1880_ = v_isSharedCheck_1886_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_diag_1877_);
lean_inc(v_postponed_1876_);
lean_inc(v_zetaDeltaFVarIds_1875_);
lean_inc(v_cache_1874_);
lean_dec(v___x_1873_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1886_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
lean_object* v___x_1882_; 
if (v_isShared_1880_ == 0)
{
lean_ctor_set(v___x_1879_, 0, v_snd_1872_);
v___x_1882_ = v___x_1879_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v_snd_1872_);
lean_ctor_set(v_reuseFailAlloc_1885_, 1, v_cache_1874_);
lean_ctor_set(v_reuseFailAlloc_1885_, 2, v_zetaDeltaFVarIds_1875_);
lean_ctor_set(v_reuseFailAlloc_1885_, 3, v_postponed_1876_);
lean_ctor_set(v_reuseFailAlloc_1885_, 4, v_diag_1877_);
v___x_1882_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1881_;
}
v_reusejp_1881_:
{
lean_object* v___x_1883_; uint8_t v_tag_1884_; 
v___x_1883_ = lean_st_ref_put(v___y_1864_, v___x_1882_);
v_tag_1884_ = 0;
struct lean_results_1 _res = {v_fst_1871_, v_tag_1884_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg___boxed(lean_object* v_e_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_){
_start:
{
lean_object* v_res_1891_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(v_e_1888_, v___y_1889_);
v_res_1891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1891_, 0, _res.v0);
}
lean_dec(v___y_1889_);
return v_res_1891_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0(lean_object* v_e_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(v_e_1892_, v___y_1894_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___boxed(lean_object* v_e_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_){
_start:
{
lean_object* v_res_1906_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0(v_e_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
v_res_1906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1906_, 0, _res.v0);
}
lean_dec(v___y_1904_);
lean_dec_ref(v___y_1903_);
lean_dec(v___y_1902_);
lean_dec_ref(v___y_1901_);
return v_res_1906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(lean_object* v_type_1907_, lean_object* v_k_1908_, uint8_t v_cleanupAnnotations_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
lean_object* v___f_1915_; uint8_t v___x_1916_; lean_object* v___x_1917_; lean_object* v___y_1918_; uint8_t v___y_1919_; 
v___f_1915_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1915_, 0, v_k_1908_);
v___x_1916_ = 0;
v___x_1917_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1916_, v___x_1917_, v_type_1907_, v___f_1915_, v_cleanupAnnotations_1909_, v___x_1916_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v___y_1918_ = _res.v0;
v___y_1919_ = _res.v1;
}
if (v___y_1919_ == 0)
{
uint8_t v_tag_1920_; 
v_tag_1920_ = 0;
struct lean_results_1 _res = {v___y_1918_, v_tag_1920_};
return _res;
}
else
{
uint8_t v_tag_1921_; 
v_tag_1921_ = 1;
struct lean_results_1 _res = {v___y_1918_, v_tag_1921_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg___boxed(lean_object* v_type_1922_, lean_object* v_k_1923_, lean_object* v_cleanupAnnotations_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1930_; lean_object* v_res_1931_; 
v_cleanupAnnotations_boxed_1930_ = lean_unbox(v_cleanupAnnotations_1924_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(v_type_1922_, v_k_1923_, v_cleanupAnnotations_boxed_1930_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
v_res_1931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1931_, 0, _res.v0);
}
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
lean_dec(v___y_1926_);
lean_dec_ref(v___y_1925_);
return v_res_1931_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1(lean_object* v_00_u03b1_1932_, lean_object* v_type_1933_, lean_object* v_k_1934_, uint8_t v_cleanupAnnotations_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(v_type_1933_, v_k_1934_, v_cleanupAnnotations_1935_, v___y_1936_, v___y_1937_, v___y_1938_, v___y_1939_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___boxed(lean_object* v_00_u03b1_1943_, lean_object* v_type_1944_, lean_object* v_k_1945_, lean_object* v_cleanupAnnotations_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1952_; lean_object* v_res_1953_; 
v_cleanupAnnotations_boxed_1952_ = lean_unbox(v_cleanupAnnotations_1946_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1(v_00_u03b1_1943_, v_type_1944_, v_k_1945_, v_cleanupAnnotations_boxed_1952_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
v_res_1953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1953_, 0, _res.v0);
}
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec_ref(v___y_1947_);
return v_res_1953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0___boxed(lean_object* v_typeNameSet_1954_, lean_object* v_x_1955_, lean_object* v_type_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_){
_start:
{
lean_object* v_res_1962_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0(v_typeNameSet_1954_, v_x_1955_, v_type_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_);
v_res_1962_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1962_, 0, _res.v0);
}
lean_dec(v___y_1960_);
lean_dec_ref(v___y_1959_);
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_dec_ref(v_x_1955_);
return v_res_1962_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(lean_object* v_typeNameSet_1963_, lean_object* v_type_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v___f_1970_; lean_object* v_a_1972_; lean_object* v___y_1996_; uint8_t v___y_1997_; 
lean_inc(v_typeNameSet_1963_);
v___f_1970_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1970_, 0, v_typeNameSet_1963_);
lean_inc_ref(v_type_1964_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfCoreUnfoldingAnnotations(v_type_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
v___y_1996_ = _res.v0;
v___y_1997_ = _res.v1;
}
if (v___y_1997_ == 0)
{
lean_dec_ref(v_type_1964_);
v_a_1972_ = v___y_1996_;
goto v___jp_1971_;
}
else
{
uint8_t v___x_1998_; 
v___x_1998_ = l_Lean_Exception_isInterrupt(v___y_1996_);
if (v___x_1998_ == 0)
{
uint8_t v___x_1999_; 
lean_inc(v___y_1996_);
v___x_1999_ = l_Lean_Exception_isRuntime(v___y_1996_);
if (v___x_1999_ == 0)
{
lean_dec(v___y_1996_);
v_a_1972_ = v_type_1964_;
goto v___jp_1971_;
}
else
{
uint8_t v_tag_2000_; 
lean_dec_ref(v___f_1970_);
lean_dec_ref(v_type_1964_);
lean_dec(v_typeNameSet_1963_);
v_tag_2000_ = 1;
struct lean_results_1 _res = {v___y_1996_, v_tag_2000_};
return _res;
}
}
else
{
uint8_t v_tag_2001_; 
lean_dec_ref(v___f_1970_);
lean_dec_ref(v_type_1964_);
lean_dec(v_typeNameSet_1963_);
v_tag_2001_ = 1;
struct lean_results_1 _res = {v___y_1996_, v_tag_2001_};
return _res;
}
}
v___jp_1971_:
{
uint8_t v___x_1973_; 
v___x_1973_ = l_Lean_Expr_isForall(v_a_1972_);
if (v___x_1973_ == 0)
{
uint8_t v___x_1974_; lean_object* v___y_1975_; uint8_t v___y_1976_; 
lean_dec_ref(v___f_1970_);
v___x_1974_ = 1;
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__0___redArg(v_a_1972_, v_a_1966_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
if (v___y_1976_ == 0)
{
lean_object* v___x_1977_; 
v___x_1977_ = l_Lean_Expr_getAppFn(v___y_1975_);
if (lean_ptr_tag(v___x_1977_) == 4)
{
lean_object* v_declName_1978_; uint8_t v___x_1979_; 
v_declName_1978_ = lean_ctor_get(v___x_1977_, 0);
lean_inc(v_declName_1978_);
lean_dec_ref_known(v___x_1977_, 2);
lean_inc(v_typeNameSet_1963_);
v___x_1979_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_declName_1978_, v_typeNameSet_1963_);
if (v___x_1979_ == 0)
{
lean_object* v___y_1980_; uint8_t v___y_1981_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_unfoldDefinitionGuarded_x3f(v___y_1975_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
v___y_1980_ = _res.v0;
v___y_1981_ = _res.v1;
}
if (v___y_1981_ == 0)
{
if (lean_obj_tag(v___y_1980_) == 1)
{
lean_object* v_val_1982_; 
v_val_1982_ = lean_ctor_get(v___y_1980_, 0);
lean_inc(v_val_1982_);
lean_dec_ref_known(v___y_1980_, 1);
v_type_1964_ = v_val_1982_;
goto _start;
}
else
{
uint8_t v_tag_1985_; lean_object* v___x_1986_; 
lean_dec(v___y_1980_);
lean_dec(v_typeNameSet_1963_);
v_tag_1985_ = 0;
v___x_1986_ = lean_box(v___x_1979_);
struct lean_results_1 _res = {v___x_1986_, v_tag_1985_};
return _res;
}
}
else
{
uint8_t v_tag_1987_; 
lean_dec(v_typeNameSet_1963_);
v_tag_1987_ = 1;
struct lean_results_1 _res = {v___y_1980_, v_tag_1987_};
return _res;
}
}
else
{
uint8_t v_tag_1988_; lean_object* v___x_1989_; 
lean_dec(v___y_1975_);
lean_dec(v_typeNameSet_1963_);
v_tag_1988_ = 0;
v___x_1989_ = lean_box(v___x_1974_);
struct lean_results_1 _res = {v___x_1989_, v_tag_1988_};
return _res;
}
}
else
{
uint8_t v_tag_1990_; lean_object* v___x_1991_; 
lean_dec_ref(v___x_1977_);
lean_dec(v___y_1975_);
lean_dec(v_typeNameSet_1963_);
v_tag_1990_ = 0;
v___x_1991_ = lean_box(v___x_1973_);
struct lean_results_1 _res = {v___x_1991_, v_tag_1990_};
return _res;
}
}
else
{
uint8_t v_tag_1992_; 
lean_dec(v_typeNameSet_1963_);
v_tag_1992_ = 1;
struct lean_results_1 _res = {v___y_1975_, v_tag_1992_};
return _res;
}
}
else
{
uint8_t v___x_1993_; 
lean_dec(v_typeNameSet_1963_);
v___x_1993_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit_spec__1___redArg(v_a_1972_, v___f_1970_, v___x_1993_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___lam__0(lean_object* v_typeNameSet_2002_, lean_object* v_x_2003_, lean_object* v_type_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(v_typeNameSet_2002_, v_type_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit___boxed(lean_object* v_typeNameSet_2012_, lean_object* v_type_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_){
_start:
{
lean_object* v_res_2019_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(v_typeNameSet_2012_, v_type_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_);
v_res_2019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2019_, 0, _res.v0);
}
lean_dec(v_a_2017_);
lean_dec_ref(v_a_2016_);
lean_dec(v_a_2015_);
lean_dec_ref(v_a_2014_);
return v_res_2019_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod(lean_object* v_typeNameSet_2020_, lean_object* v_info_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_){
_start:
{
lean_object* v___x_2027_; 
v___x_2027_ = l_Lean_ConstantInfo_type(v_info_2021_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod_visit(v_typeNameSet_2020_, v___x_2027_, v_a_2022_, v_a_2023_, v_a_2024_, v_a_2025_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod___boxed(lean_object* v_typeNameSet_2030_, lean_object* v_info_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_){
_start:
{
lean_object* v_res_2037_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod(v_typeNameSet_2030_, v_info_2031_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v_res_2037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2037_, 0, _res.v0);
}
lean_dec(v_a_2035_);
lean_dec_ref(v_a_2034_);
lean_dec(v_a_2033_);
lean_dec_ref(v_a_2032_);
lean_dec_ref(v_info_2031_);
return v_res_2037_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias(lean_object* v_matchAlias_2038_, lean_object* v_addAlias_2039_, lean_object* v_alias_2040_, lean_object* v_declNames_2041_, lean_object* v_ns_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_){
_start:
{
lean_object* v___x_2051_; uint8_t v___x_2052_; 
lean_inc_ref(v_matchAlias_2038_);
lean_inc(v_alias_2040_);
lean_inc(v_ns_2042_);
v___x_2051_ = lean_apply_2(v_matchAlias_2038_, v_ns_2042_, v_alias_2040_);
v___x_2052_ = lean_unbox(v___x_2051_);
if (v___x_2052_ == 0)
{
if (lean_obj_tag(v_ns_2042_) == 1)
{
lean_object* v_pre_2053_; 
v_pre_2053_ = lean_ctor_get(v_ns_2042_, 0);
lean_inc(v_pre_2053_);
lean_dec_ref_known(v_ns_2042_, 2);
v_ns_2042_ = v_pre_2053_;
goto _start;
}
else
{
lean_object* v___x_2056_; uint8_t v_tag_2057_; 
lean_dec(v_ns_2042_);
lean_dec(v_declNames_2041_);
lean_dec(v_alias_2040_);
lean_dec_ref(v_addAlias_2039_);
lean_dec_ref(v_matchAlias_2038_);
v___x_2056_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_2057_ = 0;
struct lean_results_1 _res = {v___x_2056_, v_tag_2057_};
return _res;
}
}
else
{
lean_object* v___x_2058_; 
lean_dec(v_ns_2042_);
lean_dec_ref(v_matchAlias_2038_);
lean_inc(v_a_2049_);
lean_inc_ref(v_a_2048_);
lean_inc(v_a_2047_);
lean_inc_ref(v_a_2046_);
lean_inc_ref(v_a_2045_);
lean_inc(v_a_2044_);
lean_inc_ref(v_a_2043_);
v___x_2058_ = lean_apply_10(v_addAlias_2039_, v_alias_2040_, v_declNames_2041_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2058_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2058_);
lean_dec_ref(v___x_2058_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias___boxed(lean_object* v_matchAlias_2059_, lean_object* v_addAlias_2060_, lean_object* v_alias_2061_, lean_object* v_declNames_2062_, lean_object* v_ns_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_){
_start:
{
lean_object* v_res_2072_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias(v_matchAlias_2059_, v_addAlias_2060_, v_alias_2061_, v_declNames_2062_, v_ns_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_, v_a_2069_, v_a_2070_);
v_res_2072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2072_, 0, _res.v0);
}
lean_dec(v_a_2070_);
lean_dec_ref(v_a_2069_);
lean_dec(v_a_2068_);
lean_dec_ref(v_a_2067_);
lean_dec_ref(v_a_2066_);
lean_dec(v_a_2065_);
lean_dec_ref(v_a_2064_);
return v_res_2072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(lean_object* v_a_2075_){
_start:
{
uint8_t v___x_2077_; 
v___x_2077_ = l_Lean_Server_RequestCancellationToken_wasCancelledByCancelRequest(v_a_2075_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; uint8_t v_tag_2079_; 
v___x_2078_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_2079_ = 0;
struct lean_results_1 _res = {v___x_2078_, v_tag_2079_};
return _res;
}
else
{
lean_object* v___x_2080_; uint8_t v_tag_2081_; 
v___x_2080_ = ((lean_object*)(l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___closed__0));
v_tag_2081_ = 0;
struct lean_results_1 _res = {v___x_2080_, v_tag_2081_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg___boxed(lean_object* v_a_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v_res_2084_; 
{
struct lean_results_1 _res = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(v_a_2082_);
v_res_2084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2084_, 0, _res.v0);
}
lean_dec_ref(v_a_2082_);
return v_res_2084_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1(lean_object* v_a_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_){
_start:
{
return l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(v_a_2085_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___boxed(lean_object* v_a_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_){
_start:
{
lean_object* v_res_2099_; 
{
struct lean_results_1 _res = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1(v_a_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_);
v_res_2099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2099_, 0, _res.v0);
}
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
lean_dec(v___y_2095_);
lean_dec_ref(v___y_2094_);
lean_dec_ref(v_a_2093_);
return v_res_2099_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0(lean_object* v_ctx_2100_, lean_object* v_id_2101_, uint8_t v_danglingDot_2102_, lean_object* v_declName_2103_, lean_object* v_decl_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_){
_start:
{
lean_object* v___y_2113_; uint8_t v___y_2114_; 
lean_inc(v_declName_2103_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_bestLabelForDecl_x3f(v_ctx_2100_, v_declName_2103_, v_id_2101_, v_danglingDot_2102_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
if (v___y_2114_ == 0)
{
if (lean_obj_tag(v___y_2113_) == 0)
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2123_; 
lean_dec_ref(v_decl_2104_);
lean_dec(v_declName_2103_);
v_a_2115_ = lean_ctor_get(v___y_2113_, 0);
v_isSharedCheck_2123_ = !lean_is_exclusive(v___y_2113_);
if (v_isSharedCheck_2123_ == 0)
{
v___x_2117_ = v___y_2113_;
v_isShared_2118_ = v_isSharedCheck_2123_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___y_2113_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2123_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2120_; 
if (v_isShared_2118_ == 0)
{
v___x_2120_ = v___x_2117_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_a_2115_);
v___x_2120_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
uint8_t v_tag_2121_; 
v_tag_2121_ = 0;
struct lean_results_1 _res = {v___x_2120_, v_tag_2121_};
return _res;
}
}
}
else
{
lean_object* v_a_2124_; 
v_a_2124_ = lean_ctor_get(v___y_2113_, 0);
lean_inc(v_a_2124_);
lean_dec_ref_known(v___y_2113_, 1);
if (lean_obj_tag(v_a_2124_) == 1)
{
lean_object* v_val_2125_; lean_object* v_kind_2126_; lean_object* v_tags_2127_; lean_object* v___x_2128_; 
v_val_2125_ = lean_ctor_get(v_a_2124_, 0);
lean_inc(v_val_2125_);
lean_dec_ref_known(v_a_2124_, 1);
v_kind_2126_ = lean_ctor_get(v_decl_2104_, 1);
lean_inc_ref(v_kind_2126_);
v_tags_2127_ = lean_ctor_get(v_decl_2104_, 2);
lean_inc_ref(v_tags_2127_);
lean_dec_ref(v_decl_2104_);
lean_inc(v___y_2111_);
lean_inc_ref(v___y_2110_);
lean_inc(v___y_2109_);
lean_inc_ref(v___y_2108_);
v___x_2128_ = lean_apply_5(v_kind_2126_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, lean_box(0));
if (lean_ptr_tag(v___x_2128_) == 0)
{
lean_object* v_a_2129_; lean_object* v___x_2130_; 
v_a_2129_ = lean_ctor_get(v___x_2128_, 0);
lean_inc(v_a_2129_);
lean_dec_ref_known(v___x_2128_, 1);
lean_inc(v___y_2111_);
lean_inc_ref(v___y_2110_);
lean_inc(v___y_2109_);
lean_inc_ref(v___y_2108_);
v___x_2130_ = lean_apply_5(v_tags_2127_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, lean_box(0));
if (lean_ptr_tag(v___x_2130_) == 0)
{
lean_object* v_a_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2141_; 
v_a_2131_ = lean_ctor_get(v___x_2130_, 0);
v_isSharedCheck_2141_ = !lean_is_exclusive(v___x_2130_);
if (v_isSharedCheck_2141_ == 0)
{
v___x_2133_ = v___x_2130_;
v_isShared_2134_ = v_isSharedCheck_2141_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_a_2131_);
lean_dec(v___x_2130_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2141_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v___x_2136_; 
if (v_isShared_2134_ == 0)
{
lean_ctor_set(v___x_2133_, 0, v_declName_2103_);
v___x_2136_ = v___x_2133_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v_declName_2103_);
v___x_2136_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
uint8_t v___x_2137_; 
v___x_2137_ = lean_unbox(v_a_2129_);
lean_dec(v_a_2129_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_val_2125_, v___x_2136_, v___x_2137_, v_a_2131_, v___y_2105_, v___y_2106_);
}
}
}
else
{
lean_object* v_a_2142_; uint8_t v_tag_2143_; 
lean_dec(v_a_2129_);
lean_dec(v_val_2125_);
lean_dec(v_declName_2103_);
v_a_2142_ = lean_ctor_get(v___x_2130_, 0);
lean_inc(v_a_2142_);
lean_dec_ref_known(v___x_2130_, 1);
v_tag_2143_ = 1;
struct lean_results_1 _res = {v_a_2142_, v_tag_2143_};
return _res;
}
}
else
{
lean_object* v_a_2144_; uint8_t v_tag_2145_; 
lean_dec_ref(v_tags_2127_);
lean_dec(v_val_2125_);
lean_dec(v_declName_2103_);
v_a_2144_ = lean_ctor_get(v___x_2128_, 0);
lean_inc(v_a_2144_);
lean_dec_ref_known(v___x_2128_, 1);
v_tag_2145_ = 1;
struct lean_results_1 _res = {v_a_2144_, v_tag_2145_};
return _res;
}
}
else
{
lean_object* v___x_2146_; uint8_t v_tag_2147_; 
lean_dec(v_a_2124_);
lean_dec_ref(v_decl_2104_);
lean_dec(v_declName_2103_);
v___x_2146_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_2147_ = 0;
struct lean_results_1 _res = {v___x_2146_, v_tag_2147_};
return _res;
}
}
}
else
{
uint8_t v_tag_2148_; 
lean_dec_ref(v_decl_2104_);
lean_dec(v_declName_2103_);
v_tag_2148_ = 1;
struct lean_results_1 _res = {v___y_2113_, v_tag_2148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0___boxed(lean_object* v_ctx_2149_, lean_object* v_id_2150_, lean_object* v_danglingDot_2151_, lean_object* v_declName_2152_, lean_object* v_decl_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_){
_start:
{
uint8_t v_danglingDot_boxed_2162_; lean_object* v_res_2163_; 
v_danglingDot_boxed_2162_ = lean_unbox(v_danglingDot_2151_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0(v_ctx_2149_, v_id_2150_, v_danglingDot_boxed_2162_, v_declName_2152_, v_decl_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_);
v_res_2163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2163_, 0, _res.v0);
}
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec_ref(v___y_2156_);
lean_dec(v___y_2155_);
lean_dec_ref(v___y_2154_);
return v_res_2163_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1(lean_object* v_id_2164_, uint8_t v_danglingDot_2165_, lean_object* v_ns_2166_, lean_object* v_alias_2167_){
_start:
{
uint8_t v___x_2168_; 
v___x_2168_ = l_Lean_Name_isPrefixOf(v_ns_2166_, v_alias_2167_);
if (v___x_2168_ == 0)
{
lean_dec(v_alias_2167_);
return v___x_2168_;
}
else
{
lean_object* v___x_2169_; lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2169_ = lean_box(0);
v___x_2170_ = l_Lean_Name_replacePrefix(v_alias_2167_, v_ns_2166_, v___x_2169_);
v___x_2171_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_2164_, v___x_2170_, v_danglingDot_2165_);
lean_dec(v___x_2170_);
return v___x_2171_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1___boxed(lean_object* v_id_2172_, lean_object* v_danglingDot_2173_, lean_object* v_ns_2174_, lean_object* v_alias_2175_){
_start:
{
uint8_t v_danglingDot_boxed_2176_; uint8_t v_res_2177_; lean_object* v_r_2178_; 
v_danglingDot_boxed_2176_ = lean_unbox(v_danglingDot_2173_);
v_res_2177_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1(v_id_2172_, v_danglingDot_boxed_2176_, v_ns_2174_, v_alias_2175_);
lean_dec(v_ns_2174_);
lean_dec(v_id_2172_);
v_r_2178_ = lean_box(v_res_2177_);
return v_r_2178_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(lean_object* v_a_2179_, lean_object* v___x_2180_, lean_object* v_alias_2181_, lean_object* v_as_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
if (!lean_is_scalar(v_as_2182_))
{
lean_object* v_head_2192_; lean_object* v_tail_2193_; uint8_t v___x_2194_; 
v_head_2192_ = lean_ctor_get(v_as_2182_, 0);
lean_inc_n(v_head_2192_, 2);
v_tail_2193_ = lean_ctor_get(v_as_2182_, 1);
lean_inc(v_tail_2193_);
lean_dec_ref_known(v_as_2182_, 2);
v___x_2194_ = l_Lean_Server_Completion_allowCompletion(v_a_2179_, v___x_2180_, v_head_2192_);
if (v___x_2194_ == 0)
{
lean_dec(v_head_2192_);
v_as_2182_ = v_tail_2193_;
goto _start;
}
else
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___y_2200_; uint8_t v___y_2201_; 
v___x_2197_ = l_Lean_Name_getString_x21(v_alias_2181_);
v___x_2198_ = lean_box(0);
v___x_2199_ = l_Lean_Name_str___override(v___x_2198_, v___x_2197_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v___x_2199_, v_head_2192_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_);
v___y_2200_ = _res.v0;
v___y_2201_ = _res.v1;
}
if (v___y_2201_ == 0)
{
lean_dec(v___y_2200_);
v_as_2182_ = v_tail_2193_;
goto _start;
}
else
{
lean_dec(v_tail_2193_);
struct lean_results_1 _res = {v___y_2200_, v___y_2201_};
return _res;
}
}
}
else
{
lean_object* v___x_2190_; uint8_t v_tag_2191_; 
v___x_2190_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_2191_ = 0;
struct lean_results_1 _res = {v___x_2190_, v_tag_2191_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg___boxed(lean_object* v_a_2204_, lean_object* v___x_2205_, lean_object* v_alias_2206_, lean_object* v_as_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v_res_2215_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(v_a_2204_, v___x_2205_, v_alias_2206_, v_as_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_);
v_res_2215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2215_, 0, _res.v0);
}
lean_dec(v___y_2213_);
lean_dec_ref(v___y_2212_);
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec_ref(v___y_2208_);
lean_dec(v_alias_2206_);
lean_dec_ref(v___x_2205_);
lean_dec_ref(v_a_2204_);
return v_res_2215_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2(lean_object* v_a_2216_, lean_object* v_env_2217_, lean_object* v_alias_2218_, lean_object* v_declNames_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_){
_start:
{
return l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(v_a_2216_, v_env_2217_, v_alias_2218_, v_declNames_2219_, v___y_2220_, v___y_2221_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2___boxed(lean_object* v_a_2230_, lean_object* v_env_2231_, lean_object* v_alias_2232_, lean_object* v_declNames_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v_res_2242_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2(v_a_2230_, v_env_2231_, v_alias_2232_, v_declNames_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_);
v_res_2242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2242_, 0, _res.v0);
}
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec(v___y_2238_);
lean_dec_ref(v___y_2237_);
lean_dec_ref(v___y_2236_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v_alias_2232_);
lean_dec_ref(v_env_2231_);
lean_dec_ref(v_a_2230_);
return v_res_2242_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3(lean_object* v___f_2243_, lean_object* v___f_2244_, lean_object* v_currNamespace_2245_, lean_object* v_alias_2246_, lean_object* v_declNames_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_searchAlias(v___f_2243_, v___f_2244_, v_alias_2246_, v_declNames_2247_, v_currNamespace_2245_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3___boxed(lean_object* v___f_2258_, lean_object* v___f_2259_, lean_object* v_currNamespace_2260_, lean_object* v_alias_2261_, lean_object* v_declNames_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_){
_start:
{
lean_object* v_res_2271_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3(v___f_2258_, v___f_2259_, v_currNamespace_2260_, v_alias_2261_, v_declNames_2262_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_);
v_res_2271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2271_, 0, _res.v0);
}
lean_dec(v___y_2269_);
lean_dec_ref(v___y_2268_);
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
lean_dec_ref(v___y_2265_);
lean_dec(v___y_2264_);
lean_dec_ref(v___y_2263_);
return v_res_2271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(lean_object* v_f_2272_, lean_object* v_x_2273_, lean_object* v_x_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_){
_start:
{
if (!lean_is_scalar(v_x_2274_))
{
lean_object* v_key_2285_; lean_object* v_value_2286_; lean_object* v_tail_2287_; lean_object* v___x_2288_; 
v_key_2285_ = lean_ctor_get(v_x_2274_, 0);
lean_inc(v_key_2285_);
v_value_2286_ = lean_ctor_get(v_x_2274_, 1);
lean_inc(v_value_2286_);
v_tail_2287_ = lean_ctor_get(v_x_2274_, 2);
lean_inc(v_tail_2287_);
lean_dec_ref_known(v_x_2274_, 3);
lean_inc_ref(v_f_2272_);
lean_inc(v___y_2281_);
lean_inc_ref(v___y_2280_);
lean_inc(v___y_2279_);
lean_inc_ref(v___y_2278_);
lean_inc_ref(v___y_2277_);
lean_inc(v___y_2276_);
lean_inc_ref(v___y_2275_);
v___x_2288_ = lean_apply_10(v_f_2272_, v_key_2285_, v_value_2286_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_, v___y_2281_, lean_box(0));
if (lean_ptr_tag(v___x_2288_) == 0)
{
lean_object* v_a_2289_; 
v_a_2289_ = lean_ctor_get(v___x_2288_, 0);
lean_inc(v_a_2289_);
if (lean_obj_tag(v_a_2289_) == 0)
{
lean_dec_ref_known(v_a_2289_, 1);
lean_dec(v_tail_2287_);
lean_dec_ref(v_f_2272_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2288_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2288_);
lean_dec_ref(v___x_2288_);
return _res;
}
else
{
lean_object* v_a_2290_; 
lean_dec_ref_known(v___x_2288_, 1);
v_a_2290_ = lean_ctor_get(v_a_2289_, 0);
lean_inc(v_a_2290_);
lean_dec_ref_known(v_a_2289_, 1);
v_x_2273_ = v_a_2290_;
v_x_2274_ = v_tail_2287_;
goto _start;
}
}
else
{
lean_dec(v_tail_2287_);
lean_dec_ref(v_f_2272_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2288_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2288_);
lean_dec_ref(v___x_2288_);
return _res;
}
}
else
{
lean_object* v___x_2283_; uint8_t v_tag_2284_; 
lean_dec_ref(v_f_2272_);
v___x_2283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2283_, 0, v_x_2273_);
v_tag_2284_ = 0;
struct lean_results_1 _res = {v___x_2283_, v_tag_2284_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg___boxed(lean_object* v_f_2293_, lean_object* v_x_2294_, lean_object* v_x_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_){
_start:
{
lean_object* v_res_2304_; 
{
struct lean_results_1 _res = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(v_f_2293_, v_x_2294_, v_x_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_);
v_res_2304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2304_, 0, _res.v0);
}
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
lean_dec(v___y_2300_);
lean_dec_ref(v___y_2299_);
lean_dec_ref(v___y_2298_);
lean_dec(v___y_2297_);
lean_dec_ref(v___y_2296_);
return v_res_2304_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(lean_object* v_f_2305_, lean_object* v_as_2306_, size_t v_i_2307_, size_t v_stop_2308_, lean_object* v_b_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
uint8_t v___x_2318_; 
v___x_2318_ = lean_usize_dec_eq(v_i_2307_, v_stop_2308_);
if (v___x_2318_ == 0)
{
lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; 
v___x_2319_ = lean_array_uget_borrowed(v_as_2306_, v_i_2307_);
v___x_2320_ = lean_box(0);
lean_inc(v___x_2319_);
lean_inc_ref(v_f_2305_);
{
struct lean_results_1 _res = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(v_f_2305_, v___x_2320_, v___x_2319_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
if (lean_obj_tag(v___y_2321_) == 0)
{
lean_dec_ref(v_f_2305_);
struct lean_results_1 _res = {v___y_2321_, v___y_2322_};
return _res;
}
else
{
lean_object* v_a_2323_; size_t v___x_2324_; size_t v___x_2325_; 
v_a_2323_ = lean_ctor_get(v___y_2321_, 0);
lean_inc(v_a_2323_);
lean_dec_ref_known(v___y_2321_, 1);
v___x_2324_ = ((size_t)1ULL);
v___x_2325_ = lean_usize_add(v_i_2307_, v___x_2324_);
v_i_2307_ = v___x_2325_;
v_b_2309_ = v_a_2323_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_2305_);
struct lean_results_1 _res = {v___y_2321_, v___y_2322_};
return _res;
}
}
else
{
lean_object* v___x_2328_; uint8_t v_tag_2329_; 
lean_dec_ref(v_f_2305_);
v___x_2328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2328_, 0, v_b_2309_);
v_tag_2329_ = 0;
struct lean_results_1 _res = {v___x_2328_, v_tag_2329_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg___boxed(lean_object* v_f_2330_, lean_object* v_as_2331_, lean_object* v_i_2332_, lean_object* v_stop_2333_, lean_object* v_b_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_){
_start:
{
size_t v_i_boxed_2343_; size_t v_stop_boxed_2344_; lean_object* v_res_2345_; 
v_i_boxed_2343_ = lean_unbox_usize(v_i_2332_);
lean_dec(v_i_2332_);
v_stop_boxed_2344_ = lean_unbox_usize(v_stop_2333_);
lean_dec(v_stop_2333_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(v_f_2330_, v_as_2331_, v_i_boxed_2343_, v_stop_boxed_2344_, v_b_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_);
v_res_2345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2345_, 0, _res.v0);
}
lean_dec(v___y_2341_);
lean_dec_ref(v___y_2340_);
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
lean_dec_ref(v___y_2337_);
lean_dec(v___y_2336_);
lean_dec_ref(v___y_2335_);
lean_dec_ref(v_as_2331_);
return v_res_2345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0(lean_object* v_f_2346_, lean_object* v_x_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
lean_object* v___x_2358_; 
lean_inc(v___y_2356_);
lean_inc_ref(v___y_2355_);
lean_inc(v___y_2354_);
lean_inc_ref(v___y_2353_);
lean_inc_ref(v___y_2352_);
lean_inc(v___y_2351_);
lean_inc_ref(v___y_2350_);
v___x_2358_ = lean_apply_10(v_f_2346_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2358_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2358_);
lean_dec_ref(v___x_2358_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0___boxed(lean_object* v_f_2359_, lean_object* v_x_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_){
_start:
{
lean_object* v_res_2371_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0(v_f_2359_, v_x_2360_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_);
v_res_2371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2371_, 0, _res.v0);
}
lean_dec(v___y_2369_);
lean_dec_ref(v___y_2368_);
lean_dec(v___y_2367_);
lean_dec_ref(v___y_2366_);
lean_dec_ref(v___y_2365_);
lean_dec(v___y_2364_);
lean_dec_ref(v___y_2363_);
return v_res_2371_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(lean_object* v_f_2372_, lean_object* v_keys_2373_, lean_object* v_vals_2374_, lean_object* v_i_2375_, lean_object* v_acc_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_){
_start:
{
lean_object* v___x_2385_; uint8_t v___x_2386_; 
v___x_2385_ = lean_array_get_size(v_keys_2373_);
v___x_2386_ = lean_nat_dec_lt(v_i_2375_, v___x_2385_);
if (v___x_2386_ == 0)
{
lean_object* v___x_2387_; uint8_t v_tag_2388_; 
lean_dec(v_i_2375_);
lean_dec_ref(v_f_2372_);
v___x_2387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2387_, 0, v_acc_2376_);
v_tag_2388_ = 0;
struct lean_results_1 _res = {v___x_2387_, v_tag_2388_};
return _res;
}
else
{
lean_object* v_k_2389_; lean_object* v_v_2390_; lean_object* v___x_2391_; 
v_k_2389_ = lean_array_fget_borrowed(v_keys_2373_, v_i_2375_);
v_v_2390_ = lean_array_fget_borrowed(v_vals_2374_, v_i_2375_);
lean_inc_ref(v_f_2372_);
lean_inc(v___y_2383_);
lean_inc_ref(v___y_2382_);
lean_inc(v___y_2381_);
lean_inc_ref(v___y_2380_);
lean_inc_ref(v___y_2379_);
lean_inc(v___y_2378_);
lean_inc_ref(v___y_2377_);
lean_inc(v_v_2390_);
lean_inc(v_k_2389_);
v___x_2391_ = lean_apply_11(v_f_2372_, v_acc_2376_, v_k_2389_, v_v_2390_, v___y_2377_, v___y_2378_, v___y_2379_, v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_, lean_box(0));
if (lean_ptr_tag(v___x_2391_) == 0)
{
lean_object* v_a_2392_; 
v_a_2392_ = lean_ctor_get(v___x_2391_, 0);
lean_inc(v_a_2392_);
if (lean_obj_tag(v_a_2392_) == 0)
{
lean_dec_ref_known(v_a_2392_, 1);
lean_dec(v_i_2375_);
lean_dec_ref(v_f_2372_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2391_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2391_);
lean_dec_ref(v___x_2391_);
return _res;
}
else
{
lean_object* v_a_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; 
lean_dec_ref_known(v___x_2391_, 1);
v_a_2393_ = lean_ctor_get(v_a_2392_, 0);
lean_inc(v_a_2393_);
lean_dec_ref_known(v_a_2392_, 1);
v___x_2394_ = lean_unsigned_to_nat(1u);
v___x_2395_ = lean_nat_add(v_i_2375_, v___x_2394_);
lean_dec(v_i_2375_);
v_i_2375_ = v___x_2395_;
v_acc_2376_ = v_a_2393_;
goto _start;
}
}
else
{
lean_dec(v_i_2375_);
lean_dec_ref(v_f_2372_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2391_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2391_);
lean_dec_ref(v___x_2391_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg___boxed(lean_object* v_f_2398_, lean_object* v_keys_2399_, lean_object* v_vals_2400_, lean_object* v_i_2401_, lean_object* v_acc_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
lean_object* v_res_2411_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(v_f_2398_, v_keys_2399_, v_vals_2400_, v_i_2401_, v_acc_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_);
v_res_2411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2411_, 0, _res.v0);
}
lean_dec(v___y_2409_);
lean_dec_ref(v___y_2408_);
lean_dec(v___y_2407_);
lean_dec_ref(v___y_2406_);
lean_dec_ref(v___y_2405_);
lean_dec(v___y_2404_);
lean_dec_ref(v___y_2403_);
lean_dec_ref(v_vals_2400_);
lean_dec_ref(v_keys_2399_);
return v_res_2411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(lean_object* v_f_2412_, lean_object* v_as_2413_, size_t v_i_2414_, size_t v_stop_2415_, lean_object* v_b_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_){
_start:
{
lean_object* v_a_2426_; lean_object* v___y_2432_; uint8_t v___x_2435_; 
v___x_2435_ = lean_usize_dec_eq(v_i_2414_, v_stop_2415_);
if (v___x_2435_ == 0)
{
lean_object* v___x_2436_; 
v___x_2436_ = lean_array_uget_borrowed(v_as_2413_, v_i_2414_);
switch(lean_obj_tag(v___x_2436_))
{
case 0:
{
lean_object* v_key_2437_; lean_object* v_val_2438_; lean_object* v___x_2439_; 
v_key_2437_ = lean_ctor_get(v___x_2436_, 0);
v_val_2438_ = lean_ctor_get(v___x_2436_, 1);
lean_inc_ref(v_f_2412_);
lean_inc(v___y_2423_);
lean_inc_ref(v___y_2422_);
lean_inc(v___y_2421_);
lean_inc_ref(v___y_2420_);
lean_inc_ref(v___y_2419_);
lean_inc(v___y_2418_);
lean_inc_ref(v___y_2417_);
lean_inc(v_val_2438_);
lean_inc(v_key_2437_);
v___x_2439_ = lean_apply_11(v_f_2412_, v_b_2416_, v_key_2437_, v_val_2438_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_, v___y_2422_, v___y_2423_, lean_box(0));
v___y_2432_ = v___x_2439_;
goto v___jp_2431_;
}
case 1:
{
lean_object* v_node_2440_; lean_object* v___x_2441_; 
v_node_2440_ = lean_ctor_get(v___x_2436_, 0);
lean_inc(v_node_2440_);
lean_inc_ref(v_f_2412_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_2412_, v_node_2440_, v_b_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_, v___y_2422_, v___y_2423_);
v___x_2441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2441_, 0, _res.v0);
}
v___y_2432_ = v___x_2441_;
goto v___jp_2431_;
}
case 2:
{
v_a_2426_ = v_b_2416_;
goto v___jp_2425_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2442_; uint8_t v_tag_2443_; 
lean_dec_ref(v_f_2412_);
v___x_2442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2442_, 0, v_b_2416_);
v_tag_2443_ = 0;
struct lean_results_1 _res = {v___x_2442_, v_tag_2443_};
return _res;
}
v___jp_2425_:
{
size_t v___x_2427_; size_t v___x_2428_; 
v___x_2427_ = ((size_t)1ULL);
v___x_2428_ = lean_usize_add(v_i_2414_, v___x_2427_);
v_i_2414_ = v___x_2428_;
v_b_2416_ = v_a_2426_;
goto _start;
}
v___jp_2431_:
{
if (lean_ptr_tag(v___y_2432_) == 0)
{
lean_object* v_a_2433_; 
v_a_2433_ = lean_ctor_get(v___y_2432_, 0);
if (lean_obj_tag(v_a_2433_) == 0)
{
lean_dec_ref(v_f_2412_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2432_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2432_);
lean_dec_ref(v___y_2432_);
return _res;
}
else
{
lean_object* v_a_2434_; 
lean_inc_ref(v_a_2433_);
lean_dec_ref_known(v___y_2432_, 1);
v_a_2434_ = lean_ctor_get(v_a_2433_, 0);
lean_inc(v_a_2434_);
lean_dec_ref_known(v_a_2433_, 1);
v_a_2426_ = v_a_2434_;
goto v___jp_2425_;
}
}
else
{
lean_dec_ref(v_f_2412_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2432_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2432_);
lean_dec_ref(v___y_2432_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(lean_object* v_f_2444_, lean_object* v_x_2445_, lean_object* v_x_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_){
_start:
{
if (lean_ptr_tag(v_x_2445_) == 0)
{
lean_object* v_es_2455_; lean_object* v___x_2457_; uint8_t v_isShared_2458_; uint8_t v_isSharedCheck_2470_; 
v_es_2455_ = lean_ctor_get(v_x_2445_, 0);
v_isSharedCheck_2470_ = !lean_is_exclusive(v_x_2445_);
if (v_isSharedCheck_2470_ == 0)
{
v___x_2457_ = v_x_2445_;
v_isShared_2458_ = v_isSharedCheck_2470_;
goto v_resetjp_2456_;
}
else
{
lean_inc(v_es_2455_);
lean_dec(v_x_2445_);
v___x_2457_ = lean_box(0);
v_isShared_2458_ = v_isSharedCheck_2470_;
goto v_resetjp_2456_;
}
v_resetjp_2456_:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; uint8_t v___x_2461_; 
v___x_2459_ = lean_unsigned_to_nat(0u);
v___x_2460_ = lean_array_get_size(v_es_2455_);
v___x_2461_ = lean_nat_dec_lt(v___x_2459_, v___x_2460_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2463_; 
lean_dec_ref(v_es_2455_);
lean_dec_ref(v_f_2444_);
if (v_isShared_2458_ == 0)
{
lean_ctor_set_tag(v___x_2457_, 1);
lean_ctor_set(v___x_2457_, 0, v_x_2446_);
v___x_2463_ = v___x_2457_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v_x_2446_);
v___x_2463_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
uint8_t v_tag_2464_; 
v_tag_2464_ = 0;
struct lean_results_1 _res = {v___x_2463_, v_tag_2464_};
return _res;
}
}
else
{
size_t v___x_2466_; size_t v___x_2467_; lean_object* v___y_2468_; uint8_t v___y_2469_; 
lean_del_object(v___x_2457_);
v___x_2466_ = ((size_t)0ULL);
v___x_2467_ = lean_usize_of_nat(v___x_2460_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(v_f_2444_, v_es_2455_, v___x_2466_, v___x_2467_, v_x_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_);
v___y_2468_ = _res.v0;
v___y_2469_ = _res.v1;
}
lean_dec_ref(v_es_2455_);
struct lean_results_1 _res = {v___y_2468_, v___y_2469_};
return _res;
}
}
}
else
{
lean_object* v_ks_2471_; lean_object* v_vs_2472_; lean_object* v___x_2473_; lean_object* v___y_2474_; uint8_t v___y_2475_; 
v_ks_2471_ = lean_ctor_get(v_x_2445_, 0);
lean_inc_ref(v_ks_2471_);
v_vs_2472_ = lean_ctor_get(v_x_2445_, 1);
lean_inc_ref(v_vs_2472_);
lean_dec_ref_known(v_x_2445_, 2);
v___x_2473_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(v_f_2444_, v_ks_2471_, v_vs_2472_, v___x_2473_, v_x_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
lean_dec_ref(v_vs_2472_);
lean_dec_ref(v_ks_2471_);
struct lean_results_1 _res = {v___y_2474_, v___y_2475_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg___boxed(lean_object* v_f_2476_, lean_object* v_x_2477_, lean_object* v_x_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_){
_start:
{
lean_object* v_res_2487_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_2476_, v_x_2477_, v_x_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_, v___y_2485_);
v_res_2487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2487_, 0, _res.v0);
}
lean_dec(v___y_2485_);
lean_dec_ref(v___y_2484_);
lean_dec(v___y_2483_);
lean_dec_ref(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
return v_res_2487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg___boxed(lean_object* v_f_2488_, lean_object* v_as_2489_, lean_object* v_i_2490_, lean_object* v_stop_2491_, lean_object* v_b_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_){
_start:
{
size_t v_i_boxed_2501_; size_t v_stop_boxed_2502_; lean_object* v_res_2503_; 
v_i_boxed_2501_ = lean_unbox_usize(v_i_2490_);
lean_dec(v_i_2490_);
v_stop_boxed_2502_ = lean_unbox_usize(v_stop_2491_);
lean_dec(v_stop_2491_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(v_f_2488_, v_as_2489_, v_i_boxed_2501_, v_stop_boxed_2502_, v_b_2492_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_);
v_res_2503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2503_, 0, _res.v0);
}
lean_dec(v___y_2499_);
lean_dec_ref(v___y_2498_);
lean_dec(v___y_2497_);
lean_dec_ref(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec_ref(v_as_2489_);
return v_res_2503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(lean_object* v_map_2504_, lean_object* v_f_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_){
_start:
{
lean_object* v___f_2514_; lean_object* v___x_2515_; 
v___f_2514_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_2514_, 0, v_f_2505_);
v___x_2515_ = lean_box(0);
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v___f_2514_, v_map_2504_, v___x_2515_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg___boxed(lean_object* v_map_2518_, lean_object* v_f_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_){
_start:
{
lean_object* v_res_2528_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(v_map_2518_, v_f_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_, v___y_2524_, v___y_2525_, v___y_2526_);
v_res_2528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2528_, 0, _res.v0);
}
lean_dec(v___y_2526_);
lean_dec_ref(v___y_2525_);
lean_dec(v___y_2524_);
lean_dec_ref(v___y_2523_);
lean_dec_ref(v___y_2522_);
lean_dec(v___y_2521_);
lean_dec_ref(v___y_2520_);
return v_res_2528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(lean_object* v_s_2529_, lean_object* v_f_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_){
_start:
{
lean_object* v_map_u2081_2539_; lean_object* v_map_u2082_2540_; lean_object* v_buckets_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; uint8_t v___x_2544_; 
v_map_u2081_2539_ = lean_ctor_get(v_s_2529_, 0);
lean_inc_ref(v_map_u2081_2539_);
v_map_u2082_2540_ = lean_ctor_get(v_s_2529_, 1);
lean_inc_ref(v_map_u2082_2540_);
lean_dec_ref(v_s_2529_);
v_buckets_2541_ = lean_ctor_get(v_map_u2081_2539_, 1);
lean_inc_ref(v_buckets_2541_);
lean_dec_ref(v_map_u2081_2539_);
v___x_2542_ = lean_unsigned_to_nat(0u);
v___x_2543_ = lean_array_get_size(v_buckets_2541_);
v___x_2544_ = lean_nat_dec_lt(v___x_2542_, v___x_2543_);
if (v___x_2544_ == 0)
{
lean_dec_ref(v_buckets_2541_);
return l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(v_map_u2082_2540_, v_f_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_, v___y_2536_, v___y_2537_);
}
else
{
lean_object* v___x_2547_; size_t v___x_2548_; size_t v___x_2549_; lean_object* v___y_2550_; uint8_t v___y_2551_; 
v___x_2547_ = lean_box(0);
v___x_2548_ = ((size_t)0ULL);
v___x_2549_ = lean_usize_of_nat(v___x_2543_);
lean_inc_ref(v_f_2530_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(v_f_2530_, v_buckets_2541_, v___x_2548_, v___x_2549_, v___x_2547_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_, v___y_2536_, v___y_2537_);
v___y_2550_ = _res.v0;
v___y_2551_ = _res.v1;
}
lean_dec_ref(v_buckets_2541_);
if (v___y_2551_ == 0)
{
if (lean_obj_tag(v___y_2550_) == 0)
{
lean_dec_ref(v_map_u2082_2540_);
lean_dec_ref(v_f_2530_);
struct lean_results_1 _res = {v___y_2550_, v___y_2551_};
return _res;
}
else
{
lean_dec_ref_known(v___y_2550_, 1);
return l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(v_map_u2082_2540_, v_f_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_, v___y_2536_, v___y_2537_);
}
}
else
{
lean_dec_ref(v_map_u2082_2540_);
lean_dec_ref(v_f_2530_);
struct lean_results_1 _res = {v___y_2550_, v___y_2551_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg___boxed(lean_object* v_s_2554_, lean_object* v_f_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_){
_start:
{
lean_object* v_res_2564_; 
{
struct lean_results_1 _res = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v_s_2554_, v_f_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_, v___y_2562_);
v_res_2564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2564_, 0, _res.v0);
}
lean_dec(v___y_2562_);
lean_dec_ref(v___y_2561_);
lean_dec(v___y_2560_);
lean_dec_ref(v___y_2559_);
lean_dec_ref(v___y_2558_);
lean_dec(v___y_2557_);
lean_dec_ref(v___y_2556_);
return v_res_2564_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0(lean_object* v_f_2565_, lean_object* v_decl_2566_, lean_object* v_ci_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_){
_start:
{
lean_object* v___y_2578_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; uint8_t v___x_2605_; 
v___x_2602_ = lean_unsigned_to_nat(1u);
v___x_2603_ = lean_nat_add(v___y_2568_, v___x_2602_);
v___x_2604_ = lean_unsigned_to_nat(10000u);
v___x_2605_ = lean_nat_dec_le(v___x_2604_, v___x_2603_);
if (v___x_2605_ == 0)
{
v___y_2578_ = v___x_2603_;
goto v___jp_2577_;
}
else
{
lean_object* v___y_2606_; uint8_t v___y_2607_; 
lean_dec(v___x_2603_);
{
struct lean_results_1 _res = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(v___y_2571_);
v___y_2606_ = _res.v0;
v___y_2607_ = _res.v1;
}
if (lean_obj_tag(v___y_2606_) == 0)
{
lean_object* v_a_2608_; lean_object* v___x_2610_; uint8_t v_isShared_2611_; uint8_t v_isSharedCheck_2616_; 
lean_dec_ref(v_ci_2567_);
lean_dec(v_decl_2566_);
lean_dec_ref(v_f_2565_);
v_a_2608_ = lean_ctor_get(v___y_2606_, 0);
v_isSharedCheck_2616_ = !lean_is_exclusive(v___y_2606_);
if (v_isSharedCheck_2616_ == 0)
{
v___x_2610_ = v___y_2606_;
v_isShared_2611_ = v_isSharedCheck_2616_;
goto v_resetjp_2609_;
}
else
{
lean_inc(v_a_2608_);
lean_dec(v___y_2606_);
v___x_2610_ = lean_box(0);
v_isShared_2611_ = v_isSharedCheck_2616_;
goto v_resetjp_2609_;
}
v_resetjp_2609_:
{
lean_object* v___x_2613_; 
if (v_isShared_2611_ == 0)
{
v___x_2613_ = v___x_2610_;
goto v_reusejp_2612_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_a_2608_);
v___x_2613_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2612_;
}
v_reusejp_2612_:
{
uint8_t v_tag_2614_; 
v_tag_2614_ = 0;
struct lean_results_1 _res = {v___x_2613_, v_tag_2614_};
return _res;
}
}
}
else
{
lean_object* v___x_2617_; 
lean_dec_ref_known(v___y_2606_, 1);
v___x_2617_ = lean_unsigned_to_nat(0u);
v___y_2578_ = v___x_2617_;
goto v___jp_2577_;
}
}
v___jp_2577_:
{
lean_object* v___x_2579_; 
lean_inc(v___y_2575_);
lean_inc_ref(v___y_2574_);
lean_inc(v___y_2573_);
lean_inc_ref(v___y_2572_);
lean_inc_ref(v___y_2571_);
lean_inc(v___y_2570_);
lean_inc_ref(v___y_2569_);
v___x_2579_ = lean_apply_10(v_f_2565_, v_decl_2566_, v_ci_2567_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, lean_box(0));
if (lean_ptr_tag(v___x_2579_) == 0)
{
lean_object* v_a_2580_; 
v_a_2580_ = lean_ctor_get(v___x_2579_, 0);
lean_inc(v_a_2580_);
lean_dec_ref_known(v___x_2579_, 1);
if (lean_obj_tag(v_a_2580_) == 0)
{
lean_object* v_a_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2589_; 
lean_dec(v___y_2578_);
v_a_2581_ = lean_ctor_get(v_a_2580_, 0);
v_isSharedCheck_2589_ = !lean_is_exclusive(v_a_2580_);
if (v_isSharedCheck_2589_ == 0)
{
v___x_2583_ = v_a_2580_;
v_isShared_2584_ = v_isSharedCheck_2589_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_a_2581_);
lean_dec(v_a_2580_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2589_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2586_; 
if (v_isShared_2584_ == 0)
{
v___x_2586_ = v___x_2583_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v_a_2581_);
v___x_2586_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
uint8_t v_tag_2587_; 
v_tag_2587_ = 0;
struct lean_results_1 _res = {v___x_2586_, v_tag_2587_};
return _res;
}
}
}
else
{
lean_object* v_a_2590_; lean_object* v___x_2592_; uint8_t v_isShared_2593_; uint8_t v_isSharedCheck_2599_; 
v_a_2590_ = lean_ctor_get(v_a_2580_, 0);
v_isSharedCheck_2599_ = !lean_is_exclusive(v_a_2580_);
if (v_isSharedCheck_2599_ == 0)
{
v___x_2592_ = v_a_2580_;
v_isShared_2593_ = v_isSharedCheck_2599_;
goto v_resetjp_2591_;
}
else
{
lean_inc(v_a_2590_);
lean_dec(v_a_2580_);
v___x_2592_ = lean_box(0);
v_isShared_2593_ = v_isSharedCheck_2599_;
goto v_resetjp_2591_;
}
v_resetjp_2591_:
{
lean_object* v___x_2594_; lean_object* v___x_2596_; 
v___x_2594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2594_, 0, v_a_2590_);
lean_ctor_set(v___x_2594_, 1, v___y_2578_);
if (v_isShared_2593_ == 0)
{
lean_ctor_set(v___x_2592_, 0, v___x_2594_);
v___x_2596_ = v___x_2592_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2594_);
v___x_2596_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
uint8_t v_tag_2597_; 
v_tag_2597_ = 0;
struct lean_results_1 _res = {v___x_2596_, v_tag_2597_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2600_; uint8_t v_tag_2601_; 
lean_dec(v___y_2578_);
v_a_2600_ = lean_ctor_get(v___x_2579_, 0);
lean_inc(v_a_2600_);
lean_dec_ref_known(v___x_2579_, 1);
v_tag_2601_ = 1;
struct lean_results_1 _res = {v_a_2600_, v_tag_2601_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0___boxed(lean_object* v_f_2618_, lean_object* v_decl_2619_, lean_object* v_ci_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_){
_start:
{
lean_object* v_res_2630_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0(v_f_2618_, v_decl_2619_, v_ci_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_, v___y_2628_);
v_res_2630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2630_, 0, _res.v0);
}
lean_dec(v___y_2628_);
lean_dec_ref(v___y_2627_);
lean_dec(v___y_2626_);
lean_dec_ref(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec(v___y_2623_);
lean_dec_ref(v___y_2622_);
lean_dec(v___y_2621_);
return v_res_2630_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(lean_object* v_f_2631_, lean_object* v_keys_2632_, lean_object* v_vals_2633_, lean_object* v_i_2634_, lean_object* v_acc_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_){
_start:
{
lean_object* v___x_2645_; uint8_t v___x_2646_; 
v___x_2645_ = lean_array_get_size(v_keys_2632_);
v___x_2646_ = lean_nat_dec_lt(v_i_2634_, v___x_2645_);
if (v___x_2646_ == 0)
{
lean_object* v___x_2647_; lean_object* v___x_2648_; uint8_t v_tag_2649_; 
lean_dec(v_i_2634_);
lean_dec_ref(v_f_2631_);
v___x_2647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2647_, 0, v_acc_2635_);
lean_ctor_set(v___x_2647_, 1, v___y_2636_);
v___x_2648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2648_, 0, v___x_2647_);
v_tag_2649_ = 0;
struct lean_results_1 _res = {v___x_2648_, v_tag_2649_};
return _res;
}
else
{
lean_object* v_k_2650_; lean_object* v_v_2651_; lean_object* v___x_2652_; 
v_k_2650_ = lean_array_fget_borrowed(v_keys_2632_, v_i_2634_);
v_v_2651_ = lean_array_fget_borrowed(v_vals_2633_, v_i_2634_);
lean_inc_ref(v_f_2631_);
lean_inc(v___y_2643_);
lean_inc_ref(v___y_2642_);
lean_inc(v___y_2641_);
lean_inc_ref(v___y_2640_);
lean_inc_ref(v___y_2639_);
lean_inc(v___y_2638_);
lean_inc_ref(v___y_2637_);
lean_inc(v_v_2651_);
lean_inc(v_k_2650_);
v___x_2652_ = lean_apply_12(v_f_2631_, v_acc_2635_, v_k_2650_, v_v_2651_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, v___y_2643_, lean_box(0));
if (lean_ptr_tag(v___x_2652_) == 0)
{
lean_object* v_a_2653_; 
v_a_2653_ = lean_ctor_get(v___x_2652_, 0);
lean_inc(v_a_2653_);
if (lean_obj_tag(v_a_2653_) == 0)
{
lean_dec_ref_known(v_a_2653_, 1);
lean_dec(v_i_2634_);
lean_dec_ref(v_f_2631_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2652_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2652_);
lean_dec_ref(v___x_2652_);
return _res;
}
else
{
lean_object* v_a_2654_; lean_object* v_fst_2655_; lean_object* v_snd_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; 
lean_dec_ref_known(v___x_2652_, 1);
v_a_2654_ = lean_ctor_get(v_a_2653_, 0);
lean_inc(v_a_2654_);
lean_dec_ref_known(v_a_2653_, 1);
v_fst_2655_ = lean_ctor_get(v_a_2654_, 0);
lean_inc(v_fst_2655_);
v_snd_2656_ = lean_ctor_get(v_a_2654_, 1);
lean_inc(v_snd_2656_);
lean_dec(v_a_2654_);
v___x_2657_ = lean_unsigned_to_nat(1u);
v___x_2658_ = lean_nat_add(v_i_2634_, v___x_2657_);
lean_dec(v_i_2634_);
v_i_2634_ = v___x_2658_;
v_acc_2635_ = v_fst_2655_;
v___y_2636_ = v_snd_2656_;
goto _start;
}
}
else
{
lean_dec(v_i_2634_);
lean_dec_ref(v_f_2631_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2652_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2652_);
lean_dec_ref(v___x_2652_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg___boxed(lean_object* v_f_2661_, lean_object* v_keys_2662_, lean_object* v_vals_2663_, lean_object* v_i_2664_, lean_object* v_acc_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_){
_start:
{
lean_object* v_res_2675_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(v_f_2661_, v_keys_2662_, v_vals_2663_, v_i_2664_, v_acc_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v_res_2675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2675_, 0, _res.v0);
}
lean_dec(v___y_2673_);
lean_dec_ref(v___y_2672_);
lean_dec(v___y_2671_);
lean_dec_ref(v___y_2670_);
lean_dec_ref(v___y_2669_);
lean_dec(v___y_2668_);
lean_dec_ref(v___y_2667_);
lean_dec_ref(v_vals_2663_);
lean_dec_ref(v_keys_2662_);
return v_res_2675_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(lean_object* v_f_2676_, lean_object* v_as_2677_, size_t v_i_2678_, size_t v_stop_2679_, lean_object* v_b_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
lean_object* v_fst_2691_; lean_object* v_snd_2692_; lean_object* v___y_2698_; uint8_t v___x_2703_; 
v___x_2703_ = lean_usize_dec_eq(v_i_2678_, v_stop_2679_);
if (v___x_2703_ == 0)
{
lean_object* v___x_2704_; 
v___x_2704_ = lean_array_uget_borrowed(v_as_2677_, v_i_2678_);
switch(lean_obj_tag(v___x_2704_))
{
case 0:
{
lean_object* v_key_2705_; lean_object* v_val_2706_; lean_object* v___x_2707_; 
v_key_2705_ = lean_ctor_get(v___x_2704_, 0);
v_val_2706_ = lean_ctor_get(v___x_2704_, 1);
lean_inc_ref(v_f_2676_);
lean_inc(v___y_2688_);
lean_inc_ref(v___y_2687_);
lean_inc(v___y_2686_);
lean_inc_ref(v___y_2685_);
lean_inc_ref(v___y_2684_);
lean_inc(v___y_2683_);
lean_inc_ref(v___y_2682_);
lean_inc(v_val_2706_);
lean_inc(v_key_2705_);
v___x_2707_ = lean_apply_12(v_f_2676_, v_b_2680_, v_key_2705_, v_val_2706_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_, lean_box(0));
v___y_2698_ = v___x_2707_;
goto v___jp_2697_;
}
case 1:
{
lean_object* v_node_2708_; lean_object* v___x_2709_; 
v_node_2708_ = lean_ctor_get(v___x_2704_, 0);
lean_inc(v_node_2708_);
lean_inc_ref(v_f_2676_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_2676_, v_node_2708_, v_b_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_);
v___x_2709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2709_, 0, _res.v0);
}
v___y_2698_ = v___x_2709_;
goto v___jp_2697_;
}
case 2:
{
v_fst_2691_ = v_b_2680_;
v_snd_2692_ = v___y_2681_;
goto v___jp_2690_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2710_; lean_object* v___x_2711_; uint8_t v_tag_2712_; 
lean_dec_ref(v_f_2676_);
v___x_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2710_, 0, v_b_2680_);
lean_ctor_set(v___x_2710_, 1, v___y_2681_);
v___x_2711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2710_);
v_tag_2712_ = 0;
struct lean_results_1 _res = {v___x_2711_, v_tag_2712_};
return _res;
}
v___jp_2690_:
{
size_t v___x_2693_; size_t v___x_2694_; 
v___x_2693_ = ((size_t)1ULL);
v___x_2694_ = lean_usize_add(v_i_2678_, v___x_2693_);
v_i_2678_ = v___x_2694_;
v_b_2680_ = v_fst_2691_;
v___y_2681_ = v_snd_2692_;
goto _start;
}
v___jp_2697_:
{
if (lean_ptr_tag(v___y_2698_) == 0)
{
lean_object* v_a_2699_; 
v_a_2699_ = lean_ctor_get(v___y_2698_, 0);
if (lean_obj_tag(v_a_2699_) == 0)
{
lean_dec_ref(v_f_2676_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2698_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2698_);
lean_dec_ref(v___y_2698_);
return _res;
}
else
{
lean_object* v_a_2700_; lean_object* v_fst_2701_; lean_object* v_snd_2702_; 
lean_inc_ref(v_a_2699_);
lean_dec_ref_known(v___y_2698_, 1);
v_a_2700_ = lean_ctor_get(v_a_2699_, 0);
lean_inc(v_a_2700_);
lean_dec_ref_known(v_a_2699_, 1);
v_fst_2701_ = lean_ctor_get(v_a_2700_, 0);
lean_inc(v_fst_2701_);
v_snd_2702_ = lean_ctor_get(v_a_2700_, 1);
lean_inc(v_snd_2702_);
lean_dec(v_a_2700_);
v_fst_2691_ = v_fst_2701_;
v_snd_2692_ = v_snd_2702_;
goto v___jp_2690_;
}
}
else
{
lean_dec_ref(v_f_2676_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2698_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2698_);
lean_dec_ref(v___y_2698_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(lean_object* v_f_2713_, lean_object* v_x_2714_, lean_object* v_x_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_){
_start:
{
if (lean_ptr_tag(v_x_2714_) == 0)
{
lean_object* v_es_2725_; lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2741_; 
v_es_2725_ = lean_ctor_get(v_x_2714_, 0);
v_isSharedCheck_2741_ = !lean_is_exclusive(v_x_2714_);
if (v_isSharedCheck_2741_ == 0)
{
v___x_2727_ = v_x_2714_;
v_isShared_2728_ = v_isSharedCheck_2741_;
goto v_resetjp_2726_;
}
else
{
lean_inc(v_es_2725_);
lean_dec(v_x_2714_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2741_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
lean_object* v___x_2729_; lean_object* v___x_2730_; uint8_t v___x_2731_; 
v___x_2729_ = lean_unsigned_to_nat(0u);
v___x_2730_ = lean_array_get_size(v_es_2725_);
v___x_2731_ = lean_nat_dec_lt(v___x_2729_, v___x_2730_);
if (v___x_2731_ == 0)
{
lean_object* v___x_2732_; lean_object* v___x_2734_; 
lean_dec_ref(v_es_2725_);
lean_dec_ref(v_f_2713_);
v___x_2732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2732_, 0, v_x_2715_);
lean_ctor_set(v___x_2732_, 1, v___y_2716_);
if (v_isShared_2728_ == 0)
{
lean_ctor_set_tag(v___x_2727_, 1);
lean_ctor_set(v___x_2727_, 0, v___x_2732_);
v___x_2734_ = v___x_2727_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2732_);
v___x_2734_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
uint8_t v_tag_2735_; 
v_tag_2735_ = 0;
struct lean_results_1 _res = {v___x_2734_, v_tag_2735_};
return _res;
}
}
else
{
size_t v___x_2737_; size_t v___x_2738_; lean_object* v___y_2739_; uint8_t v___y_2740_; 
lean_del_object(v___x_2727_);
v___x_2737_ = ((size_t)0ULL);
v___x_2738_ = lean_usize_of_nat(v___x_2730_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(v_f_2713_, v_es_2725_, v___x_2737_, v___x_2738_, v_x_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v___y_2739_ = _res.v0;
v___y_2740_ = _res.v1;
}
lean_dec_ref(v_es_2725_);
struct lean_results_1 _res = {v___y_2739_, v___y_2740_};
return _res;
}
}
}
else
{
lean_object* v_ks_2742_; lean_object* v_vs_2743_; lean_object* v___x_2744_; lean_object* v___y_2745_; uint8_t v___y_2746_; 
v_ks_2742_ = lean_ctor_get(v_x_2714_, 0);
lean_inc_ref(v_ks_2742_);
v_vs_2743_ = lean_ctor_get(v_x_2714_, 1);
lean_inc_ref(v_vs_2743_);
lean_dec_ref_known(v_x_2714_, 2);
v___x_2744_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(v_f_2713_, v_ks_2742_, v_vs_2743_, v___x_2744_, v_x_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v___y_2745_ = _res.v0;
v___y_2746_ = _res.v1;
}
lean_dec_ref(v_vs_2743_);
lean_dec_ref(v_ks_2742_);
struct lean_results_1 _res = {v___y_2745_, v___y_2746_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg___boxed(lean_object* v_f_2747_, lean_object* v_x_2748_, lean_object* v_x_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_){
_start:
{
lean_object* v_res_2759_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_2747_, v_x_2748_, v_x_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_);
v_res_2759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2759_, 0, _res.v0);
}
lean_dec(v___y_2757_);
lean_dec_ref(v___y_2756_);
lean_dec(v___y_2755_);
lean_dec_ref(v___y_2754_);
lean_dec_ref(v___y_2753_);
lean_dec(v___y_2752_);
lean_dec_ref(v___y_2751_);
return v_res_2759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg___boxed(lean_object* v_f_2760_, lean_object* v_as_2761_, lean_object* v_i_2762_, lean_object* v_stop_2763_, lean_object* v_b_2764_, lean_object* v___y_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_){
_start:
{
size_t v_i_boxed_2774_; size_t v_stop_boxed_2775_; lean_object* v_res_2776_; 
v_i_boxed_2774_ = lean_unbox_usize(v_i_2762_);
lean_dec(v_i_2762_);
v_stop_boxed_2775_ = lean_unbox_usize(v_stop_2763_);
lean_dec(v_stop_2763_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(v_f_2760_, v_as_2761_, v_i_boxed_2774_, v_stop_boxed_2775_, v_b_2764_, v___y_2765_, v___y_2766_, v___y_2767_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_);
v_res_2776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2776_, 0, _res.v0);
}
lean_dec(v___y_2772_);
lean_dec_ref(v___y_2771_);
lean_dec(v___y_2770_);
lean_dec_ref(v___y_2769_);
lean_dec_ref(v___y_2768_);
lean_dec(v___y_2767_);
lean_dec_ref(v___y_2766_);
lean_dec_ref(v_as_2761_);
return v_res_2776_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0(lean_object* v_f_2777_, lean_object* v_x_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_){
_start:
{
lean_object* v___x_2790_; 
lean_inc(v___y_2788_);
lean_inc_ref(v___y_2787_);
lean_inc(v___y_2786_);
lean_inc_ref(v___y_2785_);
lean_inc_ref(v___y_2784_);
lean_inc(v___y_2783_);
lean_inc_ref(v___y_2782_);
v___x_2790_ = lean_apply_11(v_f_2777_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2790_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2790_);
lean_dec_ref(v___x_2790_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0___boxed(lean_object* v_f_2791_, lean_object* v_x_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_){
_start:
{
lean_object* v_res_2804_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0(v_f_2791_, v_x_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_, v___y_2802_);
v_res_2804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2804_, 0, _res.v0);
}
lean_dec(v___y_2802_);
lean_dec_ref(v___y_2801_);
lean_dec(v___y_2800_);
lean_dec_ref(v___y_2799_);
lean_dec_ref(v___y_2798_);
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
return v_res_2804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(lean_object* v_map_2805_, lean_object* v_f_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_){
_start:
{
lean_object* v___f_2816_; lean_object* v___x_2817_; 
v___f_2816_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___lam__0___boxed), 13, 1);
lean_closure_set(v___f_2816_, 0, v_f_2806_);
v___x_2817_ = lean_box(0);
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v___f_2816_, v_map_2805_, v___x_2817_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_map_2820_, lean_object* v_f_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_){
_start:
{
lean_object* v_res_2831_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(v_map_2820_, v_f_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_);
v_res_2831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2831_, 0, _res.v0);
}
lean_dec(v___y_2829_);
lean_dec_ref(v___y_2828_);
lean_dec(v___y_2827_);
lean_dec_ref(v___y_2826_);
lean_dec_ref(v___y_2825_);
lean_dec(v___y_2824_);
lean_dec_ref(v___y_2823_);
return v_res_2831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2(lean_object* v_f_2832_, lean_object* v_x_2833_, lean_object* v_x_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_){
_start:
{
if (!lean_is_scalar(v_x_2834_))
{
lean_object* v_key_2847_; lean_object* v_value_2848_; lean_object* v_tail_2849_; lean_object* v___x_2850_; 
v_key_2847_ = lean_ctor_get(v_x_2834_, 0);
lean_inc(v_key_2847_);
v_value_2848_ = lean_ctor_get(v_x_2834_, 1);
lean_inc(v_value_2848_);
v_tail_2849_ = lean_ctor_get(v_x_2834_, 2);
lean_inc(v_tail_2849_);
lean_dec_ref_known(v_x_2834_, 3);
lean_inc_ref(v_f_2832_);
lean_inc(v___y_2842_);
lean_inc_ref(v___y_2841_);
lean_inc(v___y_2840_);
lean_inc_ref(v___y_2839_);
lean_inc_ref(v___y_2838_);
lean_inc(v___y_2837_);
lean_inc_ref(v___y_2836_);
v___x_2850_ = lean_apply_11(v_f_2832_, v_key_2847_, v_value_2848_, v___y_2835_, v___y_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, lean_box(0));
if (lean_ptr_tag(v___x_2850_) == 0)
{
lean_object* v_a_2851_; 
v_a_2851_ = lean_ctor_get(v___x_2850_, 0);
lean_inc(v_a_2851_);
if (lean_obj_tag(v_a_2851_) == 0)
{
lean_dec_ref_known(v_a_2851_, 1);
lean_dec(v_tail_2849_);
lean_dec_ref(v_f_2832_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2850_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2850_);
lean_dec_ref(v___x_2850_);
return _res;
}
else
{
lean_object* v_a_2852_; lean_object* v_fst_2853_; lean_object* v_snd_2854_; 
lean_dec_ref_known(v___x_2850_, 1);
v_a_2852_ = lean_ctor_get(v_a_2851_, 0);
lean_inc(v_a_2852_);
lean_dec_ref_known(v_a_2851_, 1);
v_fst_2853_ = lean_ctor_get(v_a_2852_, 0);
lean_inc(v_fst_2853_);
v_snd_2854_ = lean_ctor_get(v_a_2852_, 1);
lean_inc(v_snd_2854_);
lean_dec(v_a_2852_);
v_x_2833_ = v_fst_2853_;
v_x_2834_ = v_tail_2849_;
v___y_2835_ = v_snd_2854_;
goto _start;
}
}
else
{
lean_dec(v_tail_2849_);
lean_dec_ref(v_f_2832_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2850_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2850_);
lean_dec_ref(v___x_2850_);
return _res;
}
}
else
{
lean_object* v___x_2844_; lean_object* v___x_2845_; uint8_t v_tag_2846_; 
lean_dec_ref(v_f_2832_);
v___x_2844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2844_, 0, v_x_2833_);
lean_ctor_set(v___x_2844_, 1, v___y_2835_);
v___x_2845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2845_, 0, v___x_2844_);
v_tag_2846_ = 0;
struct lean_results_1 _res = {v___x_2845_, v_tag_2846_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2___boxed(lean_object* v_f_2857_, lean_object* v_x_2858_, lean_object* v_x_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_){
_start:
{
lean_object* v_res_2869_; 
{
struct lean_results_1 _res = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2(v_f_2857_, v_x_2858_, v_x_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_);
v_res_2869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2869_, 0, _res.v0);
}
lean_dec(v___y_2867_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec_ref(v___y_2864_);
lean_dec_ref(v___y_2863_);
lean_dec(v___y_2862_);
lean_dec_ref(v___y_2861_);
return v_res_2869_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4(lean_object* v_f_2870_, lean_object* v_as_2871_, size_t v_i_2872_, size_t v_stop_2873_, lean_object* v_b_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_){
_start:
{
uint8_t v___x_2884_; 
v___x_2884_ = lean_usize_dec_eq(v_i_2872_, v_stop_2873_);
if (v___x_2884_ == 0)
{
lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___y_2887_; uint8_t v___y_2888_; 
v___x_2885_ = lean_array_uget_borrowed(v_as_2871_, v_i_2872_);
v___x_2886_ = lean_box(0);
lean_inc(v___x_2885_);
lean_inc_ref(v_f_2870_);
{
struct lean_results_1 _res = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__2(v_f_2870_, v___x_2886_, v___x_2885_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_, v___y_2882_);
v___y_2887_ = _res.v0;
v___y_2888_ = _res.v1;
}
if (v___y_2888_ == 0)
{
if (lean_obj_tag(v___y_2887_) == 0)
{
lean_dec_ref(v_f_2870_);
struct lean_results_1 _res = {v___y_2887_, v___y_2888_};
return _res;
}
else
{
lean_object* v_a_2889_; lean_object* v_fst_2890_; lean_object* v_snd_2891_; size_t v___x_2892_; size_t v___x_2893_; 
v_a_2889_ = lean_ctor_get(v___y_2887_, 0);
lean_inc(v_a_2889_);
lean_dec_ref_known(v___y_2887_, 1);
v_fst_2890_ = lean_ctor_get(v_a_2889_, 0);
lean_inc(v_fst_2890_);
v_snd_2891_ = lean_ctor_get(v_a_2889_, 1);
lean_inc(v_snd_2891_);
lean_dec(v_a_2889_);
v___x_2892_ = ((size_t)1ULL);
v___x_2893_ = lean_usize_add(v_i_2872_, v___x_2892_);
v_i_2872_ = v___x_2893_;
v_b_2874_ = v_fst_2890_;
v___y_2875_ = v_snd_2891_;
goto _start;
}
}
else
{
lean_dec_ref(v_f_2870_);
struct lean_results_1 _res = {v___y_2887_, v___y_2888_};
return _res;
}
}
else
{
lean_object* v___x_2896_; lean_object* v___x_2897_; uint8_t v_tag_2898_; 
lean_dec_ref(v_f_2870_);
v___x_2896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2896_, 0, v_b_2874_);
lean_ctor_set(v___x_2896_, 1, v___y_2875_);
v___x_2897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2897_, 0, v___x_2896_);
v_tag_2898_ = 0;
struct lean_results_1 _res = {v___x_2897_, v_tag_2898_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4___boxed(lean_object* v_f_2899_, lean_object* v_as_2900_, lean_object* v_i_2901_, lean_object* v_stop_2902_, lean_object* v_b_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
size_t v_i_boxed_2913_; size_t v_stop_boxed_2914_; lean_object* v_res_2915_; 
v_i_boxed_2913_ = lean_unbox_usize(v_i_2901_);
lean_dec(v_i_2901_);
v_stop_boxed_2914_ = lean_unbox_usize(v_stop_2902_);
lean_dec(v_stop_2902_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4(v_f_2899_, v_as_2900_, v_i_boxed_2913_, v_stop_boxed_2914_, v_b_2903_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v_res_2915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2915_, 0, _res.v0);
}
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec_ref(v___y_2907_);
lean_dec(v___y_2906_);
lean_dec_ref(v___y_2905_);
lean_dec_ref(v_as_2900_);
return v_res_2915_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0(lean_object* v_env_2916_, lean_object* v_f_2917_, lean_object* v_name_2918_, lean_object* v_c_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_){
_start:
{
uint8_t v___x_2929_; 
lean_inc(v_name_2918_);
v___x_2929_ = l_Lean_Meta_allowCompletion(v_env_2916_, v_name_2918_);
if (v___x_2929_ == 0)
{
lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; uint8_t v_tag_2933_; 
lean_dec_ref(v_c_2919_);
lean_dec(v_name_2918_);
lean_dec_ref(v_f_2917_);
v___x_2930_ = lean_box(0);
v___x_2931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2930_);
lean_ctor_set(v___x_2931_, 1, v___y_2920_);
v___x_2932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2932_, 0, v___x_2931_);
v_tag_2933_ = 0;
struct lean_results_1 _res = {v___x_2932_, v_tag_2933_};
return _res;
}
else
{
lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; 
lean_inc_ref(v_c_2919_);
v___x_2934_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_getCompletionKindForDecl___boxed), 6, 1);
lean_closure_set(v___x_2934_, 0, v_c_2919_);
lean_inc(v_name_2918_);
v___x_2935_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_getCompletionTagsForDecl___boxed), 6, 1);
lean_closure_set(v___x_2935_, 0, v_name_2918_);
v___x_2936_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2936_, 0, v_c_2919_);
lean_ctor_set(v___x_2936_, 1, v___x_2934_);
lean_ctor_set(v___x_2936_, 2, v___x_2935_);
lean_inc(v___y_2927_);
lean_inc_ref(v___y_2926_);
lean_inc(v___y_2925_);
lean_inc_ref(v___y_2924_);
lean_inc_ref(v___y_2923_);
lean_inc(v___y_2922_);
lean_inc_ref(v___y_2921_);
v___x_2937_ = lean_apply_11(v_f_2917_, v_name_2918_, v___x_2936_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2937_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2937_);
lean_dec_ref(v___x_2937_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0___boxed(lean_object* v_env_2938_, lean_object* v_f_2939_, lean_object* v_name_2940_, lean_object* v_c_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_){
_start:
{
lean_object* v_res_2951_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0(v_env_2938_, v_f_2939_, v_name_2940_, v_c_2941_, v___y_2942_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_);
v_res_2951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2951_, 0, _res.v0);
}
lean_dec(v___y_2949_);
lean_dec_ref(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___y_2946_);
lean_dec_ref(v___y_2945_);
lean_dec(v___y_2944_);
lean_dec_ref(v___y_2943_);
lean_dec_ref(v_env_2938_);
return v_res_2951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0(lean_object* v_f_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_){
_start:
{
lean_object* v___x_2962_; lean_object* v_env_2963_; lean_object* v___f_2964_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
v___x_2962_ = lean_st_ref_get(v___y_2960_);
v_env_2963_ = lean_ctor_get(v___x_2962_, 0);
lean_inc_ref_n(v_env_2963_, 3);
lean_dec(v___x_2962_);
lean_inc_ref(v_f_2952_);
v___f_2964_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___lam__0___boxed), 13, 2);
lean_closure_set(v___f_2964_, 0, v_env_2963_);
lean_closure_set(v___f_2964_, 1, v_f_2952_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_getEligibleHeaderDecls(v_env_2963_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
if (v___y_2966_ == 0)
{
lean_object* v_buckets_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; uint8_t v___x_2970_; 
v_buckets_2967_ = lean_ctor_get(v___y_2965_, 1);
lean_inc_ref(v_buckets_2967_);
lean_dec(v___y_2965_);
v___x_2968_ = lean_unsigned_to_nat(0u);
v___x_2969_ = lean_array_get_size(v_buckets_2967_);
v___x_2970_ = lean_nat_dec_lt(v___x_2968_, v___x_2969_);
if (v___x_2970_ == 0)
{
lean_object* v___x_2971_; lean_object* v_map_u2082_2972_; 
lean_dec_ref(v_buckets_2967_);
lean_dec_ref(v_f_2952_);
v___x_2971_ = l_Lean_Environment_constants(v_env_2963_);
lean_dec_ref(v_env_2963_);
v_map_u2082_2972_ = lean_ctor_get(v___x_2971_, 1);
lean_inc_ref(v_map_u2082_2972_);
lean_dec_ref(v___x_2971_);
return l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(v_map_u2082_2972_, v___f_2964_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
}
else
{
lean_object* v___x_2975_; size_t v___x_2976_; size_t v___x_2977_; lean_object* v___y_2978_; uint8_t v___y_2979_; 
v___x_2975_ = lean_box(0);
v___x_2976_ = ((size_t)0ULL);
v___x_2977_ = lean_usize_of_nat(v___x_2969_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__4(v_f_2952_, v_buckets_2967_, v___x_2976_, v___x_2977_, v___x_2975_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v___y_2978_ = _res.v0;
v___y_2979_ = _res.v1;
}
lean_dec_ref(v_buckets_2967_);
if (v___y_2979_ == 0)
{
if (lean_obj_tag(v___y_2978_) == 0)
{
lean_dec_ref(v___f_2964_);
lean_dec_ref(v_env_2963_);
struct lean_results_1 _res = {v___y_2978_, v___y_2979_};
return _res;
}
else
{
lean_object* v_a_2980_; lean_object* v_snd_2981_; lean_object* v___x_2982_; lean_object* v_map_u2082_2983_; 
v_a_2980_ = lean_ctor_get(v___y_2978_, 0);
lean_inc(v_a_2980_);
lean_dec_ref_known(v___y_2978_, 1);
v_snd_2981_ = lean_ctor_get(v_a_2980_, 1);
lean_inc(v_snd_2981_);
lean_dec(v_a_2980_);
v___x_2982_ = l_Lean_Environment_constants(v_env_2963_);
lean_dec_ref(v_env_2963_);
v_map_u2082_2983_ = lean_ctor_get(v___x_2982_, 1);
lean_inc_ref(v_map_u2082_2983_);
lean_dec_ref(v___x_2982_);
return l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(v_map_u2082_2983_, v___f_2964_, v_snd_2981_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
}
}
else
{
lean_dec_ref(v___f_2964_);
lean_dec_ref(v_env_2963_);
struct lean_results_1 _res = {v___y_2978_, v___y_2979_};
return _res;
}
}
}
else
{
uint8_t v_tag_2986_; 
lean_dec_ref(v___f_2964_);
lean_dec_ref(v_env_2963_);
lean_dec(v___y_2953_);
lean_dec_ref(v_f_2952_);
v_tag_2986_ = 1;
struct lean_results_1 _res = {v___y_2965_, v_tag_2986_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0___boxed(lean_object* v_f_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_){
_start:
{
lean_object* v_res_2997_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0(v_f_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_, v___y_2995_);
v_res_2997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2997_, 0, _res.v0);
}
lean_dec(v___y_2995_);
lean_dec_ref(v___y_2994_);
lean_dec(v___y_2993_);
lean_dec_ref(v___y_2992_);
lean_dec_ref(v___y_2991_);
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
return v_res_2997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(lean_object* v_f_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_){
_start:
{
lean_object* v___f_3007_; lean_object* v___x_3008_; lean_object* v___y_3009_; uint8_t v___y_3010_; 
v___f_3007_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___lam__0___boxed), 12, 1);
lean_closure_set(v___f_3007_, 0, v_f_2998_);
v___x_3008_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0(v___f_3007_, v___x_3008_, v___y_2999_, v___y_3000_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_);
v___y_3009_ = _res.v0;
v___y_3010_ = _res.v1;
}
if (v___y_3010_ == 0)
{
if (lean_obj_tag(v___y_3009_) == 0)
{
lean_object* v_a_3011_; lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3019_; 
v_a_3011_ = lean_ctor_get(v___y_3009_, 0);
v_isSharedCheck_3019_ = !lean_is_exclusive(v___y_3009_);
if (v_isSharedCheck_3019_ == 0)
{
v___x_3013_ = v___y_3009_;
v_isShared_3014_ = v_isSharedCheck_3019_;
goto v_resetjp_3012_;
}
else
{
lean_inc(v_a_3011_);
lean_dec(v___y_3009_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3019_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
lean_object* v___x_3016_; 
if (v_isShared_3014_ == 0)
{
v___x_3016_ = v___x_3013_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v_a_3011_);
v___x_3016_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
uint8_t v_tag_3017_; 
v_tag_3017_ = 0;
struct lean_results_1 _res = {v___x_3016_, v_tag_3017_};
return _res;
}
}
}
else
{
lean_object* v___x_3020_; uint8_t v_tag_3021_; 
lean_dec_ref_known(v___y_3009_, 1);
v___x_3020_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_3021_ = 0;
struct lean_results_1 _res = {v___x_3020_, v_tag_3021_};
return _res;
}
}
else
{
uint8_t v_tag_3022_; 
v_tag_3022_ = 1;
struct lean_results_1 _res = {v___y_3009_, v_tag_3022_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0___boxed(lean_object* v_f_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_){
_start:
{
lean_object* v_res_3032_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(v_f_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_, v___y_3029_, v___y_3030_);
v_res_3032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3032_, 0, _res.v0);
}
lean_dec(v___y_3030_);
lean_dec_ref(v___y_3029_);
lean_dec(v___y_3028_);
lean_dec_ref(v___y_3027_);
lean_dec_ref(v___y_3026_);
lean_dec(v___y_3025_);
lean_dec_ref(v___y_3024_);
return v_res_3032_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(lean_object* v_id_3035_, uint8_t v_danglingDot_3036_, lean_object* v_as_3037_, size_t v_sz_3038_, size_t v_i_3039_, lean_object* v_b_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_){
_start:
{
uint8_t v___x_3044_; 
v___x_3044_ = lean_usize_dec_lt(v_i_3039_, v_sz_3038_);
if (v___x_3044_ == 0)
{
lean_object* v___x_3045_; uint8_t v_tag_3046_; 
v___x_3045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3045_, 0, v_b_3040_);
v_tag_3046_ = 0;
struct lean_results_1 _res = {v___x_3045_, v_tag_3046_};
return _res;
}
else
{
lean_object* v_snd_3047_; lean_object* v___x_3049_; uint8_t v_isShared_3050_; uint8_t v_isSharedCheck_3088_; 
v_snd_3047_ = lean_ctor_get(v_b_3040_, 1);
v_isSharedCheck_3088_ = !lean_is_exclusive(v_b_3040_);
if (v_isSharedCheck_3088_ == 0)
{
lean_object* v_unused_3089_; 
v_unused_3089_ = lean_ctor_get(v_b_3040_, 0);
lean_dec(v_unused_3089_);
v___x_3049_ = v_b_3040_;
v_isShared_3050_ = v_isSharedCheck_3088_;
goto v_resetjp_3048_;
}
else
{
lean_inc(v_snd_3047_);
lean_dec(v_b_3040_);
v___x_3049_ = lean_box(0);
v_isShared_3050_ = v_isSharedCheck_3088_;
goto v_resetjp_3048_;
}
v_resetjp_3048_:
{
lean_object* v___x_3051_; lean_object* v_a_3053_; lean_object* v_a_3061_; 
v___x_3051_ = lean_box(0);
v_a_3061_ = lean_array_uget(v_as_3037_, v_i_3039_);
if (!lean_is_scalar(v_a_3061_))
{
lean_object* v_val_3062_; lean_object* v___x_3064_; uint8_t v_isShared_3065_; uint8_t v_isSharedCheck_3087_; 
lean_dec(v_snd_3047_);
v_val_3062_ = lean_ctor_get(v_a_3061_, 0);
v_isSharedCheck_3087_ = !lean_is_exclusive(v_a_3061_);
if (v_isSharedCheck_3087_ == 0)
{
v___x_3064_ = v_a_3061_;
v_isShared_3065_ = v_isSharedCheck_3087_;
goto v_resetjp_3063_;
}
else
{
lean_inc(v_val_3062_);
lean_dec(v_a_3061_);
v___x_3064_ = lean_box(0);
v_isShared_3065_ = v_isSharedCheck_3087_;
goto v_resetjp_3063_;
}
v_resetjp_3063_:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; uint8_t v___x_3068_; 
v___x_3066_ = lean_box(0);
v___x_3067_ = l_Lean_LocalDecl_userName(v_val_3062_);
v___x_3068_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3035_, v___x_3067_, v_danglingDot_3036_);
if (v___x_3068_ == 0)
{
lean_dec(v___x_3067_);
lean_del_object(v___x_3064_);
lean_dec(v_val_3062_);
v_a_3053_ = v___x_3066_;
goto v___jp_3052_;
}
else
{
lean_object* v___x_3069_; lean_object* v___x_3071_; 
v___x_3069_ = l_Lean_LocalDecl_fvarId(v_val_3062_);
lean_dec(v_val_3062_);
if (v_isShared_3065_ == 0)
{
lean_ctor_set(v___x_3064_, 0, v___x_3069_);
v___x_3071_ = v___x_3064_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3086_; 
v_reuseFailAlloc_3086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3086_, 0, v___x_3069_);
v___x_3071_ = v_reuseFailAlloc_3086_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
uint8_t v___x_3072_; lean_object* v___x_3073_; lean_object* v___y_3074_; uint8_t v___y_3075_; 
v___x_3072_ = 5;
v___x_3073_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_3067_, v___x_3071_, v___x_3072_, v___x_3073_, v___y_3041_, v___y_3042_);
v___y_3074_ = _res.v0;
v___y_3075_ = _res.v1;
}
if (v___y_3075_ == 0)
{
if (lean_obj_tag(v___y_3074_) == 0)
{
lean_object* v_a_3076_; lean_object* v___x_3078_; uint8_t v_isShared_3079_; uint8_t v_isSharedCheck_3084_; 
lean_del_object(v___x_3049_);
v_a_3076_ = lean_ctor_get(v___y_3074_, 0);
v_isSharedCheck_3084_ = !lean_is_exclusive(v___y_3074_);
if (v_isSharedCheck_3084_ == 0)
{
v___x_3078_ = v___y_3074_;
v_isShared_3079_ = v_isSharedCheck_3084_;
goto v_resetjp_3077_;
}
else
{
lean_inc(v_a_3076_);
lean_dec(v___y_3074_);
v___x_3078_ = lean_box(0);
v_isShared_3079_ = v_isSharedCheck_3084_;
goto v_resetjp_3077_;
}
v_resetjp_3077_:
{
lean_object* v___x_3081_; 
if (v_isShared_3079_ == 0)
{
v___x_3081_ = v___x_3078_;
goto v_reusejp_3080_;
}
else
{
lean_object* v_reuseFailAlloc_3083_; 
v_reuseFailAlloc_3083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3083_, 0, v_a_3076_);
v___x_3081_ = v_reuseFailAlloc_3083_;
goto v_reusejp_3080_;
}
v_reusejp_3080_:
{
uint8_t v_tag_3082_; 
v_tag_3082_ = 0;
struct lean_results_1 _res = {v___x_3081_, v_tag_3082_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v___y_3074_, 1);
v_a_3053_ = v___x_3066_;
goto v___jp_3052_;
}
}
else
{
uint8_t v_tag_3085_; 
lean_del_object(v___x_3049_);
v_tag_3085_ = 1;
struct lean_results_1 _res = {v___y_3074_, v_tag_3085_};
return _res;
}
}
}
}
}
else
{
v_a_3053_ = v_snd_3047_;
goto v___jp_3052_;
}
v___jp_3052_:
{
lean_object* v___x_3055_; 
if (v_isShared_3050_ == 0)
{
lean_ctor_set(v___x_3049_, 1, v_a_3053_);
lean_ctor_set(v___x_3049_, 0, v___x_3051_);
v___x_3055_ = v___x_3049_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3060_; 
v_reuseFailAlloc_3060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3060_, 0, v___x_3051_);
lean_ctor_set(v_reuseFailAlloc_3060_, 1, v_a_3053_);
v___x_3055_ = v_reuseFailAlloc_3060_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
size_t v___x_3056_; size_t v___x_3057_; 
v___x_3056_ = ((size_t)1ULL);
v___x_3057_ = lean_usize_add(v_i_3039_, v___x_3056_);
v_i_3039_ = v___x_3057_;
v_b_3040_ = v___x_3055_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___boxed(lean_object* v_id_3090_, lean_object* v_danglingDot_3091_, lean_object* v_as_3092_, lean_object* v_sz_3093_, lean_object* v_i_3094_, lean_object* v_b_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_){
_start:
{
uint8_t v_danglingDot_boxed_3099_; size_t v_sz_boxed_3100_; size_t v_i_boxed_3101_; lean_object* v_res_3102_; 
v_danglingDot_boxed_3099_ = lean_unbox(v_danglingDot_3091_);
v_sz_boxed_3100_ = lean_unbox_usize(v_sz_3093_);
lean_dec(v_sz_3093_);
v_i_boxed_3101_ = lean_unbox_usize(v_i_3094_);
lean_dec(v_i_3094_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(v_id_3090_, v_danglingDot_boxed_3099_, v_as_3092_, v_sz_boxed_3100_, v_i_boxed_3101_, v_b_3095_, v___y_3096_, v___y_3097_);
v_res_3102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3102_, 0, _res.v0);
}
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_as_3092_);
lean_dec(v_id_3090_);
return v_res_3102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17(lean_object* v_id_3103_, uint8_t v_danglingDot_3104_, lean_object* v_as_3105_, size_t v_sz_3106_, size_t v_i_3107_, lean_object* v_b_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_){
_start:
{
uint8_t v___x_3117_; 
v___x_3117_ = lean_usize_dec_lt(v_i_3107_, v_sz_3106_);
if (v___x_3117_ == 0)
{
lean_object* v___x_3118_; uint8_t v_tag_3119_; 
v___x_3118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3118_, 0, v_b_3108_);
v_tag_3119_ = 0;
struct lean_results_1 _res = {v___x_3118_, v_tag_3119_};
return _res;
}
else
{
lean_object* v_snd_3120_; lean_object* v___x_3122_; uint8_t v_isShared_3123_; uint8_t v_isSharedCheck_3161_; 
v_snd_3120_ = lean_ctor_get(v_b_3108_, 1);
v_isSharedCheck_3161_ = !lean_is_exclusive(v_b_3108_);
if (v_isSharedCheck_3161_ == 0)
{
lean_object* v_unused_3162_; 
v_unused_3162_ = lean_ctor_get(v_b_3108_, 0);
lean_dec(v_unused_3162_);
v___x_3122_ = v_b_3108_;
v_isShared_3123_ = v_isSharedCheck_3161_;
goto v_resetjp_3121_;
}
else
{
lean_inc(v_snd_3120_);
lean_dec(v_b_3108_);
v___x_3122_ = lean_box(0);
v_isShared_3123_ = v_isSharedCheck_3161_;
goto v_resetjp_3121_;
}
v_resetjp_3121_:
{
lean_object* v___x_3124_; lean_object* v_a_3126_; lean_object* v_a_3134_; 
v___x_3124_ = lean_box(0);
v_a_3134_ = lean_array_uget(v_as_3105_, v_i_3107_);
if (!lean_is_scalar(v_a_3134_))
{
lean_object* v_val_3135_; lean_object* v___x_3137_; uint8_t v_isShared_3138_; uint8_t v_isSharedCheck_3160_; 
lean_dec(v_snd_3120_);
v_val_3135_ = lean_ctor_get(v_a_3134_, 0);
v_isSharedCheck_3160_ = !lean_is_exclusive(v_a_3134_);
if (v_isSharedCheck_3160_ == 0)
{
v___x_3137_ = v_a_3134_;
v_isShared_3138_ = v_isSharedCheck_3160_;
goto v_resetjp_3136_;
}
else
{
lean_inc(v_val_3135_);
lean_dec(v_a_3134_);
v___x_3137_ = lean_box(0);
v_isShared_3138_ = v_isSharedCheck_3160_;
goto v_resetjp_3136_;
}
v_resetjp_3136_:
{
lean_object* v___x_3139_; lean_object* v___x_3140_; uint8_t v___x_3141_; 
v___x_3139_ = lean_box(0);
v___x_3140_ = l_Lean_LocalDecl_userName(v_val_3135_);
v___x_3141_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3103_, v___x_3140_, v_danglingDot_3104_);
if (v___x_3141_ == 0)
{
lean_dec(v___x_3140_);
lean_del_object(v___x_3137_);
lean_dec(v_val_3135_);
v_a_3126_ = v___x_3139_;
goto v___jp_3125_;
}
else
{
lean_object* v___x_3142_; lean_object* v___x_3144_; 
v___x_3142_ = l_Lean_LocalDecl_fvarId(v_val_3135_);
lean_dec(v_val_3135_);
if (v_isShared_3138_ == 0)
{
lean_ctor_set(v___x_3137_, 0, v___x_3142_);
v___x_3144_ = v___x_3137_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v___x_3142_);
v___x_3144_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
uint8_t v___x_3145_; lean_object* v___x_3146_; lean_object* v___y_3147_; uint8_t v___y_3148_; 
v___x_3145_ = 5;
v___x_3146_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_3140_, v___x_3144_, v___x_3145_, v___x_3146_, v___y_3109_, v___y_3110_);
v___y_3147_ = _res.v0;
v___y_3148_ = _res.v1;
}
if (v___y_3148_ == 0)
{
if (lean_obj_tag(v___y_3147_) == 0)
{
lean_object* v_a_3149_; lean_object* v___x_3151_; uint8_t v_isShared_3152_; uint8_t v_isSharedCheck_3157_; 
lean_del_object(v___x_3122_);
v_a_3149_ = lean_ctor_get(v___y_3147_, 0);
v_isSharedCheck_3157_ = !lean_is_exclusive(v___y_3147_);
if (v_isSharedCheck_3157_ == 0)
{
v___x_3151_ = v___y_3147_;
v_isShared_3152_ = v_isSharedCheck_3157_;
goto v_resetjp_3150_;
}
else
{
lean_inc(v_a_3149_);
lean_dec(v___y_3147_);
v___x_3151_ = lean_box(0);
v_isShared_3152_ = v_isSharedCheck_3157_;
goto v_resetjp_3150_;
}
v_resetjp_3150_:
{
lean_object* v___x_3154_; 
if (v_isShared_3152_ == 0)
{
v___x_3154_ = v___x_3151_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v_a_3149_);
v___x_3154_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
uint8_t v_tag_3155_; 
v_tag_3155_ = 0;
struct lean_results_1 _res = {v___x_3154_, v_tag_3155_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v___y_3147_, 1);
v_a_3126_ = v___x_3139_;
goto v___jp_3125_;
}
}
else
{
uint8_t v_tag_3158_; 
lean_del_object(v___x_3122_);
v_tag_3158_ = 1;
struct lean_results_1 _res = {v___y_3147_, v_tag_3158_};
return _res;
}
}
}
}
}
else
{
v_a_3126_ = v_snd_3120_;
goto v___jp_3125_;
}
v___jp_3125_:
{
lean_object* v___x_3128_; 
if (v_isShared_3123_ == 0)
{
lean_ctor_set(v___x_3122_, 1, v_a_3126_);
lean_ctor_set(v___x_3122_, 0, v___x_3124_);
v___x_3128_ = v___x_3122_;
goto v_reusejp_3127_;
}
else
{
lean_object* v_reuseFailAlloc_3133_; 
v_reuseFailAlloc_3133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3133_, 0, v___x_3124_);
lean_ctor_set(v_reuseFailAlloc_3133_, 1, v_a_3126_);
v___x_3128_ = v_reuseFailAlloc_3133_;
goto v_reusejp_3127_;
}
v_reusejp_3127_:
{
size_t v___x_3129_; size_t v___x_3130_; 
v___x_3129_ = ((size_t)1ULL);
v___x_3130_ = lean_usize_add(v_i_3107_, v___x_3129_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(v_id_3103_, v_danglingDot_3104_, v_as_3105_, v_sz_3106_, v___x_3130_, v___x_3128_, v___y_3109_, v___y_3110_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17___boxed(lean_object* v_id_3163_, lean_object* v_danglingDot_3164_, lean_object* v_as_3165_, lean_object* v_sz_3166_, lean_object* v_i_3167_, lean_object* v_b_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_){
_start:
{
uint8_t v_danglingDot_boxed_3177_; size_t v_sz_boxed_3178_; size_t v_i_boxed_3179_; lean_object* v_res_3180_; 
v_danglingDot_boxed_3177_ = lean_unbox(v_danglingDot_3164_);
v_sz_boxed_3178_ = lean_unbox_usize(v_sz_3166_);
lean_dec(v_sz_3166_);
v_i_boxed_3179_ = lean_unbox_usize(v_i_3167_);
lean_dec(v_i_3167_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17(v_id_3163_, v_danglingDot_boxed_3177_, v_as_3165_, v_sz_boxed_3178_, v_i_boxed_3179_, v_b_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v_res_3180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3180_, 0, _res.v0);
}
lean_dec(v___y_3175_);
lean_dec_ref(v___y_3174_);
lean_dec(v___y_3173_);
lean_dec_ref(v___y_3172_);
lean_dec_ref(v___y_3171_);
lean_dec(v___y_3170_);
lean_dec_ref(v___y_3169_);
lean_dec_ref(v_as_3165_);
lean_dec(v_id_3163_);
return v_res_3180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(lean_object* v_init_3181_, lean_object* v_id_3182_, uint8_t v_danglingDot_3183_, lean_object* v_n_3184_, lean_object* v_b_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_){
_start:
{
if (lean_ptr_tag(v_n_3184_) == 0)
{
lean_object* v_cs_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; size_t v_sz_3197_; size_t v___x_3198_; lean_object* v___y_3199_; uint8_t v___y_3200_; 
v_cs_3194_ = lean_ctor_get(v_n_3184_, 0);
v___x_3195_ = lean_box(0);
v___x_3196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3196_, 0, v___x_3195_);
lean_ctor_set(v___x_3196_, 1, v_b_3185_);
v_sz_3197_ = lean_array_size(v_cs_3194_);
v___x_3198_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16(v_init_3181_, v_id_3182_, v_danglingDot_3183_, v_cs_3194_, v_sz_3197_, v___x_3198_, v___x_3196_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_);
v___y_3199_ = _res.v0;
v___y_3200_ = _res.v1;
}
if (v___y_3200_ == 0)
{
if (lean_obj_tag(v___y_3199_) == 0)
{
lean_object* v_a_3201_; lean_object* v___x_3203_; uint8_t v_isShared_3204_; uint8_t v_isSharedCheck_3209_; 
v_a_3201_ = lean_ctor_get(v___y_3199_, 0);
v_isSharedCheck_3209_ = !lean_is_exclusive(v___y_3199_);
if (v_isSharedCheck_3209_ == 0)
{
v___x_3203_ = v___y_3199_;
v_isShared_3204_ = v_isSharedCheck_3209_;
goto v_resetjp_3202_;
}
else
{
lean_inc(v_a_3201_);
lean_dec(v___y_3199_);
v___x_3203_ = lean_box(0);
v_isShared_3204_ = v_isSharedCheck_3209_;
goto v_resetjp_3202_;
}
v_resetjp_3202_:
{
lean_object* v___x_3206_; 
if (v_isShared_3204_ == 0)
{
v___x_3206_ = v___x_3203_;
goto v_reusejp_3205_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v_a_3201_);
v___x_3206_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3205_;
}
v_reusejp_3205_:
{
uint8_t v_tag_3207_; 
v_tag_3207_ = 0;
struct lean_results_1 _res = {v___x_3206_, v_tag_3207_};
return _res;
}
}
}
else
{
lean_object* v_a_3210_; lean_object* v___x_3212_; uint8_t v_isShared_3213_; uint8_t v_isSharedCheck_3226_; 
v_a_3210_ = lean_ctor_get(v___y_3199_, 0);
v_isSharedCheck_3226_ = !lean_is_exclusive(v___y_3199_);
if (v_isSharedCheck_3226_ == 0)
{
v___x_3212_ = v___y_3199_;
v_isShared_3213_ = v_isSharedCheck_3226_;
goto v_resetjp_3211_;
}
else
{
lean_inc(v_a_3210_);
lean_dec(v___y_3199_);
v___x_3212_ = lean_box(0);
v_isShared_3213_ = v_isSharedCheck_3226_;
goto v_resetjp_3211_;
}
v_resetjp_3211_:
{
lean_object* v_fst_3214_; 
v_fst_3214_ = lean_ctor_get(v_a_3210_, 0);
if (!lean_is_scalar(v_fst_3214_))
{
lean_object* v_val_3221_; lean_object* v___x_3223_; 
lean_inc_ref(v_fst_3214_);
lean_dec(v_a_3210_);
v_val_3221_ = lean_ctor_get(v_fst_3214_, 0);
lean_inc(v_val_3221_);
lean_dec_ref_known(v_fst_3214_, 1);
if (v_isShared_3213_ == 0)
{
lean_ctor_set(v___x_3212_, 0, v_val_3221_);
v___x_3223_ = v___x_3212_;
goto v_reusejp_3222_;
}
else
{
lean_object* v_reuseFailAlloc_3225_; 
v_reuseFailAlloc_3225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3225_, 0, v_val_3221_);
v___x_3223_ = v_reuseFailAlloc_3225_;
goto v_reusejp_3222_;
}
v_reusejp_3222_:
{
uint8_t v_tag_3224_; 
v_tag_3224_ = 0;
struct lean_results_1 _res = {v___x_3223_, v_tag_3224_};
return _res;
}
}
else
{
lean_object* v_snd_3215_; lean_object* v___x_3216_; lean_object* v___x_3218_; 
v_snd_3215_ = lean_ctor_get(v_a_3210_, 1);
lean_inc(v_snd_3215_);
lean_dec(v_a_3210_);
v___x_3216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3216_, 0, v_snd_3215_);
if (v_isShared_3213_ == 0)
{
lean_ctor_set(v___x_3212_, 0, v___x_3216_);
v___x_3218_ = v___x_3212_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v___x_3216_);
v___x_3218_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
uint8_t v_tag_3219_; 
v_tag_3219_ = 0;
struct lean_results_1 _res = {v___x_3218_, v_tag_3219_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3227_; 
v_tag_3227_ = 1;
struct lean_results_1 _res = {v___y_3199_, v_tag_3227_};
return _res;
}
}
else
{
lean_object* v_vs_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; size_t v_sz_3231_; size_t v___x_3232_; lean_object* v___y_3233_; uint8_t v___y_3234_; 
v_vs_3228_ = lean_ctor_get(v_n_3184_, 0);
v___x_3229_ = lean_box(0);
v___x_3230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3230_, 0, v___x_3229_);
lean_ctor_set(v___x_3230_, 1, v_b_3185_);
v_sz_3231_ = lean_array_size(v_vs_3228_);
v___x_3232_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17(v_id_3182_, v_danglingDot_3183_, v_vs_3228_, v_sz_3231_, v___x_3232_, v___x_3230_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_);
v___y_3233_ = _res.v0;
v___y_3234_ = _res.v1;
}
if (v___y_3234_ == 0)
{
if (lean_obj_tag(v___y_3233_) == 0)
{
lean_object* v_a_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3243_; 
v_a_3235_ = lean_ctor_get(v___y_3233_, 0);
v_isSharedCheck_3243_ = !lean_is_exclusive(v___y_3233_);
if (v_isSharedCheck_3243_ == 0)
{
v___x_3237_ = v___y_3233_;
v_isShared_3238_ = v_isSharedCheck_3243_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_a_3235_);
lean_dec(v___y_3233_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3243_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
lean_object* v___x_3240_; 
if (v_isShared_3238_ == 0)
{
v___x_3240_ = v___x_3237_;
goto v_reusejp_3239_;
}
else
{
lean_object* v_reuseFailAlloc_3242_; 
v_reuseFailAlloc_3242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3242_, 0, v_a_3235_);
v___x_3240_ = v_reuseFailAlloc_3242_;
goto v_reusejp_3239_;
}
v_reusejp_3239_:
{
uint8_t v_tag_3241_; 
v_tag_3241_ = 0;
struct lean_results_1 _res = {v___x_3240_, v_tag_3241_};
return _res;
}
}
}
else
{
lean_object* v_a_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3260_; 
v_a_3244_ = lean_ctor_get(v___y_3233_, 0);
v_isSharedCheck_3260_ = !lean_is_exclusive(v___y_3233_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3246_ = v___y_3233_;
v_isShared_3247_ = v_isSharedCheck_3260_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_a_3244_);
lean_dec(v___y_3233_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3260_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v_fst_3248_; 
v_fst_3248_ = lean_ctor_get(v_a_3244_, 0);
if (!lean_is_scalar(v_fst_3248_))
{
lean_object* v_val_3255_; lean_object* v___x_3257_; 
lean_inc_ref(v_fst_3248_);
lean_dec(v_a_3244_);
v_val_3255_ = lean_ctor_get(v_fst_3248_, 0);
lean_inc(v_val_3255_);
lean_dec_ref_known(v_fst_3248_, 1);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 0, v_val_3255_);
v___x_3257_ = v___x_3246_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_val_3255_);
v___x_3257_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
uint8_t v_tag_3258_; 
v_tag_3258_ = 0;
struct lean_results_1 _res = {v___x_3257_, v_tag_3258_};
return _res;
}
}
else
{
lean_object* v_snd_3249_; lean_object* v___x_3250_; lean_object* v___x_3252_; 
v_snd_3249_ = lean_ctor_get(v_a_3244_, 1);
lean_inc(v_snd_3249_);
lean_dec(v_a_3244_);
v___x_3250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3250_, 0, v_snd_3249_);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 0, v___x_3250_);
v___x_3252_ = v___x_3246_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3254_; 
v_reuseFailAlloc_3254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3254_, 0, v___x_3250_);
v___x_3252_ = v_reuseFailAlloc_3254_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
uint8_t v_tag_3253_; 
v_tag_3253_ = 0;
struct lean_results_1 _res = {v___x_3252_, v_tag_3253_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3261_; 
v_tag_3261_ = 1;
struct lean_results_1 _res = {v___y_3233_, v_tag_3261_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16(lean_object* v_init_3262_, lean_object* v_id_3263_, uint8_t v_danglingDot_3264_, lean_object* v_as_3265_, size_t v_sz_3266_, size_t v_i_3267_, lean_object* v_b_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
uint8_t v___x_3277_; 
v___x_3277_ = lean_usize_dec_lt(v_i_3267_, v_sz_3266_);
if (v___x_3277_ == 0)
{
lean_object* v___x_3278_; uint8_t v_tag_3279_; 
v___x_3278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3278_, 0, v_b_3268_);
v_tag_3279_ = 0;
struct lean_results_1 _res = {v___x_3278_, v_tag_3279_};
return _res;
}
else
{
lean_object* v_snd_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3319_; 
v_snd_3280_ = lean_ctor_get(v_b_3268_, 1);
v_isSharedCheck_3319_ = !lean_is_exclusive(v_b_3268_);
if (v_isSharedCheck_3319_ == 0)
{
lean_object* v_unused_3320_; 
v_unused_3320_ = lean_ctor_get(v_b_3268_, 0);
lean_dec(v_unused_3320_);
v___x_3282_ = v_b_3268_;
v_isShared_3283_ = v_isSharedCheck_3319_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_snd_3280_);
lean_dec(v_b_3268_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3319_;
goto v_resetjp_3281_;
}
v_resetjp_3281_:
{
lean_object* v___x_3284_; lean_object* v_a_3285_; lean_object* v___y_3286_; uint8_t v___y_3287_; 
v___x_3284_ = lean_box(0);
v_a_3285_ = lean_array_uget_borrowed(v_as_3265_, v_i_3267_);
lean_inc(v_snd_3280_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(v_init_3262_, v_id_3263_, v_danglingDot_3264_, v_a_3285_, v_snd_3280_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_);
v___y_3286_ = _res.v0;
v___y_3287_ = _res.v1;
}
if (v___y_3287_ == 0)
{
if (lean_obj_tag(v___y_3286_) == 0)
{
lean_object* v_a_3288_; lean_object* v___x_3290_; uint8_t v_isShared_3291_; uint8_t v_isSharedCheck_3296_; 
lean_del_object(v___x_3282_);
lean_dec(v_snd_3280_);
v_a_3288_ = lean_ctor_get(v___y_3286_, 0);
v_isSharedCheck_3296_ = !lean_is_exclusive(v___y_3286_);
if (v_isSharedCheck_3296_ == 0)
{
v___x_3290_ = v___y_3286_;
v_isShared_3291_ = v_isSharedCheck_3296_;
goto v_resetjp_3289_;
}
else
{
lean_inc(v_a_3288_);
lean_dec(v___y_3286_);
v___x_3290_ = lean_box(0);
v_isShared_3291_ = v_isSharedCheck_3296_;
goto v_resetjp_3289_;
}
v_resetjp_3289_:
{
lean_object* v___x_3293_; 
if (v_isShared_3291_ == 0)
{
v___x_3293_ = v___x_3290_;
goto v_reusejp_3292_;
}
else
{
lean_object* v_reuseFailAlloc_3295_; 
v_reuseFailAlloc_3295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3295_, 0, v_a_3288_);
v___x_3293_ = v_reuseFailAlloc_3295_;
goto v_reusejp_3292_;
}
v_reusejp_3292_:
{
uint8_t v_tag_3294_; 
v_tag_3294_ = 0;
struct lean_results_1 _res = {v___x_3293_, v_tag_3294_};
return _res;
}
}
}
else
{
lean_object* v_a_3297_; lean_object* v___x_3299_; uint8_t v_isShared_3300_; uint8_t v_isSharedCheck_3317_; 
v_a_3297_ = lean_ctor_get(v___y_3286_, 0);
v_isSharedCheck_3317_ = !lean_is_exclusive(v___y_3286_);
if (v_isSharedCheck_3317_ == 0)
{
v___x_3299_ = v___y_3286_;
v_isShared_3300_ = v_isSharedCheck_3317_;
goto v_resetjp_3298_;
}
else
{
lean_inc(v_a_3297_);
lean_dec(v___y_3286_);
v___x_3299_ = lean_box(0);
v_isShared_3300_ = v_isSharedCheck_3317_;
goto v_resetjp_3298_;
}
v_resetjp_3298_:
{
if (lean_obj_tag(v_a_3297_) == 0)
{
lean_object* v___x_3301_; lean_object* v___x_3303_; 
v___x_3301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3301_, 0, v_a_3297_);
if (v_isShared_3283_ == 0)
{
lean_ctor_set(v___x_3282_, 0, v___x_3301_);
v___x_3303_ = v___x_3282_;
goto v_reusejp_3302_;
}
else
{
lean_object* v_reuseFailAlloc_3308_; 
v_reuseFailAlloc_3308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3308_, 0, v___x_3301_);
lean_ctor_set(v_reuseFailAlloc_3308_, 1, v_snd_3280_);
v___x_3303_ = v_reuseFailAlloc_3308_;
goto v_reusejp_3302_;
}
v_reusejp_3302_:
{
lean_object* v___x_3305_; 
if (v_isShared_3300_ == 0)
{
lean_ctor_set(v___x_3299_, 0, v___x_3303_);
v___x_3305_ = v___x_3299_;
goto v_reusejp_3304_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v___x_3303_);
v___x_3305_ = v_reuseFailAlloc_3307_;
goto v_reusejp_3304_;
}
v_reusejp_3304_:
{
uint8_t v_tag_3306_; 
v_tag_3306_ = 0;
struct lean_results_1 _res = {v___x_3305_, v_tag_3306_};
return _res;
}
}
}
else
{
lean_object* v_a_3309_; lean_object* v___x_3311_; 
lean_del_object(v___x_3299_);
lean_dec(v_snd_3280_);
v_a_3309_ = lean_ctor_get(v_a_3297_, 0);
lean_inc(v_a_3309_);
lean_dec_ref_known(v_a_3297_, 1);
if (v_isShared_3283_ == 0)
{
lean_ctor_set(v___x_3282_, 1, v_a_3309_);
lean_ctor_set(v___x_3282_, 0, v___x_3284_);
v___x_3311_ = v___x_3282_;
goto v_reusejp_3310_;
}
else
{
lean_object* v_reuseFailAlloc_3316_; 
v_reuseFailAlloc_3316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3316_, 0, v___x_3284_);
lean_ctor_set(v_reuseFailAlloc_3316_, 1, v_a_3309_);
v___x_3311_ = v_reuseFailAlloc_3316_;
goto v_reusejp_3310_;
}
v_reusejp_3310_:
{
size_t v___x_3312_; size_t v___x_3313_; 
v___x_3312_ = ((size_t)1ULL);
v___x_3313_ = lean_usize_add(v_i_3267_, v___x_3312_);
v_i_3267_ = v___x_3313_;
v_b_3268_ = v___x_3311_;
goto _start;
}
}
}
}
}
else
{
uint8_t v_tag_3318_; 
lean_del_object(v___x_3282_);
lean_dec(v_snd_3280_);
v_tag_3318_ = 1;
struct lean_results_1 _res = {v___y_3286_, v_tag_3318_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16___boxed(lean_object* v_init_3321_, lean_object* v_id_3322_, lean_object* v_danglingDot_3323_, lean_object* v_as_3324_, lean_object* v_sz_3325_, lean_object* v_i_3326_, lean_object* v_b_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_){
_start:
{
uint8_t v_danglingDot_boxed_3336_; size_t v_sz_boxed_3337_; size_t v_i_boxed_3338_; lean_object* v_res_3339_; 
v_danglingDot_boxed_3336_ = lean_unbox(v_danglingDot_3323_);
v_sz_boxed_3337_ = lean_unbox_usize(v_sz_3325_);
lean_dec(v_sz_3325_);
v_i_boxed_3338_ = lean_unbox_usize(v_i_3326_);
lean_dec(v_i_3326_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__16(v_init_3321_, v_id_3322_, v_danglingDot_boxed_3336_, v_as_3324_, v_sz_boxed_3337_, v_i_boxed_3338_, v_b_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_);
v_res_3339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3339_, 0, _res.v0);
}
lean_dec(v___y_3334_);
lean_dec_ref(v___y_3333_);
lean_dec(v___y_3332_);
lean_dec_ref(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec_ref(v___y_3328_);
lean_dec_ref(v_as_3324_);
lean_dec(v_id_3322_);
return v_res_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11___boxed(lean_object* v_init_3340_, lean_object* v_id_3341_, lean_object* v_danglingDot_3342_, lean_object* v_n_3343_, lean_object* v_b_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_){
_start:
{
uint8_t v_danglingDot_boxed_3353_; lean_object* v_res_3354_; 
v_danglingDot_boxed_3353_ = lean_unbox(v_danglingDot_3342_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(v_init_3340_, v_id_3341_, v_danglingDot_boxed_3353_, v_n_3343_, v_b_3344_, v___y_3345_, v___y_3346_, v___y_3347_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_);
v_res_3354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3354_, 0, _res.v0);
}
lean_dec(v___y_3351_);
lean_dec_ref(v___y_3350_);
lean_dec(v___y_3349_);
lean_dec_ref(v___y_3348_);
lean_dec_ref(v___y_3347_);
lean_dec(v___y_3346_);
lean_dec_ref(v___y_3345_);
lean_dec_ref(v_n_3343_);
lean_dec(v_id_3341_);
return v_res_3354_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(lean_object* v_id_3355_, uint8_t v_danglingDot_3356_, lean_object* v_as_3357_, size_t v_sz_3358_, size_t v_i_3359_, lean_object* v_b_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_){
_start:
{
uint8_t v___x_3364_; 
v___x_3364_ = lean_usize_dec_lt(v_i_3359_, v_sz_3358_);
if (v___x_3364_ == 0)
{
lean_object* v___x_3365_; uint8_t v_tag_3366_; 
v___x_3365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3365_, 0, v_b_3360_);
v_tag_3366_ = 0;
struct lean_results_1 _res = {v___x_3365_, v_tag_3366_};
return _res;
}
else
{
lean_object* v_snd_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3408_; 
v_snd_3367_ = lean_ctor_get(v_b_3360_, 1);
v_isSharedCheck_3408_ = !lean_is_exclusive(v_b_3360_);
if (v_isSharedCheck_3408_ == 0)
{
lean_object* v_unused_3409_; 
v_unused_3409_ = lean_ctor_get(v_b_3360_, 0);
lean_dec(v_unused_3409_);
v___x_3369_ = v_b_3360_;
v_isShared_3370_ = v_isSharedCheck_3408_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_snd_3367_);
lean_dec(v_b_3360_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3408_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v___x_3371_; lean_object* v_a_3373_; lean_object* v_a_3381_; 
v___x_3371_ = lean_box(0);
v_a_3381_ = lean_array_uget(v_as_3357_, v_i_3359_);
if (!lean_is_scalar(v_a_3381_))
{
lean_object* v_val_3382_; lean_object* v___x_3384_; uint8_t v_isShared_3385_; uint8_t v_isSharedCheck_3407_; 
lean_dec(v_snd_3367_);
v_val_3382_ = lean_ctor_get(v_a_3381_, 0);
v_isSharedCheck_3407_ = !lean_is_exclusive(v_a_3381_);
if (v_isSharedCheck_3407_ == 0)
{
v___x_3384_ = v_a_3381_;
v_isShared_3385_ = v_isSharedCheck_3407_;
goto v_resetjp_3383_;
}
else
{
lean_inc(v_val_3382_);
lean_dec(v_a_3381_);
v___x_3384_ = lean_box(0);
v_isShared_3385_ = v_isSharedCheck_3407_;
goto v_resetjp_3383_;
}
v_resetjp_3383_:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; uint8_t v___x_3388_; 
v___x_3386_ = lean_box(0);
v___x_3387_ = l_Lean_LocalDecl_userName(v_val_3382_);
v___x_3388_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3355_, v___x_3387_, v_danglingDot_3356_);
if (v___x_3388_ == 0)
{
lean_dec(v___x_3387_);
lean_del_object(v___x_3384_);
lean_dec(v_val_3382_);
v_a_3373_ = v___x_3386_;
goto v___jp_3372_;
}
else
{
lean_object* v___x_3389_; lean_object* v___x_3391_; 
v___x_3389_ = l_Lean_LocalDecl_fvarId(v_val_3382_);
lean_dec(v_val_3382_);
if (v_isShared_3385_ == 0)
{
lean_ctor_set(v___x_3384_, 0, v___x_3389_);
v___x_3391_ = v___x_3384_;
goto v_reusejp_3390_;
}
else
{
lean_object* v_reuseFailAlloc_3406_; 
v_reuseFailAlloc_3406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3406_, 0, v___x_3389_);
v___x_3391_ = v_reuseFailAlloc_3406_;
goto v_reusejp_3390_;
}
v_reusejp_3390_:
{
uint8_t v___x_3392_; lean_object* v___x_3393_; lean_object* v___y_3394_; uint8_t v___y_3395_; 
v___x_3392_ = 5;
v___x_3393_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_3387_, v___x_3391_, v___x_3392_, v___x_3393_, v___y_3361_, v___y_3362_);
v___y_3394_ = _res.v0;
v___y_3395_ = _res.v1;
}
if (v___y_3395_ == 0)
{
if (lean_obj_tag(v___y_3394_) == 0)
{
lean_object* v_a_3396_; lean_object* v___x_3398_; uint8_t v_isShared_3399_; uint8_t v_isSharedCheck_3404_; 
lean_del_object(v___x_3369_);
v_a_3396_ = lean_ctor_get(v___y_3394_, 0);
v_isSharedCheck_3404_ = !lean_is_exclusive(v___y_3394_);
if (v_isSharedCheck_3404_ == 0)
{
v___x_3398_ = v___y_3394_;
v_isShared_3399_ = v_isSharedCheck_3404_;
goto v_resetjp_3397_;
}
else
{
lean_inc(v_a_3396_);
lean_dec(v___y_3394_);
v___x_3398_ = lean_box(0);
v_isShared_3399_ = v_isSharedCheck_3404_;
goto v_resetjp_3397_;
}
v_resetjp_3397_:
{
lean_object* v___x_3401_; 
if (v_isShared_3399_ == 0)
{
v___x_3401_ = v___x_3398_;
goto v_reusejp_3400_;
}
else
{
lean_object* v_reuseFailAlloc_3403_; 
v_reuseFailAlloc_3403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3403_, 0, v_a_3396_);
v___x_3401_ = v_reuseFailAlloc_3403_;
goto v_reusejp_3400_;
}
v_reusejp_3400_:
{
uint8_t v_tag_3402_; 
v_tag_3402_ = 0;
struct lean_results_1 _res = {v___x_3401_, v_tag_3402_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v___y_3394_, 1);
v_a_3373_ = v___x_3386_;
goto v___jp_3372_;
}
}
else
{
uint8_t v_tag_3405_; 
lean_del_object(v___x_3369_);
v_tag_3405_ = 1;
struct lean_results_1 _res = {v___y_3394_, v_tag_3405_};
return _res;
}
}
}
}
}
else
{
v_a_3373_ = v_snd_3367_;
goto v___jp_3372_;
}
v___jp_3372_:
{
lean_object* v___x_3375_; 
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 1, v_a_3373_);
lean_ctor_set(v___x_3369_, 0, v___x_3371_);
v___x_3375_ = v___x_3369_;
goto v_reusejp_3374_;
}
else
{
lean_object* v_reuseFailAlloc_3380_; 
v_reuseFailAlloc_3380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3380_, 0, v___x_3371_);
lean_ctor_set(v_reuseFailAlloc_3380_, 1, v_a_3373_);
v___x_3375_ = v_reuseFailAlloc_3380_;
goto v_reusejp_3374_;
}
v_reusejp_3374_:
{
size_t v___x_3376_; size_t v___x_3377_; 
v___x_3376_ = ((size_t)1ULL);
v___x_3377_ = lean_usize_add(v_i_3359_, v___x_3376_);
v_i_3359_ = v___x_3377_;
v_b_3360_ = v___x_3375_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg___boxed(lean_object* v_id_3410_, lean_object* v_danglingDot_3411_, lean_object* v_as_3412_, lean_object* v_sz_3413_, lean_object* v_i_3414_, lean_object* v_b_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
uint8_t v_danglingDot_boxed_3419_; size_t v_sz_boxed_3420_; size_t v_i_boxed_3421_; lean_object* v_res_3422_; 
v_danglingDot_boxed_3419_ = lean_unbox(v_danglingDot_3411_);
v_sz_boxed_3420_ = lean_unbox_usize(v_sz_3413_);
lean_dec(v_sz_3413_);
v_i_boxed_3421_ = lean_unbox_usize(v_i_3414_);
lean_dec(v_i_3414_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(v_id_3410_, v_danglingDot_boxed_3419_, v_as_3412_, v_sz_boxed_3420_, v_i_boxed_3421_, v_b_3415_, v___y_3416_, v___y_3417_);
v_res_3422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3422_, 0, _res.v0);
}
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
lean_dec_ref(v_as_3412_);
lean_dec(v_id_3410_);
return v_res_3422_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12(lean_object* v_id_3423_, uint8_t v_danglingDot_3424_, lean_object* v_as_3425_, size_t v_sz_3426_, size_t v_i_3427_, lean_object* v_b_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_){
_start:
{
uint8_t v___x_3437_; 
v___x_3437_ = lean_usize_dec_lt(v_i_3427_, v_sz_3426_);
if (v___x_3437_ == 0)
{
lean_object* v___x_3438_; uint8_t v_tag_3439_; 
v___x_3438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3438_, 0, v_b_3428_);
v_tag_3439_ = 0;
struct lean_results_1 _res = {v___x_3438_, v_tag_3439_};
return _res;
}
else
{
lean_object* v_snd_3440_; lean_object* v___x_3442_; uint8_t v_isShared_3443_; uint8_t v_isSharedCheck_3481_; 
v_snd_3440_ = lean_ctor_get(v_b_3428_, 1);
v_isSharedCheck_3481_ = !lean_is_exclusive(v_b_3428_);
if (v_isSharedCheck_3481_ == 0)
{
lean_object* v_unused_3482_; 
v_unused_3482_ = lean_ctor_get(v_b_3428_, 0);
lean_dec(v_unused_3482_);
v___x_3442_ = v_b_3428_;
v_isShared_3443_ = v_isSharedCheck_3481_;
goto v_resetjp_3441_;
}
else
{
lean_inc(v_snd_3440_);
lean_dec(v_b_3428_);
v___x_3442_ = lean_box(0);
v_isShared_3443_ = v_isSharedCheck_3481_;
goto v_resetjp_3441_;
}
v_resetjp_3441_:
{
lean_object* v___x_3444_; lean_object* v_a_3446_; lean_object* v_a_3454_; 
v___x_3444_ = lean_box(0);
v_a_3454_ = lean_array_uget(v_as_3425_, v_i_3427_);
if (!lean_is_scalar(v_a_3454_))
{
lean_object* v_val_3455_; lean_object* v___x_3457_; uint8_t v_isShared_3458_; uint8_t v_isSharedCheck_3480_; 
lean_dec(v_snd_3440_);
v_val_3455_ = lean_ctor_get(v_a_3454_, 0);
v_isSharedCheck_3480_ = !lean_is_exclusive(v_a_3454_);
if (v_isSharedCheck_3480_ == 0)
{
v___x_3457_ = v_a_3454_;
v_isShared_3458_ = v_isSharedCheck_3480_;
goto v_resetjp_3456_;
}
else
{
lean_inc(v_val_3455_);
lean_dec(v_a_3454_);
v___x_3457_ = lean_box(0);
v_isShared_3458_ = v_isSharedCheck_3480_;
goto v_resetjp_3456_;
}
v_resetjp_3456_:
{
lean_object* v___x_3459_; lean_object* v___x_3460_; uint8_t v___x_3461_; 
v___x_3459_ = lean_box(0);
v___x_3460_ = l_Lean_LocalDecl_userName(v_val_3455_);
v___x_3461_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3423_, v___x_3460_, v_danglingDot_3424_);
if (v___x_3461_ == 0)
{
lean_dec(v___x_3460_);
lean_del_object(v___x_3457_);
lean_dec(v_val_3455_);
v_a_3446_ = v___x_3459_;
goto v___jp_3445_;
}
else
{
lean_object* v___x_3462_; lean_object* v___x_3464_; 
v___x_3462_ = l_Lean_LocalDecl_fvarId(v_val_3455_);
lean_dec(v_val_3455_);
if (v_isShared_3458_ == 0)
{
lean_ctor_set(v___x_3457_, 0, v___x_3462_);
v___x_3464_ = v___x_3457_;
goto v_reusejp_3463_;
}
else
{
lean_object* v_reuseFailAlloc_3479_; 
v_reuseFailAlloc_3479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3479_, 0, v___x_3462_);
v___x_3464_ = v_reuseFailAlloc_3479_;
goto v_reusejp_3463_;
}
v_reusejp_3463_:
{
uint8_t v___x_3465_; lean_object* v___x_3466_; lean_object* v___y_3467_; uint8_t v___y_3468_; 
v___x_3465_ = 5;
v___x_3466_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_3460_, v___x_3464_, v___x_3465_, v___x_3466_, v___y_3429_, v___y_3430_);
v___y_3467_ = _res.v0;
v___y_3468_ = _res.v1;
}
if (v___y_3468_ == 0)
{
if (lean_obj_tag(v___y_3467_) == 0)
{
lean_object* v_a_3469_; lean_object* v___x_3471_; uint8_t v_isShared_3472_; uint8_t v_isSharedCheck_3477_; 
lean_del_object(v___x_3442_);
v_a_3469_ = lean_ctor_get(v___y_3467_, 0);
v_isSharedCheck_3477_ = !lean_is_exclusive(v___y_3467_);
if (v_isSharedCheck_3477_ == 0)
{
v___x_3471_ = v___y_3467_;
v_isShared_3472_ = v_isSharedCheck_3477_;
goto v_resetjp_3470_;
}
else
{
lean_inc(v_a_3469_);
lean_dec(v___y_3467_);
v___x_3471_ = lean_box(0);
v_isShared_3472_ = v_isSharedCheck_3477_;
goto v_resetjp_3470_;
}
v_resetjp_3470_:
{
lean_object* v___x_3474_; 
if (v_isShared_3472_ == 0)
{
v___x_3474_ = v___x_3471_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v_a_3469_);
v___x_3474_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3473_;
}
v_reusejp_3473_:
{
uint8_t v_tag_3475_; 
v_tag_3475_ = 0;
struct lean_results_1 _res = {v___x_3474_, v_tag_3475_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v___y_3467_, 1);
v_a_3446_ = v___x_3459_;
goto v___jp_3445_;
}
}
else
{
uint8_t v_tag_3478_; 
lean_del_object(v___x_3442_);
v_tag_3478_ = 1;
struct lean_results_1 _res = {v___y_3467_, v_tag_3478_};
return _res;
}
}
}
}
}
else
{
v_a_3446_ = v_snd_3440_;
goto v___jp_3445_;
}
v___jp_3445_:
{
lean_object* v___x_3448_; 
if (v_isShared_3443_ == 0)
{
lean_ctor_set(v___x_3442_, 1, v_a_3446_);
lean_ctor_set(v___x_3442_, 0, v___x_3444_);
v___x_3448_ = v___x_3442_;
goto v_reusejp_3447_;
}
else
{
lean_object* v_reuseFailAlloc_3453_; 
v_reuseFailAlloc_3453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3453_, 0, v___x_3444_);
lean_ctor_set(v_reuseFailAlloc_3453_, 1, v_a_3446_);
v___x_3448_ = v_reuseFailAlloc_3453_;
goto v_reusejp_3447_;
}
v_reusejp_3447_:
{
size_t v___x_3449_; size_t v___x_3450_; 
v___x_3449_ = ((size_t)1ULL);
v___x_3450_ = lean_usize_add(v_i_3427_, v___x_3449_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(v_id_3423_, v_danglingDot_3424_, v_as_3425_, v_sz_3426_, v___x_3450_, v___x_3448_, v___y_3429_, v___y_3430_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12___boxed(lean_object* v_id_3483_, lean_object* v_danglingDot_3484_, lean_object* v_as_3485_, lean_object* v_sz_3486_, lean_object* v_i_3487_, lean_object* v_b_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_){
_start:
{
uint8_t v_danglingDot_boxed_3497_; size_t v_sz_boxed_3498_; size_t v_i_boxed_3499_; lean_object* v_res_3500_; 
v_danglingDot_boxed_3497_ = lean_unbox(v_danglingDot_3484_);
v_sz_boxed_3498_ = lean_unbox_usize(v_sz_3486_);
lean_dec(v_sz_3486_);
v_i_boxed_3499_ = lean_unbox_usize(v_i_3487_);
lean_dec(v_i_3487_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12(v_id_3483_, v_danglingDot_boxed_3497_, v_as_3485_, v_sz_boxed_3498_, v_i_boxed_3499_, v_b_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_);
v_res_3500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3500_, 0, _res.v0);
}
lean_dec(v___y_3495_);
lean_dec_ref(v___y_3494_);
lean_dec(v___y_3493_);
lean_dec_ref(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec_ref(v___y_3489_);
lean_dec_ref(v_as_3485_);
lean_dec(v_id_3483_);
return v_res_3500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6(lean_object* v_id_3501_, uint8_t v_danglingDot_3502_, lean_object* v_t_3503_, lean_object* v_init_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_){
_start:
{
lean_object* v_b_3514_; lean_object* v_root_3517_; lean_object* v_tail_3518_; lean_object* v___y_3519_; uint8_t v___y_3520_; 
v_root_3517_ = lean_ctor_get(v_t_3503_, 0);
v_tail_3518_ = lean_ctor_get(v_t_3503_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11(v_init_3504_, v_id_3501_, v_danglingDot_3502_, v_root_3517_, v_init_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_);
v___y_3519_ = _res.v0;
v___y_3520_ = _res.v1;
}
if (v___y_3520_ == 0)
{
if (lean_obj_tag(v___y_3519_) == 0)
{
lean_object* v_a_3521_; lean_object* v___x_3523_; uint8_t v_isShared_3524_; uint8_t v_isSharedCheck_3529_; 
v_a_3521_ = lean_ctor_get(v___y_3519_, 0);
v_isSharedCheck_3529_ = !lean_is_exclusive(v___y_3519_);
if (v_isSharedCheck_3529_ == 0)
{
v___x_3523_ = v___y_3519_;
v_isShared_3524_ = v_isSharedCheck_3529_;
goto v_resetjp_3522_;
}
else
{
lean_inc(v_a_3521_);
lean_dec(v___y_3519_);
v___x_3523_ = lean_box(0);
v_isShared_3524_ = v_isSharedCheck_3529_;
goto v_resetjp_3522_;
}
v_resetjp_3522_:
{
lean_object* v___x_3526_; 
if (v_isShared_3524_ == 0)
{
v___x_3526_ = v___x_3523_;
goto v_reusejp_3525_;
}
else
{
lean_object* v_reuseFailAlloc_3528_; 
v_reuseFailAlloc_3528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3528_, 0, v_a_3521_);
v___x_3526_ = v_reuseFailAlloc_3528_;
goto v_reusejp_3525_;
}
v_reusejp_3525_:
{
uint8_t v_tag_3527_; 
v_tag_3527_ = 0;
struct lean_results_1 _res = {v___x_3526_, v_tag_3527_};
return _res;
}
}
}
else
{
lean_object* v_a_3530_; 
v_a_3530_ = lean_ctor_get(v___y_3519_, 0);
lean_inc(v_a_3530_);
lean_dec_ref_known(v___y_3519_, 1);
if (lean_obj_tag(v_a_3530_) == 0)
{
lean_object* v_a_3531_; 
v_a_3531_ = lean_ctor_get(v_a_3530_, 0);
lean_inc(v_a_3531_);
lean_dec_ref_known(v_a_3530_, 1);
v_b_3514_ = v_a_3531_;
goto v___jp_3513_;
}
else
{
lean_object* v_a_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; size_t v_sz_3535_; size_t v___x_3536_; lean_object* v___y_3537_; uint8_t v___y_3538_; 
v_a_3532_ = lean_ctor_get(v_a_3530_, 0);
lean_inc(v_a_3532_);
lean_dec_ref_known(v_a_3530_, 1);
v___x_3533_ = lean_box(0);
v___x_3534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3534_, 0, v___x_3533_);
lean_ctor_set(v___x_3534_, 1, v_a_3532_);
v_sz_3535_ = lean_array_size(v_tail_3518_);
v___x_3536_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12(v_id_3501_, v_danglingDot_3502_, v_tail_3518_, v_sz_3535_, v___x_3536_, v___x_3534_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_);
v___y_3537_ = _res.v0;
v___y_3538_ = _res.v1;
}
if (v___y_3538_ == 0)
{
if (lean_obj_tag(v___y_3537_) == 0)
{
lean_object* v_a_3539_; lean_object* v___x_3541_; uint8_t v_isShared_3542_; uint8_t v_isSharedCheck_3547_; 
v_a_3539_ = lean_ctor_get(v___y_3537_, 0);
v_isSharedCheck_3547_ = !lean_is_exclusive(v___y_3537_);
if (v_isSharedCheck_3547_ == 0)
{
v___x_3541_ = v___y_3537_;
v_isShared_3542_ = v_isSharedCheck_3547_;
goto v_resetjp_3540_;
}
else
{
lean_inc(v_a_3539_);
lean_dec(v___y_3537_);
v___x_3541_ = lean_box(0);
v_isShared_3542_ = v_isSharedCheck_3547_;
goto v_resetjp_3540_;
}
v_resetjp_3540_:
{
lean_object* v___x_3544_; 
if (v_isShared_3542_ == 0)
{
v___x_3544_ = v___x_3541_;
goto v_reusejp_3543_;
}
else
{
lean_object* v_reuseFailAlloc_3546_; 
v_reuseFailAlloc_3546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3546_, 0, v_a_3539_);
v___x_3544_ = v_reuseFailAlloc_3546_;
goto v_reusejp_3543_;
}
v_reusejp_3543_:
{
uint8_t v_tag_3545_; 
v_tag_3545_ = 0;
struct lean_results_1 _res = {v___x_3544_, v_tag_3545_};
return _res;
}
}
}
else
{
lean_object* v_a_3548_; lean_object* v___x_3550_; uint8_t v_isShared_3551_; uint8_t v_isSharedCheck_3559_; 
v_a_3548_ = lean_ctor_get(v___y_3537_, 0);
v_isSharedCheck_3559_ = !lean_is_exclusive(v___y_3537_);
if (v_isSharedCheck_3559_ == 0)
{
v___x_3550_ = v___y_3537_;
v_isShared_3551_ = v_isSharedCheck_3559_;
goto v_resetjp_3549_;
}
else
{
lean_inc(v_a_3548_);
lean_dec(v___y_3537_);
v___x_3550_ = lean_box(0);
v_isShared_3551_ = v_isSharedCheck_3559_;
goto v_resetjp_3549_;
}
v_resetjp_3549_:
{
lean_object* v_fst_3552_; 
v_fst_3552_ = lean_ctor_get(v_a_3548_, 0);
if (!lean_is_scalar(v_fst_3552_))
{
lean_object* v_val_3558_; 
lean_inc_ref(v_fst_3552_);
lean_del_object(v___x_3550_);
lean_dec(v_a_3548_);
v_val_3558_ = lean_ctor_get(v_fst_3552_, 0);
lean_inc(v_val_3558_);
lean_dec_ref_known(v_fst_3552_, 1);
v_b_3514_ = v_val_3558_;
goto v___jp_3513_;
}
else
{
lean_object* v_snd_3553_; lean_object* v___x_3555_; 
v_snd_3553_ = lean_ctor_get(v_a_3548_, 1);
lean_inc(v_snd_3553_);
lean_dec(v_a_3548_);
if (v_isShared_3551_ == 0)
{
lean_ctor_set(v___x_3550_, 0, v_snd_3553_);
v___x_3555_ = v___x_3550_;
goto v_reusejp_3554_;
}
else
{
lean_object* v_reuseFailAlloc_3557_; 
v_reuseFailAlloc_3557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3557_, 0, v_snd_3553_);
v___x_3555_ = v_reuseFailAlloc_3557_;
goto v_reusejp_3554_;
}
v_reusejp_3554_:
{
uint8_t v_tag_3556_; 
v_tag_3556_ = 0;
struct lean_results_1 _res = {v___x_3555_, v_tag_3556_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3560_; 
v_tag_3560_ = 1;
struct lean_results_1 _res = {v___y_3537_, v_tag_3560_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3561_; 
v_tag_3561_ = 1;
struct lean_results_1 _res = {v___y_3519_, v_tag_3561_};
return _res;
}
v___jp_3513_:
{
lean_object* v___x_3515_; uint8_t v_tag_3516_; 
v___x_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3515_, 0, v_b_3514_);
v_tag_3516_ = 0;
struct lean_results_1 _res = {v___x_3515_, v_tag_3516_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6___boxed(lean_object* v_id_3562_, lean_object* v_danglingDot_3563_, lean_object* v_t_3564_, lean_object* v_init_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_){
_start:
{
uint8_t v_danglingDot_boxed_3574_; lean_object* v_res_3575_; 
v_danglingDot_boxed_3574_ = lean_unbox(v_danglingDot_3563_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6(v_id_3562_, v_danglingDot_boxed_3574_, v_t_3564_, v_init_3565_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_, v___y_3570_, v___y_3571_, v___y_3572_);
v_res_3575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3575_, 0, _res.v0);
}
lean_dec(v___y_3572_);
lean_dec_ref(v___y_3571_);
lean_dec(v___y_3570_);
lean_dec_ref(v___y_3569_);
lean_dec_ref(v___y_3568_);
lean_dec(v___y_3567_);
lean_dec_ref(v___y_3566_);
lean_dec_ref(v_t_3564_);
lean_dec(v_id_3562_);
return v_res_3575_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(lean_object* v_as_3576_, size_t v_sz_3577_, size_t v_i_3578_, lean_object* v_b_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_){
_start:
{
uint8_t v___x_3583_; 
v___x_3583_ = lean_usize_dec_lt(v_i_3578_, v_sz_3577_);
if (v___x_3583_ == 0)
{
lean_object* v___x_3584_; uint8_t v_tag_3585_; 
v___x_3584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3584_, 0, v_b_3579_);
v_tag_3585_ = 0;
struct lean_results_1 _res = {v___x_3584_, v_tag_3585_};
return _res;
}
else
{
lean_object* v___x_3586_; lean_object* v_a_3587_; lean_object* v___y_3588_; uint8_t v___y_3589_; 
v___x_3586_ = lean_box(0);
v_a_3587_ = lean_array_uget_borrowed(v_as_3576_, v_i_3578_);
lean_inc(v_a_3587_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg(v_a_3587_, v___y_3580_, v___y_3581_);
v___y_3588_ = _res.v0;
v___y_3589_ = _res.v1;
}
if (v___y_3589_ == 0)
{
if (lean_obj_tag(v___y_3588_) == 0)
{
struct lean_results_1 _res = {v___y_3588_, v___y_3589_};
return _res;
}
else
{
size_t v___x_3590_; size_t v___x_3591_; 
lean_dec_ref_known(v___y_3588_, 1);
v___x_3590_ = ((size_t)1ULL);
v___x_3591_ = lean_usize_add(v_i_3578_, v___x_3590_);
v_i_3578_ = v___x_3591_;
v_b_3579_ = v___x_3586_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_3588_, v___y_3589_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg___boxed(lean_object* v_as_3594_, lean_object* v_sz_3595_, lean_object* v_i_3596_, lean_object* v_b_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_){
_start:
{
size_t v_sz_boxed_3601_; size_t v_i_boxed_3602_; lean_object* v_res_3603_; 
v_sz_boxed_3601_ = lean_unbox_usize(v_sz_3595_);
lean_dec(v_sz_3595_);
v_i_boxed_3602_ = lean_unbox_usize(v_i_3596_);
lean_dec(v_i_3596_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(v_as_3594_, v_sz_boxed_3601_, v_i_boxed_3602_, v_b_3597_, v___y_3598_, v___y_3599_);
v_res_3603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3603_, 0, _res.v0);
}
lean_dec(v___y_3599_);
lean_dec_ref(v___y_3598_);
lean_dec_ref(v_as_3594_);
return v_res_3603_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0(lean_object* v___x_3604_, lean_object* v_ns_3605_, lean_object* v_id_3606_, uint8_t v_danglingDot_3607_, lean_object* v_a_3608_, lean_object* v___x_3609_, lean_object* v_alias_3610_, lean_object* v_declNames_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_){
_start:
{
uint8_t v___x_3623_; 
v___x_3623_ = l_Lean_Name_isPrefixOf(v_ns_3605_, v_alias_3610_);
if (v___x_3623_ == 0)
{
lean_dec(v_declNames_3611_);
lean_dec(v_alias_3610_);
goto v___jp_3620_;
}
else
{
lean_object* v___x_3624_; lean_object* v___x_3625_; uint8_t v___x_3626_; 
v___x_3624_ = lean_box(0);
lean_inc(v_alias_3610_);
v___x_3625_ = l_Lean_Name_replacePrefix(v_alias_3610_, v_ns_3605_, v___x_3624_);
v___x_3626_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3606_, v___x_3625_, v_danglingDot_3607_);
lean_dec(v___x_3625_);
if (v___x_3626_ == 0)
{
lean_dec(v_declNames_3611_);
lean_dec(v_alias_3610_);
goto v___jp_3620_;
}
else
{
lean_object* v___y_3627_; uint8_t v___y_3628_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(v_a_3608_, v___x_3609_, v_alias_3610_, v_declNames_3611_, v___y_3612_, v___y_3613_, v___y_3615_, v___y_3616_, v___y_3617_, v___y_3618_);
v___y_3627_ = _res.v0;
v___y_3628_ = _res.v1;
}
lean_dec(v_alias_3610_);
struct lean_results_1 _res = {v___y_3627_, v___y_3628_};
return _res;
}
}
v___jp_3620_:
{
lean_object* v___x_3621_; uint8_t v_tag_3622_; 
v___x_3621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3621_, 0, v___x_3604_);
v_tag_3622_ = 0;
struct lean_results_1 _res = {v___x_3621_, v_tag_3622_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0___boxed(lean_object* v___x_3629_, lean_object* v_ns_3630_, lean_object* v_id_3631_, lean_object* v_danglingDot_3632_, lean_object* v_a_3633_, lean_object* v___x_3634_, lean_object* v_alias_3635_, lean_object* v_declNames_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_){
_start:
{
uint8_t v_danglingDot_boxed_3645_; lean_object* v_res_3646_; 
v_danglingDot_boxed_3645_ = lean_unbox(v_danglingDot_3632_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0(v___x_3629_, v_ns_3630_, v_id_3631_, v_danglingDot_boxed_3645_, v_a_3633_, v___x_3634_, v_alias_3635_, v_declNames_3636_, v___y_3637_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
v_res_3646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3646_, 0, _res.v0);
}
lean_dec(v___y_3643_);
lean_dec_ref(v___y_3642_);
lean_dec(v___y_3641_);
lean_dec_ref(v___y_3640_);
lean_dec_ref(v___y_3639_);
lean_dec(v___y_3638_);
lean_dec_ref(v___y_3637_);
lean_dec_ref(v___x_3634_);
lean_dec_ref(v_a_3633_);
lean_dec(v_id_3631_);
lean_dec(v_ns_3630_);
return v_res_3646_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(lean_object* v_id_3647_, uint8_t v_danglingDot_3648_, lean_object* v_a_3649_, lean_object* v___x_3650_, lean_object* v_as_x27_3651_, lean_object* v_b_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_){
_start:
{
lean_object* v_a_3662_; 
if (!lean_is_scalar(v_as_x27_3651_))
{
lean_object* v_head_3667_; lean_object* v_tail_3668_; lean_object* v___x_3669_; 
v_head_3667_ = lean_ctor_get(v_as_x27_3651_, 0);
v_tail_3668_ = lean_ctor_get(v_as_x27_3651_, 1);
v___x_3669_ = lean_box(0);
if (lean_obj_tag(v_head_3667_) == 0)
{
lean_object* v_ns_3670_; lean_object* v___x_3671_; lean_object* v___f_3672_; lean_object* v___x_3673_; lean_object* v___y_3674_; uint8_t v___y_3675_; 
v_ns_3670_ = lean_ctor_get(v_head_3667_, 0);
v___x_3671_ = lean_box(v_danglingDot_3648_);
lean_inc_ref(v___x_3650_);
lean_inc_ref(v_a_3649_);
lean_inc(v_id_3647_);
lean_inc(v_ns_3670_);
v___f_3672_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0___boxed), 16, 6);
lean_closure_set(v___f_3672_, 0, v___x_3669_);
lean_closure_set(v___f_3672_, 1, v_ns_3670_);
lean_closure_set(v___f_3672_, 2, v_id_3647_);
lean_closure_set(v___f_3672_, 3, v___x_3671_);
lean_closure_set(v___f_3672_, 4, v_a_3649_);
lean_closure_set(v___f_3672_, 5, v___x_3650_);
v___x_3673_ = l_Lean_getAliasState(v___x_3650_);
{
struct lean_results_1 _res = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v___x_3673_, v___f_3672_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
if (v___y_3675_ == 0)
{
if (lean_obj_tag(v___y_3674_) == 0)
{
lean_object* v_a_3676_; 
lean_dec_ref(v___x_3650_);
lean_dec_ref(v_a_3649_);
lean_dec(v_id_3647_);
v_a_3676_ = lean_ctor_get(v___y_3674_, 0);
lean_inc(v_a_3676_);
lean_dec_ref_known(v___y_3674_, 1);
v_a_3662_ = v_a_3676_;
goto v___jp_3661_;
}
else
{
lean_dec_ref_known(v___y_3674_, 1);
v_as_x27_3651_ = v_tail_3668_;
v_b_3652_ = v___x_3669_;
goto _start;
}
}
else
{
lean_dec_ref(v___x_3650_);
lean_dec_ref(v_a_3649_);
lean_dec(v_id_3647_);
struct lean_results_1 _res = {v___y_3674_, v___y_3675_};
return _res;
}
}
else
{
lean_object* v_id_3679_; lean_object* v_declName_3680_; uint8_t v___x_3681_; 
v_id_3679_ = lean_ctor_get(v_head_3667_, 0);
v_declName_3680_ = lean_ctor_get(v_head_3667_, 1);
lean_inc(v_declName_3680_);
v___x_3681_ = l_Lean_Server_Completion_allowCompletion(v_a_3649_, v___x_3650_, v_declName_3680_);
if (v___x_3681_ == 0)
{
v_as_x27_3651_ = v_tail_3668_;
v_b_3652_ = v___x_3669_;
goto _start;
}
else
{
uint8_t v___x_3684_; 
v___x_3684_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3647_, v_id_3679_, v_danglingDot_3648_);
if (v___x_3684_ == 0)
{
v_as_x27_3651_ = v_tail_3668_;
v_b_3652_ = v___x_3669_;
goto _start;
}
else
{
lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___y_3690_; uint8_t v___y_3691_; 
v___x_3687_ = l_Lean_Name_getString_x21(v_id_3679_);
v___x_3688_ = lean_box(0);
v___x_3689_ = l_Lean_Name_str___override(v___x_3688_, v___x_3687_);
lean_inc(v_declName_3680_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v___x_3689_, v_declName_3680_, v___y_3653_, v___y_3654_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
v___y_3690_ = _res.v0;
v___y_3691_ = _res.v1;
}
if (v___y_3691_ == 0)
{
lean_dec(v___y_3690_);
v_as_x27_3651_ = v_tail_3668_;
v_b_3652_ = v___x_3669_;
goto _start;
}
else
{
lean_dec_ref(v___x_3650_);
lean_dec_ref(v_a_3649_);
lean_dec(v_id_3647_);
struct lean_results_1 _res = {v___y_3690_, v___y_3691_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3665_; uint8_t v_tag_3666_; 
lean_dec_ref(v___x_3650_);
lean_dec_ref(v_a_3649_);
lean_dec(v_id_3647_);
v___x_3665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3665_, 0, v_b_3652_);
v_tag_3666_ = 0;
struct lean_results_1 _res = {v___x_3665_, v_tag_3666_};
return _res;
}
v___jp_3661_:
{
lean_object* v___x_3663_; uint8_t v_tag_3664_; 
v___x_3663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3663_, 0, v_a_3662_);
v_tag_3664_ = 0;
struct lean_results_1 _res = {v___x_3663_, v_tag_3664_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg___boxed(lean_object* v_id_3694_, lean_object* v_danglingDot_3695_, lean_object* v_a_3696_, lean_object* v___x_3697_, lean_object* v_as_x27_3698_, lean_object* v_b_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_){
_start:
{
uint8_t v_danglingDot_boxed_3708_; lean_object* v_res_3709_; 
v_danglingDot_boxed_3708_ = lean_unbox(v_danglingDot_3695_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_3694_, v_danglingDot_boxed_3708_, v_a_3696_, v___x_3697_, v_as_x27_3698_, v_b_3699_, v___y_3700_, v___y_3701_, v___y_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_);
v_res_3709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3709_, 0, _res.v0);
}
lean_dec(v___y_3706_);
lean_dec_ref(v___y_3705_);
lean_dec(v___y_3704_);
lean_dec_ref(v___y_3703_);
lean_dec_ref(v___y_3702_);
lean_dec(v___y_3701_);
lean_dec_ref(v___y_3700_);
lean_dec(v_as_x27_3698_);
return v_res_3709_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(lean_object* v_id_3710_, uint8_t v_danglingDot_3711_, lean_object* v_a_3712_, lean_object* v___x_3713_, lean_object* v_as_3714_, lean_object* v_as_x27_3715_, lean_object* v_b_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_){
_start:
{
lean_object* v_a_3726_; 
if (!lean_is_scalar(v_as_x27_3715_))
{
lean_object* v_head_3731_; lean_object* v_tail_3732_; lean_object* v___x_3733_; 
v_head_3731_ = lean_ctor_get(v_as_x27_3715_, 0);
v_tail_3732_ = lean_ctor_get(v_as_x27_3715_, 1);
v___x_3733_ = lean_box(0);
if (lean_obj_tag(v_head_3731_) == 0)
{
lean_object* v_ns_3734_; lean_object* v___x_3735_; lean_object* v___f_3736_; lean_object* v___x_3737_; lean_object* v___y_3738_; uint8_t v___y_3739_; 
v_ns_3734_ = lean_ctor_get(v_head_3731_, 0);
v___x_3735_ = lean_box(v_danglingDot_3711_);
lean_inc_ref(v___x_3713_);
lean_inc_ref(v_a_3712_);
lean_inc(v_id_3710_);
lean_inc(v_ns_3734_);
v___f_3736_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___lam__0___boxed), 16, 6);
lean_closure_set(v___f_3736_, 0, v___x_3733_);
lean_closure_set(v___f_3736_, 1, v_ns_3734_);
lean_closure_set(v___f_3736_, 2, v_id_3710_);
lean_closure_set(v___f_3736_, 3, v___x_3735_);
lean_closure_set(v___f_3736_, 4, v_a_3712_);
lean_closure_set(v___f_3736_, 5, v___x_3713_);
v___x_3737_ = l_Lean_getAliasState(v___x_3713_);
{
struct lean_results_1 _res = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v___x_3737_, v___f_3736_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
v___y_3738_ = _res.v0;
v___y_3739_ = _res.v1;
}
if (v___y_3739_ == 0)
{
if (lean_obj_tag(v___y_3738_) == 0)
{
lean_object* v_a_3740_; 
lean_dec_ref(v___x_3713_);
lean_dec_ref(v_a_3712_);
lean_dec(v_id_3710_);
v_a_3740_ = lean_ctor_get(v___y_3738_, 0);
lean_inc(v_a_3740_);
lean_dec_ref_known(v___y_3738_, 1);
v_a_3726_ = v_a_3740_;
goto v___jp_3725_;
}
else
{
lean_dec_ref_known(v___y_3738_, 1);
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_3710_, v_danglingDot_3711_, v_a_3712_, v___x_3713_, v_tail_3732_, v___x_3733_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
}
}
else
{
lean_dec_ref(v___x_3713_);
lean_dec_ref(v_a_3712_);
lean_dec(v_id_3710_);
struct lean_results_1 _res = {v___y_3738_, v___y_3739_};
return _res;
}
}
else
{
lean_object* v_id_3743_; lean_object* v_declName_3744_; uint8_t v___x_3745_; 
v_id_3743_ = lean_ctor_get(v_head_3731_, 0);
v_declName_3744_ = lean_ctor_get(v_head_3731_, 1);
lean_inc(v_declName_3744_);
v___x_3745_ = l_Lean_Server_Completion_allowCompletion(v_a_3712_, v___x_3713_, v_declName_3744_);
if (v___x_3745_ == 0)
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_3710_, v_danglingDot_3711_, v_a_3712_, v___x_3713_, v_tail_3732_, v___x_3733_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
}
else
{
uint8_t v___x_3748_; 
v___x_3748_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchAtomic(v_id_3710_, v_id_3743_, v_danglingDot_3711_);
if (v___x_3748_ == 0)
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_3710_, v_danglingDot_3711_, v_a_3712_, v___x_3713_, v_tail_3732_, v___x_3733_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
}
else
{
lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___y_3754_; uint8_t v___y_3755_; 
v___x_3751_ = l_Lean_Name_getString_x21(v_id_3743_);
v___x_3752_ = lean_box(0);
v___x_3753_ = l_Lean_Name_str___override(v___x_3752_, v___x_3751_);
lean_inc(v_declName_3744_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItemForDecl___redArg(v___x_3753_, v_declName_3744_, v___y_3717_, v___y_3718_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
v___y_3754_ = _res.v0;
v___y_3755_ = _res.v1;
}
if (v___y_3755_ == 0)
{
lean_dec(v___y_3754_);
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_3710_, v_danglingDot_3711_, v_a_3712_, v___x_3713_, v_tail_3732_, v___x_3733_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
}
else
{
lean_dec_ref(v___x_3713_);
lean_dec_ref(v_a_3712_);
lean_dec(v_id_3710_);
struct lean_results_1 _res = {v___y_3754_, v___y_3755_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3729_; uint8_t v_tag_3730_; 
lean_dec_ref(v___x_3713_);
lean_dec_ref(v_a_3712_);
lean_dec(v_id_3710_);
v___x_3729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3729_, 0, v_b_3716_);
v_tag_3730_ = 0;
struct lean_results_1 _res = {v___x_3729_, v_tag_3730_};
return _res;
}
v___jp_3725_:
{
lean_object* v___x_3727_; uint8_t v_tag_3728_; 
v___x_3727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3727_, 0, v_a_3726_);
v_tag_3728_ = 0;
struct lean_results_1 _res = {v___x_3727_, v_tag_3728_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg___boxed(lean_object* v_id_3758_, lean_object* v_danglingDot_3759_, lean_object* v_a_3760_, lean_object* v___x_3761_, lean_object* v_as_3762_, lean_object* v_as_x27_3763_, lean_object* v_b_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_){
_start:
{
uint8_t v_danglingDot_boxed_3773_; lean_object* v_res_3774_; 
v_danglingDot_boxed_3773_ = lean_unbox(v_danglingDot_3759_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(v_id_3758_, v_danglingDot_boxed_3773_, v_a_3760_, v___x_3761_, v_as_3762_, v_as_x27_3763_, v_b_3764_, v___y_3765_, v___y_3766_, v___y_3767_, v___y_3768_, v___y_3769_, v___y_3770_, v___y_3771_);
v_res_3774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3774_, 0, _res.v0);
}
lean_dec(v___y_3771_);
lean_dec_ref(v___y_3770_);
lean_dec(v___y_3769_);
lean_dec_ref(v___y_3768_);
lean_dec_ref(v___y_3767_);
lean_dec(v___y_3766_);
lean_dec_ref(v___y_3765_);
lean_dec(v_as_x27_3763_);
lean_dec(v_as_3762_);
return v_res_3774_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore(lean_object* v_ctx_3775_, lean_object* v_stx_3776_, lean_object* v_id_3777_, lean_object* v_hoverInfo_3778_, uint8_t v_danglingDot_3779_, lean_object* v_a_3780_, lean_object* v_a_3781_, lean_object* v_a_3782_, lean_object* v_a_3783_, lean_object* v_a_3784_, lean_object* v_a_3785_, lean_object* v_a_3786_){
_start:
{
lean_object* v___y_3789_; lean_object* v___y_3790_; lean_object* v___y_3791_; uint8_t v___y_3792_; lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3795_; lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v_id_3837_; uint8_t v_danglingDot_3838_; lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v_id_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; uint8_t v___x_3868_; 
v___x_3868_ = l_Lean_Name_hasMacroScopes(v_id_3777_);
if (v___x_3868_ == 0)
{
v_id_3857_ = v_id_3777_;
v___y_3858_ = v_a_3780_;
v___y_3859_ = v_a_3781_;
v___y_3860_ = v_a_3782_;
v___y_3861_ = v_a_3783_;
v___y_3862_ = v_a_3784_;
v___y_3863_ = v_a_3785_;
v___y_3864_ = v_a_3786_;
goto v___jp_3856_;
}
else
{
lean_object* v___x_3869_; 
v___x_3869_ = l_Lean_Syntax_getHeadInfo(v_stx_3776_);
if (lean_obj_tag(v___x_3869_) == 0)
{
lean_object* v_id_3870_; 
lean_dec_ref_known(v___x_3869_, 4);
v_id_3870_ = l_Lean_Name_eraseMacroScopes(v_id_3777_);
lean_dec(v_id_3777_);
v_id_3857_ = v_id_3870_;
v___y_3858_ = v_a_3780_;
v___y_3859_ = v_a_3781_;
v___y_3860_ = v_a_3782_;
v___y_3861_ = v_a_3783_;
v___y_3862_ = v_a_3784_;
v___y_3863_ = v_a_3785_;
v___y_3864_ = v_a_3786_;
goto v___jp_3856_;
}
else
{
lean_object* v___x_3871_; uint8_t v_tag_3872_; 
lean_dec(v___x_3869_);
lean_dec(v_hoverInfo_3778_);
lean_dec(v_id_3777_);
lean_dec_ref(v_ctx_3775_);
v___x_3871_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_3872_ = 0;
struct lean_results_1 _res = {v___x_3871_, v_tag_3872_};
return _res;
}
}
v___jp_3788_:
{
lean_object* v___x_3800_; lean_object* v_env_3801_; lean_object* v___y_3802_; uint8_t v___y_3803_; 
v___x_3800_ = lean_st_ref_get(v___y_3795_);
v_env_3801_ = lean_ctor_get(v___x_3800_, 0);
lean_inc_ref(v_env_3801_);
lean_dec(v___x_3800_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(v___y_3794_, v___y_3799_, v___y_3797_, v___y_3793_, v___y_3798_, v___y_3791_, v___y_3796_, v___y_3795_);
v___y_3802_ = _res.v0;
v___y_3803_ = _res.v1;
}
if (v___y_3803_ == 0)
{
if (lean_obj_tag(v___y_3802_) == 0)
{
lean_dec_ref(v_env_3801_);
lean_dec_ref(v___y_3790_);
lean_dec(v___y_3789_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3802_, v___y_3803_};
return _res;
}
else
{
lean_object* v___y_3804_; uint8_t v___y_3805_; 
lean_dec_ref_known(v___y_3802_, 1);
{
struct lean_results_1 _res = l_Lean_Server_CancellableT_checkCancelled___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__1___redArg(v___y_3793_);
v___y_3804_ = _res.v0;
v___y_3805_ = _res.v1;
}
if (lean_obj_tag(v___y_3804_) == 0)
{
lean_dec_ref(v_env_3801_);
lean_dec_ref(v___y_3790_);
lean_dec(v___y_3789_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3804_, v___y_3805_};
return _res;
}
else
{
lean_object* v___y_3806_; uint8_t v___y_3807_; 
lean_dec_ref_known(v___y_3804_, 1);
lean_inc_ref(v_env_3801_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_getEligibleHeaderDecls(v_env_3801_, v___y_3798_, v___y_3791_, v___y_3796_, v___y_3795_);
v___y_3806_ = _res.v0;
v___y_3807_ = _res.v1;
}
if (v___y_3807_ == 0)
{
lean_object* v_toCommandContextInfo_3808_; lean_object* v_currNamespace_3809_; lean_object* v_openDecls_3810_; lean_object* v___f_3811_; lean_object* v___f_3812_; lean_object* v___x_3813_; lean_object* v___y_3814_; uint8_t v___y_3815_; 
v_toCommandContextInfo_3808_ = lean_ctor_get(v_ctx_3775_, 0);
v_currNamespace_3809_ = lean_ctor_get(v_toCommandContextInfo_3808_, 5);
v_openDecls_3810_ = lean_ctor_get(v_toCommandContextInfo_3808_, 6);
lean_inc_ref_n(v_env_3801_, 2);
lean_inc(v___y_3806_);
v___f_3811_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__2___boxed), 12, 2);
lean_closure_set(v___f_3811_, 0, v___y_3806_);
lean_closure_set(v___f_3811_, 1, v_env_3801_);
lean_inc(v_currNamespace_3809_);
v___f_3812_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__3___boxed), 13, 3);
lean_closure_set(v___f_3812_, 0, v___y_3790_);
lean_closure_set(v___f_3812_, 1, v___f_3811_);
lean_closure_set(v___f_3812_, 2, v_currNamespace_3809_);
v___x_3813_ = lean_box(0);
lean_inc(v___y_3789_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(v___y_3789_, v___y_3792_, v___y_3806_, v_env_3801_, v_openDecls_3810_, v_openDecls_3810_, v___x_3813_, v___y_3799_, v___y_3797_, v___y_3793_, v___y_3798_, v___y_3791_, v___y_3796_, v___y_3795_);
v___y_3814_ = _res.v0;
v___y_3815_ = _res.v1;
}
if (v___y_3815_ == 0)
{
if (lean_obj_tag(v___y_3814_) == 0)
{
lean_dec_ref(v___f_3812_);
lean_dec_ref(v_env_3801_);
lean_dec(v___y_3789_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3814_, v___y_3815_};
return _res;
}
else
{
lean_object* v___x_3816_; lean_object* v___y_3817_; uint8_t v___y_3818_; 
lean_dec_ref_known(v___y_3814_, 1);
v___x_3816_ = l_Lean_getAliasState(v_env_3801_);
{
struct lean_results_1 _res = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v___x_3816_, v___f_3812_, v___y_3799_, v___y_3797_, v___y_3793_, v___y_3798_, v___y_3791_, v___y_3796_, v___y_3795_);
v___y_3817_ = _res.v0;
v___y_3818_ = _res.v1;
}
if (v___y_3818_ == 0)
{
if (lean_obj_tag(v___y_3817_) == 0)
{
lean_dec_ref(v_env_3801_);
lean_dec(v___y_3789_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3817_, v___y_3818_};
return _res;
}
else
{
lean_dec_ref_known(v___y_3817_, 1);
if (v___y_3792_ == 0)
{
if (lean_obj_tag(v___y_3789_) == 1)
{
lean_object* v_pre_3819_; 
v_pre_3819_ = lean_ctor_get(v___y_3789_, 0);
if (lean_obj_tag(v_pre_3819_) == 0)
{
lean_object* v_str_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; size_t v_sz_3823_; size_t v___x_3824_; lean_object* v___y_3825_; uint8_t v___y_3826_; 
v_str_3820_ = lean_ctor_get(v___y_3789_, 1);
v___x_3821_ = l_Lean_Parser_getTokenTable(v_env_3801_);
lean_dec_ref(v_env_3801_);
v___x_3822_ = l_Lean_Data_Trie_findPrefix___redArg(v___x_3821_, v_str_3820_);
lean_dec_ref(v___x_3821_);
v_sz_3823_ = lean_array_size(v___x_3822_);
v___x_3824_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(v___x_3822_, v_sz_3823_, v___x_3824_, v___x_3813_, v___y_3799_, v___y_3797_);
v___y_3825_ = _res.v0;
v___y_3826_ = _res.v1;
}
lean_dec_ref(v___x_3822_);
if (v___y_3826_ == 0)
{
if (lean_obj_tag(v___y_3825_) == 0)
{
lean_dec_ref_known(v___y_3789_, 2);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3825_, v___y_3826_};
return _res;
}
else
{
lean_dec_ref_known(v___y_3825_, 1);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_3775_, v___y_3789_, v___y_3792_, v___y_3799_, v___y_3797_, v___y_3793_, v___y_3798_, v___y_3791_, v___y_3796_, v___y_3795_);
}
}
else
{
lean_dec_ref_known(v___y_3789_, 2);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3825_, v___y_3826_};
return _res;
}
}
else
{
lean_dec_ref(v_env_3801_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_3775_, v___y_3789_, v___y_3792_, v___y_3799_, v___y_3797_, v___y_3793_, v___y_3798_, v___y_3791_, v___y_3796_, v___y_3795_);
}
}
else
{
lean_dec_ref(v_env_3801_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_3775_, v___y_3789_, v___y_3792_, v___y_3799_, v___y_3797_, v___y_3793_, v___y_3798_, v___y_3791_, v___y_3796_, v___y_3795_);
}
}
else
{
lean_dec_ref(v_env_3801_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_completeNamespaces(v_ctx_3775_, v___y_3789_, v___y_3792_, v___y_3799_, v___y_3797_, v___y_3793_, v___y_3798_, v___y_3791_, v___y_3796_, v___y_3795_);
}
}
}
else
{
lean_dec_ref(v_env_3801_);
lean_dec(v___y_3789_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3817_, v___y_3818_};
return _res;
}
}
}
else
{
lean_dec_ref(v___f_3812_);
lean_dec_ref(v_env_3801_);
lean_dec(v___y_3789_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3814_, v___y_3815_};
return _res;
}
}
else
{
uint8_t v_tag_3835_; 
lean_dec_ref(v_env_3801_);
lean_dec_ref(v___y_3790_);
lean_dec(v___y_3789_);
lean_dec_ref(v_ctx_3775_);
v_tag_3835_ = 1;
struct lean_results_1 _res = {v___y_3806_, v_tag_3835_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_3801_);
lean_dec_ref(v___y_3790_);
lean_dec(v___y_3789_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3802_, v___y_3803_};
return _res;
}
}
v___jp_3836_:
{
lean_object* v___x_3846_; lean_object* v___f_3847_; lean_object* v___x_3848_; lean_object* v___f_3849_; uint8_t v___x_3850_; 
v___x_3846_ = lean_box(v_danglingDot_3838_);
lean_inc_n(v_id_3837_, 2);
lean_inc_ref(v_ctx_3775_);
v___f_3847_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__0___boxed), 13, 3);
lean_closure_set(v___f_3847_, 0, v_ctx_3775_);
lean_closure_set(v___f_3847_, 1, v_id_3837_);
lean_closure_set(v___f_3847_, 2, v___x_3846_);
v___x_3848_ = lean_box(v_danglingDot_3838_);
v___f_3849_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3849_, 0, v_id_3837_);
lean_closure_set(v___f_3849_, 1, v___x_3848_);
v___x_3850_ = l_Lean_Name_isAtomic(v_id_3837_);
if (v___x_3850_ == 0)
{
v___y_3789_ = v_id_3837_;
v___y_3790_ = v___f_3849_;
v___y_3791_ = v___y_3843_;
v___y_3792_ = v_danglingDot_3838_;
v___y_3793_ = v___y_3841_;
v___y_3794_ = v___f_3847_;
v___y_3795_ = v___y_3845_;
v___y_3796_ = v___y_3844_;
v___y_3797_ = v___y_3840_;
v___y_3798_ = v___y_3842_;
v___y_3799_ = v___y_3839_;
goto v___jp_3788_;
}
else
{
lean_object* v_lctx_3851_; lean_object* v_decls_3852_; lean_object* v___x_3853_; lean_object* v___y_3854_; uint8_t v___y_3855_; 
v_lctx_3851_ = lean_ctor_get(v___y_3842_, 2);
v_decls_3852_ = lean_ctor_get(v_lctx_3851_, 1);
v___x_3853_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6(v_id_3837_, v_danglingDot_3838_, v_decls_3852_, v___x_3853_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_);
v___y_3854_ = _res.v0;
v___y_3855_ = _res.v1;
}
if (v___y_3855_ == 0)
{
if (lean_obj_tag(v___y_3854_) == 0)
{
lean_dec_ref(v___f_3849_);
lean_dec_ref(v___f_3847_);
lean_dec(v_id_3837_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3854_, v___y_3855_};
return _res;
}
else
{
lean_dec_ref_known(v___y_3854_, 1);
v___y_3789_ = v_id_3837_;
v___y_3790_ = v___f_3849_;
v___y_3791_ = v___y_3843_;
v___y_3792_ = v_danglingDot_3838_;
v___y_3793_ = v___y_3841_;
v___y_3794_ = v___f_3847_;
v___y_3795_ = v___y_3845_;
v___y_3796_ = v___y_3844_;
v___y_3797_ = v___y_3840_;
v___y_3798_ = v___y_3842_;
v___y_3799_ = v___y_3839_;
goto v___jp_3788_;
}
}
else
{
lean_dec_ref(v___f_3849_);
lean_dec_ref(v___f_3847_);
lean_dec(v_id_3837_);
lean_dec_ref(v_ctx_3775_);
struct lean_results_1 _res = {v___y_3854_, v___y_3855_};
return _res;
}
}
}
v___jp_3856_:
{
if (lean_obj_tag(v_hoverInfo_3778_) == 1)
{
lean_object* v_delta_3865_; lean_object* v_id_3866_; uint8_t v_danglingDot_3867_; 
v_delta_3865_ = lean_ctor_get(v_hoverInfo_3778_, 0);
lean_inc(v_delta_3865_);
lean_dec_ref_known(v_hoverInfo_3778_, 1);
v_id_3866_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_truncate(v_id_3857_, v_delta_3865_);
v_danglingDot_3867_ = 0;
v_id_3837_ = v_id_3866_;
v_danglingDot_3838_ = v_danglingDot_3867_;
v___y_3839_ = v___y_3858_;
v___y_3840_ = v___y_3859_;
v___y_3841_ = v___y_3860_;
v___y_3842_ = v___y_3861_;
v___y_3843_ = v___y_3862_;
v___y_3844_ = v___y_3863_;
v___y_3845_ = v___y_3864_;
goto v___jp_3836_;
}
else
{
lean_dec(v_hoverInfo_3778_);
v_id_3837_ = v_id_3857_;
v_danglingDot_3838_ = v_danglingDot_3779_;
v___y_3839_ = v___y_3858_;
v___y_3840_ = v___y_3859_;
v___y_3841_ = v___y_3860_;
v___y_3842_ = v___y_3861_;
v___y_3843_ = v___y_3862_;
v___y_3844_ = v___y_3863_;
v___y_3845_ = v___y_3864_;
goto v___jp_3836_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___boxed(lean_object* v_ctx_3873_, lean_object* v_stx_3874_, lean_object* v_id_3875_, lean_object* v_hoverInfo_3876_, lean_object* v_danglingDot_3877_, lean_object* v_a_3878_, lean_object* v_a_3879_, lean_object* v_a_3880_, lean_object* v_a_3881_, lean_object* v_a_3882_, lean_object* v_a_3883_, lean_object* v_a_3884_, lean_object* v_a_3885_){
_start:
{
uint8_t v_danglingDot_boxed_3886_; lean_object* v_res_3887_; 
v_danglingDot_boxed_3886_ = lean_unbox(v_danglingDot_3877_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore(v_ctx_3873_, v_stx_3874_, v_id_3875_, v_hoverInfo_3876_, v_danglingDot_boxed_3886_, v_a_3878_, v_a_3879_, v_a_3880_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_);
v_res_3887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3887_, 0, _res.v0);
}
lean_dec(v_a_3884_);
lean_dec_ref(v_a_3883_);
lean_dec(v_a_3882_);
lean_dec_ref(v_a_3881_);
lean_dec_ref(v_a_3880_);
lean_dec(v_a_3879_);
lean_dec_ref(v_a_3878_);
lean_dec(v_stx_3874_);
return v_res_3887_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2(lean_object* v_a_3888_, lean_object* v___x_3889_, lean_object* v_alias_3890_, lean_object* v_as_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_){
_start:
{
return l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___redArg(v_a_3888_, v___x_3889_, v_alias_3890_, v_as_3891_, v___y_3892_, v___y_3893_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_);
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2___boxed(lean_object* v_a_3902_, lean_object* v___x_3903_, lean_object* v_alias_3904_, lean_object* v_as_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_){
_start:
{
lean_object* v_res_3914_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__2(v_a_3902_, v___x_3903_, v_alias_3904_, v_as_3905_, v___y_3906_, v___y_3907_, v___y_3908_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_);
v_res_3914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3914_, 0, _res.v0);
}
lean_dec(v___y_3912_);
lean_dec_ref(v___y_3911_);
lean_dec(v___y_3910_);
lean_dec_ref(v___y_3909_);
lean_dec_ref(v___y_3908_);
lean_dec(v___y_3907_);
lean_dec_ref(v___y_3906_);
lean_dec(v_alias_3904_);
lean_dec_ref(v___x_3903_);
lean_dec_ref(v_a_3902_);
return v_res_3914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3(lean_object* v_00_u03b2_3915_, lean_object* v_s_3916_, lean_object* v_f_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_){
_start:
{
return l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___redArg(v_s_3916_, v_f_3917_, v___y_3918_, v___y_3919_, v___y_3920_, v___y_3921_, v___y_3922_, v___y_3923_, v___y_3924_);
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3___boxed(lean_object* v_00_u03b2_3928_, lean_object* v_s_3929_, lean_object* v_f_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_){
_start:
{
lean_object* v_res_3939_; 
{
struct lean_results_1 _res = l_Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3(v_00_u03b2_3928_, v_s_3929_, v_f_3930_, v___y_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
v_res_3939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3939_, 0, _res.v0);
}
lean_dec(v___y_3937_);
lean_dec_ref(v___y_3936_);
lean_dec(v___y_3935_);
lean_dec_ref(v___y_3934_);
lean_dec_ref(v___y_3933_);
lean_dec(v___y_3932_);
lean_dec_ref(v___y_3931_);
return v_res_3939_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4(lean_object* v_id_3940_, uint8_t v_danglingDot_3941_, lean_object* v_a_3942_, lean_object* v___x_3943_, lean_object* v_as_3944_, lean_object* v_as_x27_3945_, lean_object* v_b_3946_, lean_object* v_a_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___redArg(v_id_3940_, v_danglingDot_3941_, v_a_3942_, v___x_3943_, v_as_3944_, v_as_x27_3945_, v_b_3946_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4___boxed(lean_object* v_id_3958_, lean_object* v_danglingDot_3959_, lean_object* v_a_3960_, lean_object* v___x_3961_, lean_object* v_as_3962_, lean_object* v_as_x27_3963_, lean_object* v_b_3964_, lean_object* v_a_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_){
_start:
{
uint8_t v_danglingDot_boxed_3974_; lean_object* v_res_3975_; 
v_danglingDot_boxed_3974_ = lean_unbox(v_danglingDot_3959_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4(v_id_3958_, v_danglingDot_boxed_3974_, v_a_3960_, v___x_3961_, v_as_3962_, v_as_x27_3963_, v_b_3964_, v_a_3965_, v___y_3966_, v___y_3967_, v___y_3968_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_);
v_res_3975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3975_, 0, _res.v0);
}
lean_dec(v___y_3972_);
lean_dec_ref(v___y_3971_);
lean_dec(v___y_3970_);
lean_dec_ref(v___y_3969_);
lean_dec_ref(v___y_3968_);
lean_dec(v___y_3967_);
lean_dec_ref(v___y_3966_);
lean_dec(v_as_x27_3963_);
lean_dec(v_as_3962_);
return v_res_3975_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5(lean_object* v_as_3976_, size_t v_sz_3977_, size_t v_i_3978_, lean_object* v_b_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___redArg(v_as_3976_, v_sz_3977_, v_i_3978_, v_b_3979_, v___y_3980_, v___y_3981_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5___boxed(lean_object* v_as_3990_, lean_object* v_sz_3991_, lean_object* v_i_3992_, lean_object* v_b_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_){
_start:
{
size_t v_sz_boxed_4002_; size_t v_i_boxed_4003_; lean_object* v_res_4004_; 
v_sz_boxed_4002_ = lean_unbox_usize(v_sz_3991_);
lean_dec(v_sz_3991_);
v_i_boxed_4003_ = lean_unbox_usize(v_i_3992_);
lean_dec(v_i_3992_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__5(v_as_3990_, v_sz_boxed_4002_, v_i_boxed_4003_, v_b_3993_, v___y_3994_, v___y_3995_, v___y_3996_, v___y_3997_, v___y_3998_, v___y_3999_, v___y_4000_);
v_res_4004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4004_, 0, _res.v0);
}
lean_dec(v___y_4000_);
lean_dec_ref(v___y_3999_);
lean_dec(v___y_3998_);
lean_dec_ref(v___y_3997_);
lean_dec_ref(v___y_3996_);
lean_dec(v___y_3995_);
lean_dec_ref(v___y_3994_);
lean_dec_ref(v_as_3990_);
return v_res_4004_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4(lean_object* v_00_u03b2_4005_, lean_object* v_f_4006_, lean_object* v_x_4007_, lean_object* v_x_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_){
_start:
{
return l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___redArg(v_f_4006_, v_x_4007_, v_x_4008_, v___y_4009_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_);
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4___boxed(lean_object* v_00_u03b2_4019_, lean_object* v_f_4020_, lean_object* v_x_4021_, lean_object* v_x_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_){
_start:
{
lean_object* v_res_4031_; 
{
struct lean_results_1 _res = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__4(v_00_u03b2_4019_, v_f_4020_, v_x_4021_, v_x_4022_, v___y_4023_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
v_res_4031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4031_, 0, _res.v0);
}
lean_dec(v___y_4029_);
lean_dec_ref(v___y_4028_);
lean_dec(v___y_4027_);
lean_dec_ref(v___y_4026_);
lean_dec_ref(v___y_4025_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4023_);
return v_res_4031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5(lean_object* v_00_u03b2_4032_, lean_object* v_map_4033_, lean_object* v_f_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_){
_start:
{
return l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___redArg(v_map_4033_, v_f_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5___boxed(lean_object* v_00_u03b2_4045_, lean_object* v_map_4046_, lean_object* v_f_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_){
_start:
{
lean_object* v_res_4056_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5(v_00_u03b2_4045_, v_map_4046_, v_f_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_);
v_res_4056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4056_, 0, _res.v0);
}
lean_dec(v___y_4054_);
lean_dec_ref(v___y_4053_);
lean_dec(v___y_4052_);
lean_dec_ref(v___y_4051_);
lean_dec_ref(v___y_4050_);
lean_dec(v___y_4049_);
lean_dec_ref(v___y_4048_);
return v_res_4056_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6(lean_object* v_00_u03b2_4057_, lean_object* v_f_4058_, lean_object* v_as_4059_, size_t v_i_4060_, size_t v_stop_4061_, lean_object* v_b_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_, lean_object* v___y_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___redArg(v_f_4058_, v_as_4059_, v_i_4060_, v_stop_4061_, v_b_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6___boxed(lean_object* v_00_u03b2_4073_, lean_object* v_f_4074_, lean_object* v_as_4075_, lean_object* v_i_4076_, lean_object* v_stop_4077_, lean_object* v_b_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_){
_start:
{
size_t v_i_boxed_4087_; size_t v_stop_boxed_4088_; lean_object* v_res_4089_; 
v_i_boxed_4087_ = lean_unbox_usize(v_i_4076_);
lean_dec(v_i_4076_);
v_stop_boxed_4088_ = lean_unbox_usize(v_stop_4077_);
lean_dec(v_stop_4077_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__6(v_00_u03b2_4073_, v_f_4074_, v_as_4075_, v_i_boxed_4087_, v_stop_boxed_4088_, v_b_4078_, v___y_4079_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_);
v_res_4089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4089_, 0, _res.v0);
}
lean_dec(v___y_4085_);
lean_dec_ref(v___y_4084_);
lean_dec(v___y_4083_);
lean_dec_ref(v___y_4082_);
lean_dec_ref(v___y_4081_);
lean_dec(v___y_4080_);
lean_dec_ref(v___y_4079_);
lean_dec_ref(v_as_4075_);
return v_res_4089_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8(lean_object* v_id_4090_, uint8_t v_danglingDot_4091_, lean_object* v_a_4092_, lean_object* v___x_4093_, lean_object* v_as_4094_, lean_object* v_as_x27_4095_, lean_object* v_b_4096_, lean_object* v_a_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_){
_start:
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___redArg(v_id_4090_, v_danglingDot_4091_, v_a_4092_, v___x_4093_, v_as_x27_4095_, v_b_4096_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_, v___y_4103_, v___y_4104_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8___boxed(lean_object* v_id_4108_, lean_object* v_danglingDot_4109_, lean_object* v_a_4110_, lean_object* v___x_4111_, lean_object* v_as_4112_, lean_object* v_as_x27_4113_, lean_object* v_b_4114_, lean_object* v_a_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_){
_start:
{
uint8_t v_danglingDot_boxed_4124_; lean_object* v_res_4125_; 
v_danglingDot_boxed_4124_ = lean_unbox(v_danglingDot_4109_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__4_spec__8(v_id_4108_, v_danglingDot_boxed_4124_, v_a_4110_, v___x_4111_, v_as_4112_, v_as_x27_4113_, v_b_4114_, v_a_4115_, v___y_4116_, v___y_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
v_res_4125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4125_, 0, _res.v0);
}
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec_ref(v___y_4118_);
lean_dec(v___y_4117_);
lean_dec_ref(v___y_4116_);
lean_dec(v_as_x27_4113_);
lean_dec(v_as_4112_);
return v_res_4125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_4126_, lean_object* v_map_4127_, lean_object* v_f_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_){
_start:
{
return l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___redArg(v_map_4127_, v_f_4128_, v___y_4129_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_, v___y_4134_, v___y_4135_, v___y_4136_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_4140_, lean_object* v_map_4141_, lean_object* v_f_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_){
_start:
{
lean_object* v_res_4152_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3(v_00_u03b2_4140_, v_map_4141_, v_f_4142_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_);
v_res_4152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4152_, 0, _res.v0);
}
lean_dec(v___y_4150_);
lean_dec_ref(v___y_4149_);
lean_dec(v___y_4148_);
lean_dec_ref(v___y_4147_);
lean_dec_ref(v___y_4146_);
lean_dec(v___y_4145_);
lean_dec_ref(v___y_4144_);
return v_res_4152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg(lean_object* v_map_4153_, lean_object* v_f_4154_, lean_object* v_init_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_4154_, v_map_4153_, v_init_4155_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg___boxed(lean_object* v_map_4166_, lean_object* v_f_4167_, lean_object* v_init_4168_, lean_object* v___y_4169_, lean_object* v___y_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_){
_start:
{
lean_object* v_res_4177_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___redArg(v_map_4166_, v_f_4167_, v_init_4168_, v___y_4169_, v___y_4170_, v___y_4171_, v___y_4172_, v___y_4173_, v___y_4174_, v___y_4175_);
v_res_4177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4177_, 0, _res.v0);
}
lean_dec(v___y_4175_);
lean_dec_ref(v___y_4174_);
lean_dec(v___y_4173_);
lean_dec_ref(v___y_4172_);
lean_dec_ref(v___y_4171_);
lean_dec(v___y_4170_);
lean_dec_ref(v___y_4169_);
return v_res_4177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9(lean_object* v_00_u03c3_4178_, lean_object* v_00_u03b2_4179_, lean_object* v_map_4180_, lean_object* v_f_4181_, lean_object* v_init_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_4181_, v_map_4180_, v_init_4182_, v___y_4183_, v___y_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9___boxed(lean_object* v_00_u03c3_4193_, lean_object* v_00_u03b2_4194_, lean_object* v_map_4195_, lean_object* v_f_4196_, lean_object* v_init_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_){
_start:
{
lean_object* v_res_4206_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9(v_00_u03c3_4193_, v_00_u03b2_4194_, v_map_4195_, v_f_4196_, v_init_4197_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_);
v_res_4206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4206_, 0, _res.v0);
}
lean_dec(v___y_4204_);
lean_dec_ref(v___y_4203_);
lean_dec(v___y_4202_);
lean_dec_ref(v___y_4201_);
lean_dec_ref(v___y_4200_);
lean_dec(v___y_4199_);
lean_dec_ref(v___y_4198_);
return v_res_4206_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19(lean_object* v_id_4207_, uint8_t v_danglingDot_4208_, lean_object* v_as_4209_, size_t v_sz_4210_, size_t v_i_4211_, lean_object* v_b_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___redArg(v_id_4207_, v_danglingDot_4208_, v_as_4209_, v_sz_4210_, v_i_4211_, v_b_4212_, v___y_4213_, v___y_4214_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19___boxed(lean_object* v_id_4223_, lean_object* v_danglingDot_4224_, lean_object* v_as_4225_, lean_object* v_sz_4226_, lean_object* v_i_4227_, lean_object* v_b_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_){
_start:
{
uint8_t v_danglingDot_boxed_4237_; size_t v_sz_boxed_4238_; size_t v_i_boxed_4239_; lean_object* v_res_4240_; 
v_danglingDot_boxed_4237_ = lean_unbox(v_danglingDot_4224_);
v_sz_boxed_4238_ = lean_unbox_usize(v_sz_4226_);
lean_dec(v_sz_4226_);
v_i_boxed_4239_ = lean_unbox_usize(v_i_4227_);
lean_dec(v_i_4227_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__12_spec__19(v_id_4223_, v_danglingDot_boxed_4237_, v_as_4225_, v_sz_boxed_4238_, v_i_boxed_4239_, v_b_4228_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_, v___y_4235_);
v_res_4240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4240_, 0, _res.v0);
}
lean_dec(v___y_4235_);
lean_dec_ref(v___y_4234_);
lean_dec(v___y_4233_);
lean_dec_ref(v___y_4232_);
lean_dec_ref(v___y_4231_);
lean_dec(v___y_4230_);
lean_dec_ref(v___y_4229_);
lean_dec_ref(v_as_4225_);
lean_dec(v_id_4223_);
return v_res_4240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg(lean_object* v_map_4241_, lean_object* v_f_4242_, lean_object* v_init_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_4242_, v_map_4241_, v_init_4243_, v___y_4244_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg___boxed(lean_object* v_map_4255_, lean_object* v_f_4256_, lean_object* v_init_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_){
_start:
{
lean_object* v_res_4267_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___redArg(v_map_4255_, v_f_4256_, v_init_4257_, v___y_4258_, v___y_4259_, v___y_4260_, v___y_4261_, v___y_4262_, v___y_4263_, v___y_4264_, v___y_4265_);
v_res_4267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4267_, 0, _res.v0);
}
lean_dec(v___y_4265_);
lean_dec_ref(v___y_4264_);
lean_dec(v___y_4263_);
lean_dec_ref(v___y_4262_);
lean_dec_ref(v___y_4261_);
lean_dec(v___y_4260_);
lean_dec_ref(v___y_4259_);
return v_res_4267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9(lean_object* v_00_u03c3_4268_, lean_object* v_00_u03b2_4269_, lean_object* v_map_4270_, lean_object* v_f_4271_, lean_object* v_init_4272_, lean_object* v___y_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_4271_, v_map_4270_, v_init_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9___boxed(lean_object* v_00_u03c3_4284_, lean_object* v_00_u03b2_4285_, lean_object* v_map_4286_, lean_object* v_f_4287_, lean_object* v_init_4288_, lean_object* v___y_4289_, lean_object* v___y_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_){
_start:
{
lean_object* v_res_4298_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9(v_00_u03c3_4284_, v_00_u03b2_4285_, v_map_4286_, v_f_4287_, v_init_4288_, v___y_4289_, v___y_4290_, v___y_4291_, v___y_4292_, v___y_4293_, v___y_4294_, v___y_4295_, v___y_4296_);
v_res_4298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4298_, 0, _res.v0);
}
lean_dec(v___y_4296_);
lean_dec_ref(v___y_4295_);
lean_dec(v___y_4294_);
lean_dec_ref(v___y_4293_);
lean_dec_ref(v___y_4292_);
lean_dec(v___y_4291_);
lean_dec_ref(v___y_4290_);
return v_res_4298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14(lean_object* v_00_u03c3_4299_, lean_object* v_00_u03b1_4300_, lean_object* v_00_u03b2_4301_, lean_object* v_f_4302_, lean_object* v_x_4303_, lean_object* v_x_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___redArg(v_f_4302_, v_x_4303_, v_x_4304_, v___y_4305_, v___y_4306_, v___y_4307_, v___y_4308_, v___y_4309_, v___y_4310_, v___y_4311_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14___boxed(lean_object* v_00_u03c3_4315_, lean_object* v_00_u03b1_4316_, lean_object* v_00_u03b2_4317_, lean_object* v_f_4318_, lean_object* v_x_4319_, lean_object* v_x_4320_, lean_object* v___y_4321_, lean_object* v___y_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_){
_start:
{
lean_object* v_res_4329_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14(v_00_u03c3_4315_, v_00_u03b1_4316_, v_00_u03b2_4317_, v_f_4318_, v_x_4319_, v_x_4320_, v___y_4321_, v___y_4322_, v___y_4323_, v___y_4324_, v___y_4325_, v___y_4326_, v___y_4327_);
v_res_4329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4329_, 0, _res.v0);
}
lean_dec(v___y_4327_);
lean_dec_ref(v___y_4326_);
lean_dec(v___y_4325_);
lean_dec_ref(v___y_4324_);
lean_dec_ref(v___y_4323_);
lean_dec(v___y_4322_);
lean_dec_ref(v___y_4321_);
return v_res_4329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20(lean_object* v_id_4330_, uint8_t v_danglingDot_4331_, lean_object* v_as_4332_, size_t v_sz_4333_, size_t v_i_4334_, lean_object* v_b_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___redArg(v_id_4330_, v_danglingDot_4331_, v_as_4332_, v_sz_4333_, v_i_4334_, v_b_4335_, v___y_4336_, v___y_4337_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20___boxed(lean_object* v_id_4346_, lean_object* v_danglingDot_4347_, lean_object* v_as_4348_, lean_object* v_sz_4349_, lean_object* v_i_4350_, lean_object* v_b_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_){
_start:
{
uint8_t v_danglingDot_boxed_4360_; size_t v_sz_boxed_4361_; size_t v_i_boxed_4362_; lean_object* v_res_4363_; 
v_danglingDot_boxed_4360_ = lean_unbox(v_danglingDot_4347_);
v_sz_boxed_4361_ = lean_unbox_usize(v_sz_4349_);
lean_dec(v_sz_4349_);
v_i_boxed_4362_ = lean_unbox_usize(v_i_4350_);
lean_dec(v_i_4350_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__6_spec__11_spec__17_spec__20(v_id_4346_, v_danglingDot_boxed_4360_, v_as_4348_, v_sz_boxed_4361_, v_i_boxed_4362_, v_b_4351_, v___y_4352_, v___y_4353_, v___y_4354_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_);
v_res_4363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4363_, 0, _res.v0);
}
lean_dec(v___y_4358_);
lean_dec_ref(v___y_4357_);
lean_dec(v___y_4356_);
lean_dec_ref(v___y_4355_);
lean_dec_ref(v___y_4354_);
lean_dec(v___y_4353_);
lean_dec_ref(v___y_4352_);
lean_dec_ref(v_as_4348_);
lean_dec(v_id_4346_);
return v_res_4363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16(lean_object* v_00_u03c3_4364_, lean_object* v_00_u03b1_4365_, lean_object* v_00_u03b2_4366_, lean_object* v_f_4367_, lean_object* v_x_4368_, lean_object* v_x_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___redArg(v_f_4367_, v_x_4368_, v_x_4369_, v___y_4370_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_, v___y_4375_, v___y_4376_, v___y_4377_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16___boxed(lean_object* v_00_u03c3_4381_, lean_object* v_00_u03b1_4382_, lean_object* v_00_u03b2_4383_, lean_object* v_f_4384_, lean_object* v_x_4385_, lean_object* v_x_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_, lean_object* v___y_4392_, lean_object* v___y_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_){
_start:
{
lean_object* v_res_4396_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16(v_00_u03c3_4381_, v_00_u03b1_4382_, v_00_u03b2_4383_, v_f_4384_, v_x_4385_, v_x_4386_, v___y_4387_, v___y_4388_, v___y_4389_, v___y_4390_, v___y_4391_, v___y_4392_, v___y_4393_, v___y_4394_);
v_res_4396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4396_, 0, _res.v0);
}
lean_dec(v___y_4394_);
lean_dec_ref(v___y_4393_);
lean_dec(v___y_4392_);
lean_dec_ref(v___y_4391_);
lean_dec_ref(v___y_4390_);
lean_dec(v___y_4389_);
lean_dec_ref(v___y_4388_);
return v_res_4396_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20(lean_object* v_00_u03b1_4397_, lean_object* v_00_u03b2_4398_, lean_object* v_00_u03c3_4399_, lean_object* v_f_4400_, lean_object* v_as_4401_, size_t v_i_4402_, size_t v_stop_4403_, lean_object* v_b_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___redArg(v_f_4400_, v_as_4401_, v_i_4402_, v_stop_4403_, v_b_4404_, v___y_4405_, v___y_4406_, v___y_4407_, v___y_4408_, v___y_4409_, v___y_4410_, v___y_4411_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20___boxed(lean_object* v_00_u03b1_4415_, lean_object* v_00_u03b2_4416_, lean_object* v_00_u03c3_4417_, lean_object* v_f_4418_, lean_object* v_as_4419_, lean_object* v_i_4420_, lean_object* v_stop_4421_, lean_object* v_b_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_){
_start:
{
size_t v_i_boxed_4431_; size_t v_stop_boxed_4432_; lean_object* v_res_4433_; 
v_i_boxed_4431_ = lean_unbox_usize(v_i_4420_);
lean_dec(v_i_4420_);
v_stop_boxed_4432_ = lean_unbox_usize(v_stop_4421_);
lean_dec(v_stop_4421_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__20(v_00_u03b1_4415_, v_00_u03b2_4416_, v_00_u03c3_4417_, v_f_4418_, v_as_4419_, v_i_boxed_4431_, v_stop_boxed_4432_, v_b_4422_, v___y_4423_, v___y_4424_, v___y_4425_, v___y_4426_, v___y_4427_, v___y_4428_, v___y_4429_);
v_res_4433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4433_, 0, _res.v0);
}
lean_dec(v___y_4429_);
lean_dec_ref(v___y_4428_);
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec_ref(v___y_4425_);
lean_dec(v___y_4424_);
lean_dec_ref(v___y_4423_);
lean_dec_ref(v_as_4419_);
return v_res_4433_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21(lean_object* v_00_u03c3_4434_, lean_object* v_00_u03b1_4435_, lean_object* v_00_u03b2_4436_, lean_object* v_f_4437_, lean_object* v_keys_4438_, lean_object* v_vals_4439_, lean_object* v_heq_4440_, lean_object* v_i_4441_, lean_object* v_acc_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___redArg(v_f_4437_, v_keys_4438_, v_vals_4439_, v_i_4441_, v_acc_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21___boxed(lean_object** _args){
lean_object* v_00_u03c3_4453_ = _args[0];
lean_object* v_00_u03b1_4454_ = _args[1];
lean_object* v_00_u03b2_4455_ = _args[2];
lean_object* v_f_4456_ = _args[3];
lean_object* v_keys_4457_ = _args[4];
lean_object* v_vals_4458_ = _args[5];
lean_object* v_heq_4459_ = _args[6];
lean_object* v_i_4460_ = _args[7];
lean_object* v_acc_4461_ = _args[8];
lean_object* v___y_4462_ = _args[9];
lean_object* v___y_4463_ = _args[10];
lean_object* v___y_4464_ = _args[11];
lean_object* v___y_4465_ = _args[12];
lean_object* v___y_4466_ = _args[13];
lean_object* v___y_4467_ = _args[14];
lean_object* v___y_4468_ = _args[15];
lean_object* v___y_4469_ = _args[16];
_start:
{
lean_object* v_res_4470_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_SMap_forM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__3_spec__5_spec__9_spec__14_spec__21(v_00_u03c3_4453_, v_00_u03b1_4454_, v_00_u03b2_4455_, v_f_4456_, v_keys_4457_, v_vals_4458_, v_heq_4459_, v_i_4460_, v_acc_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_);
v_res_4470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4470_, 0, _res.v0);
}
lean_dec(v___y_4468_);
lean_dec_ref(v___y_4467_);
lean_dec(v___y_4466_);
lean_dec_ref(v___y_4465_);
lean_dec_ref(v___y_4464_);
lean_dec(v___y_4463_);
lean_dec_ref(v___y_4462_);
lean_dec_ref(v_vals_4458_);
lean_dec_ref(v_keys_4457_);
return v_res_4470_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22(lean_object* v_00_u03b1_4471_, lean_object* v_00_u03b2_4472_, lean_object* v_00_u03c3_4473_, lean_object* v_f_4474_, lean_object* v_as_4475_, size_t v_i_4476_, size_t v_stop_4477_, lean_object* v_b_4478_, lean_object* v___y_4479_, lean_object* v___y_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_, lean_object* v___y_4485_, lean_object* v___y_4486_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___redArg(v_f_4474_, v_as_4475_, v_i_4476_, v_stop_4477_, v_b_4478_, v___y_4479_, v___y_4480_, v___y_4481_, v___y_4482_, v___y_4483_, v___y_4484_, v___y_4485_, v___y_4486_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22___boxed(lean_object** _args){
lean_object* v_00_u03b1_4490_ = _args[0];
lean_object* v_00_u03b2_4491_ = _args[1];
lean_object* v_00_u03c3_4492_ = _args[2];
lean_object* v_f_4493_ = _args[3];
lean_object* v_as_4494_ = _args[4];
lean_object* v_i_4495_ = _args[5];
lean_object* v_stop_4496_ = _args[6];
lean_object* v_b_4497_ = _args[7];
lean_object* v___y_4498_ = _args[8];
lean_object* v___y_4499_ = _args[9];
lean_object* v___y_4500_ = _args[10];
lean_object* v___y_4501_ = _args[11];
lean_object* v___y_4502_ = _args[12];
lean_object* v___y_4503_ = _args[13];
lean_object* v___y_4504_ = _args[14];
lean_object* v___y_4505_ = _args[15];
lean_object* v___y_4506_ = _args[16];
_start:
{
size_t v_i_boxed_4507_; size_t v_stop_boxed_4508_; lean_object* v_res_4509_; 
v_i_boxed_4507_ = lean_unbox_usize(v_i_4495_);
lean_dec(v_i_4495_);
v_stop_boxed_4508_ = lean_unbox_usize(v_stop_4496_);
lean_dec(v_stop_4496_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__22(v_00_u03b1_4490_, v_00_u03b2_4491_, v_00_u03c3_4492_, v_f_4493_, v_as_4494_, v_i_boxed_4507_, v_stop_boxed_4508_, v_b_4497_, v___y_4498_, v___y_4499_, v___y_4500_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_, v___y_4505_);
v_res_4509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4509_, 0, _res.v0);
}
lean_dec(v___y_4505_);
lean_dec_ref(v___y_4504_);
lean_dec(v___y_4503_);
lean_dec_ref(v___y_4502_);
lean_dec_ref(v___y_4501_);
lean_dec(v___y_4500_);
lean_dec_ref(v___y_4499_);
lean_dec_ref(v_as_4494_);
return v_res_4509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23(lean_object* v_00_u03c3_4510_, lean_object* v_00_u03b1_4511_, lean_object* v_00_u03b2_4512_, lean_object* v_f_4513_, lean_object* v_keys_4514_, lean_object* v_vals_4515_, lean_object* v_heq_4516_, lean_object* v_i_4517_, lean_object* v_acc_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___redArg(v_f_4513_, v_keys_4514_, v_vals_4515_, v_i_4517_, v_acc_4518_, v___y_4519_, v___y_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23___boxed(lean_object** _args){
lean_object* v_00_u03c3_4530_ = _args[0];
lean_object* v_00_u03b1_4531_ = _args[1];
lean_object* v_00_u03b2_4532_ = _args[2];
lean_object* v_f_4533_ = _args[3];
lean_object* v_keys_4534_ = _args[4];
lean_object* v_vals_4535_ = _args[5];
lean_object* v_heq_4536_ = _args[6];
lean_object* v_i_4537_ = _args[7];
lean_object* v_acc_4538_ = _args[8];
lean_object* v___y_4539_ = _args[9];
lean_object* v___y_4540_ = _args[10];
lean_object* v___y_4541_ = _args[11];
lean_object* v___y_4542_ = _args[12];
lean_object* v___y_4543_ = _args[13];
lean_object* v___y_4544_ = _args[14];
lean_object* v___y_4545_ = _args[15];
lean_object* v___y_4546_ = _args[16];
lean_object* v___y_4547_ = _args[17];
_start:
{
lean_object* v_res_4548_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_Completion_forEligibleDeclsM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0_spec__0_spec__3_spec__9_spec__16_spec__23(v_00_u03c3_4530_, v_00_u03b1_4531_, v_00_u03b2_4532_, v_f_4533_, v_keys_4534_, v_vals_4535_, v_heq_4536_, v_i_4537_, v_acc_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
v_res_4548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4548_, 0, _res.v0);
}
lean_dec(v___y_4546_);
lean_dec_ref(v___y_4545_);
lean_dec(v___y_4544_);
lean_dec_ref(v___y_4543_);
lean_dec_ref(v___y_4542_);
lean_dec(v___y_4541_);
lean_dec_ref(v___y_4540_);
lean_dec_ref(v_vals_4535_);
lean_dec_ref(v_keys_4534_);
return v_res_4548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_idCompletion(lean_object* v_uri_4549_, lean_object* v_pos_4550_, lean_object* v_completionInfoPos_4551_, lean_object* v_ctx_4552_, lean_object* v_lctx_4553_, lean_object* v_stx_4554_, lean_object* v_id_4555_, lean_object* v_hoverInfo_4556_, uint8_t v_danglingDot_4557_, lean_object* v_a_4558_){
_start:
{
lean_object* v___x_4560_; lean_object* v___x_4561_; 
v___x_4560_ = lean_box(v_danglingDot_4557_);
lean_inc_ref(v_ctx_4552_);
v___x_4561_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore___boxed), 13, 5);
lean_closure_set(v___x_4561_, 0, v_ctx_4552_);
lean_closure_set(v___x_4561_, 1, v_stx_4554_);
lean_closure_set(v___x_4561_, 2, v_id_4555_);
lean_closure_set(v___x_4561_, 3, v_hoverInfo_4556_);
lean_closure_set(v___x_4561_, 4, v___x_4560_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_4549_, v_pos_4550_, v_completionInfoPos_4551_, v_ctx_4552_, v_lctx_4553_, v___x_4561_, v_a_4558_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_idCompletion___boxed(lean_object* v_uri_4564_, lean_object* v_pos_4565_, lean_object* v_completionInfoPos_4566_, lean_object* v_ctx_4567_, lean_object* v_lctx_4568_, lean_object* v_stx_4569_, lean_object* v_id_4570_, lean_object* v_hoverInfo_4571_, lean_object* v_danglingDot_4572_, lean_object* v_a_4573_, lean_object* v_a_4574_){
_start:
{
uint8_t v_danglingDot_boxed_4575_; lean_object* v_res_4576_; 
v_danglingDot_boxed_4575_ = lean_unbox(v_danglingDot_4572_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_idCompletion(v_uri_4564_, v_pos_4565_, v_completionInfoPos_4566_, v_ctx_4567_, v_lctx_4568_, v_stx_4569_, v_id_4570_, v_hoverInfo_4571_, v_danglingDot_boxed_4575_, v_a_4573_);
v_res_4576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4576_, 0, _res.v0);
}
lean_dec_ref(v_a_4573_);
return v_res_4576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(lean_object* v_e_4577_, lean_object* v___y_4578_){
_start:
{
uint8_t v___x_4580_; 
v___x_4580_ = l_Lean_Expr_hasMVar(v_e_4577_);
if (v___x_4580_ == 0)
{
lean_object* v___x_4581_; uint8_t v_tag_4582_; 
v___x_4581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4581_, 0, v_e_4577_);
v_tag_4582_ = 0;
struct lean_results_1 _res = {v___x_4581_, v_tag_4582_};
return _res;
}
else
{
lean_object* v___x_4583_; lean_object* v_mctx_4584_; lean_object* v___x_4585_; lean_object* v_fst_4586_; lean_object* v_snd_4587_; lean_object* v___x_4588_; lean_object* v_cache_4589_; lean_object* v_zetaDeltaFVarIds_4590_; lean_object* v_postponed_4591_; lean_object* v_diag_4592_; lean_object* v___x_4594_; uint8_t v_isShared_4595_; uint8_t v_isSharedCheck_4602_; 
v___x_4583_ = lean_st_ref_get(v___y_4578_);
v_mctx_4584_ = lean_ctor_get(v___x_4583_, 0);
lean_inc_ref(v_mctx_4584_);
lean_dec(v___x_4583_);
v___x_4585_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_4577_, v_mctx_4584_);
v_fst_4586_ = lean_ctor_get(v___x_4585_, 0);
lean_inc(v_fst_4586_);
v_snd_4587_ = lean_ctor_get(v___x_4585_, 1);
lean_inc(v_snd_4587_);
lean_dec_ref(v___x_4585_);
v___x_4588_ = lean_st_ref_take(v___y_4578_);
v_cache_4589_ = lean_ctor_get(v___x_4588_, 1);
v_zetaDeltaFVarIds_4590_ = lean_ctor_get(v___x_4588_, 2);
v_postponed_4591_ = lean_ctor_get(v___x_4588_, 3);
v_diag_4592_ = lean_ctor_get(v___x_4588_, 4);
v_isSharedCheck_4602_ = !lean_is_exclusive(v___x_4588_);
if (v_isSharedCheck_4602_ == 0)
{
lean_object* v_unused_4603_; 
v_unused_4603_ = lean_ctor_get(v___x_4588_, 0);
lean_dec(v_unused_4603_);
v___x_4594_ = v___x_4588_;
v_isShared_4595_ = v_isSharedCheck_4602_;
goto v_resetjp_4593_;
}
else
{
lean_inc(v_diag_4592_);
lean_inc(v_postponed_4591_);
lean_inc(v_zetaDeltaFVarIds_4590_);
lean_inc(v_cache_4589_);
lean_dec(v___x_4588_);
v___x_4594_ = lean_box(0);
v_isShared_4595_ = v_isSharedCheck_4602_;
goto v_resetjp_4593_;
}
v_resetjp_4593_:
{
lean_object* v___x_4597_; 
if (v_isShared_4595_ == 0)
{
lean_ctor_set(v___x_4594_, 0, v_snd_4587_);
v___x_4597_ = v___x_4594_;
goto v_reusejp_4596_;
}
else
{
lean_object* v_reuseFailAlloc_4601_; 
v_reuseFailAlloc_4601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4601_, 0, v_snd_4587_);
lean_ctor_set(v_reuseFailAlloc_4601_, 1, v_cache_4589_);
lean_ctor_set(v_reuseFailAlloc_4601_, 2, v_zetaDeltaFVarIds_4590_);
lean_ctor_set(v_reuseFailAlloc_4601_, 3, v_postponed_4591_);
lean_ctor_set(v_reuseFailAlloc_4601_, 4, v_diag_4592_);
v___x_4597_ = v_reuseFailAlloc_4601_;
goto v_reusejp_4596_;
}
v_reusejp_4596_:
{
lean_object* v___x_4598_; lean_object* v___x_4599_; uint8_t v_tag_4600_; 
v___x_4598_ = lean_st_ref_put(v___y_4578_, v___x_4597_);
v___x_4599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4599_, 0, v_fst_4586_);
v_tag_4600_ = 0;
struct lean_results_1 _res = {v___x_4599_, v_tag_4600_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg___boxed(lean_object* v_e_4604_, lean_object* v___y_4605_, lean_object* v___y_4606_){
_start:
{
lean_object* v_res_4607_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(v_e_4604_, v___y_4605_);
v_res_4607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4607_, 0, _res.v0);
}
lean_dec(v___y_4605_);
return v_res_4607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0(lean_object* v_e_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_, lean_object* v___y_4615_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(v_e_4608_, v___y_4613_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___boxed(lean_object* v_e_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_){
_start:
{
lean_object* v_res_4628_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0(v_e_4619_, v___y_4620_, v___y_4621_, v___y_4622_, v___y_4623_, v___y_4624_, v___y_4625_, v___y_4626_);
v_res_4628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4628_, 0, _res.v0);
}
lean_dec(v___y_4626_);
lean_dec_ref(v___y_4625_);
lean_dec(v___y_4624_);
lean_dec_ref(v___y_4623_);
lean_dec_ref(v___y_4622_);
lean_dec(v___y_4621_);
lean_dec_ref(v___y_4620_);
return v_res_4628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotCompletion___lam__0(lean_object* v_a_4629_, lean_object* v_declName_4630_, lean_object* v_decl_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_){
_start:
{
lean_object* v_unnormedTypeName_4640_; uint8_t v___x_4641_; 
v_unnormedTypeName_4640_ = l_Lean_Name_getPrefix(v_declName_4630_);
v___x_4641_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v_unnormedTypeName_4640_, v_a_4629_);
if (v___x_4641_ == 0)
{
lean_object* v___x_4642_; uint8_t v_tag_4643_; 
lean_dec_ref(v_decl_4631_);
lean_dec(v_declName_4630_);
v___x_4642_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4643_ = 0;
struct lean_results_1 _res = {v___x_4642_, v_tag_4643_};
return _res;
}
else
{
lean_object* v___y_4644_; uint8_t v___y_4645_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_4630_, v___y_4638_);
v___y_4644_ = _res.v0;
v___y_4645_ = _res.v1;
}
if (lean_obj_tag(v___y_4644_) == 1)
{
lean_object* v_val_4646_; lean_object* v_info_4647_; lean_object* v_kind_4648_; lean_object* v_tags_4649_; lean_object* v___x_4650_; lean_object* v___y_4651_; uint8_t v___y_4652_; 
v_val_4646_ = lean_ctor_get(v___y_4644_, 0);
lean_inc(v_val_4646_);
lean_dec_ref_known(v___y_4644_, 1);
v_info_4647_ = lean_ctor_get(v_decl_4631_, 0);
lean_inc_ref(v_info_4647_);
v_kind_4648_ = lean_ctor_get(v_decl_4631_, 1);
lean_inc_ref(v_kind_4648_);
v_tags_4649_ = lean_ctor_get(v_decl_4631_, 2);
lean_inc_ref(v_tags_4649_);
lean_dec_ref(v_decl_4631_);
v___x_4650_ = l_Lean_Name_getPrefix(v_val_4646_);
lean_dec(v_val_4646_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotCompletionMethod(v___x_4650_, v_info_4647_, v___y_4635_, v___y_4636_, v___y_4637_, v___y_4638_);
v___y_4651_ = _res.v0;
v___y_4652_ = _res.v1;
}
if (v___y_4652_ == 0)
{
uint8_t v___x_4653_; 
v___x_4653_ = lean_unbox(v___y_4651_);
lean_dec(v___y_4651_);
if (v___x_4653_ == 0)
{
lean_object* v___x_4654_; uint8_t v_tag_4655_; 
lean_dec_ref(v_tags_4649_);
lean_dec_ref(v_kind_4648_);
lean_dec_ref(v_info_4647_);
v___x_4654_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4655_ = 0;
struct lean_results_1 _res = {v___x_4654_, v_tag_4655_};
return _res;
}
else
{
lean_object* v___x_4656_; 
lean_inc(v___y_4638_);
lean_inc_ref(v___y_4637_);
lean_inc(v___y_4636_);
lean_inc_ref(v___y_4635_);
v___x_4656_ = lean_apply_5(v_kind_4648_, v___y_4635_, v___y_4636_, v___y_4637_, v___y_4638_, lean_box(0));
if (lean_ptr_tag(v___x_4656_) == 0)
{
lean_object* v_a_4657_; lean_object* v___x_4658_; 
v_a_4657_ = lean_ctor_get(v___x_4656_, 0);
lean_inc(v_a_4657_);
lean_dec_ref_known(v___x_4656_, 1);
lean_inc(v___y_4638_);
lean_inc_ref(v___y_4637_);
lean_inc(v___y_4636_);
lean_inc_ref(v___y_4635_);
v___x_4658_ = lean_apply_5(v_tags_4649_, v___y_4635_, v___y_4636_, v___y_4637_, v___y_4638_, lean_box(0));
if (lean_ptr_tag(v___x_4658_) == 0)
{
lean_object* v_a_4659_; lean_object* v___x_4661_; uint8_t v_isShared_4662_; uint8_t v_isSharedCheck_4673_; 
v_a_4659_ = lean_ctor_get(v___x_4658_, 0);
v_isSharedCheck_4673_ = !lean_is_exclusive(v___x_4658_);
if (v_isSharedCheck_4673_ == 0)
{
v___x_4661_ = v___x_4658_;
v_isShared_4662_ = v_isSharedCheck_4673_;
goto v_resetjp_4660_;
}
else
{
lean_inc(v_a_4659_);
lean_dec(v___x_4658_);
v___x_4661_ = lean_box(0);
v_isShared_4662_ = v_isSharedCheck_4673_;
goto v_resetjp_4660_;
}
v_resetjp_4660_:
{
lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4668_; 
v___x_4663_ = l_Lean_ConstantInfo_name(v_info_4647_);
lean_dec_ref(v_info_4647_);
v___x_4664_ = l_Lean_Name_getString_x21(v___x_4663_);
v___x_4665_ = lean_box(0);
v___x_4666_ = l_Lean_Name_str___override(v___x_4665_, v___x_4664_);
if (v_isShared_4662_ == 0)
{
lean_ctor_set(v___x_4661_, 0, v___x_4663_);
v___x_4668_ = v___x_4661_;
goto v_reusejp_4667_;
}
else
{
lean_object* v_reuseFailAlloc_4672_; 
v_reuseFailAlloc_4672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4672_, 0, v___x_4663_);
v___x_4668_ = v_reuseFailAlloc_4672_;
goto v_reusejp_4667_;
}
v_reusejp_4667_:
{
uint8_t v___x_4669_; 
v___x_4669_ = lean_unbox(v_a_4657_);
lean_dec(v_a_4657_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_4666_, v___x_4668_, v___x_4669_, v_a_4659_, v___y_4632_, v___y_4633_);
}
}
}
else
{
lean_object* v_a_4674_; uint8_t v_tag_4675_; 
lean_dec(v_a_4657_);
lean_dec_ref(v_info_4647_);
v_a_4674_ = lean_ctor_get(v___x_4658_, 0);
lean_inc(v_a_4674_);
lean_dec_ref_known(v___x_4658_, 1);
v_tag_4675_ = 1;
struct lean_results_1 _res = {v_a_4674_, v_tag_4675_};
return _res;
}
}
else
{
lean_object* v_a_4676_; uint8_t v_tag_4677_; 
lean_dec_ref(v_tags_4649_);
lean_dec_ref(v_info_4647_);
v_a_4676_ = lean_ctor_get(v___x_4656_, 0);
lean_inc(v_a_4676_);
lean_dec_ref_known(v___x_4656_, 1);
v_tag_4677_ = 1;
struct lean_results_1 _res = {v_a_4676_, v_tag_4677_};
return _res;
}
}
}
else
{
uint8_t v_tag_4678_; 
lean_dec_ref(v_tags_4649_);
lean_dec_ref(v_kind_4648_);
lean_dec_ref(v_info_4647_);
v_tag_4678_ = 1;
struct lean_results_1 _res = {v___y_4651_, v_tag_4678_};
return _res;
}
}
else
{
lean_object* v___x_4679_; uint8_t v_tag_4680_; 
lean_dec(v___y_4644_);
lean_dec_ref(v_decl_4631_);
v___x_4679_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4680_ = 0;
struct lean_results_1 _res = {v___x_4679_, v_tag_4680_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__0___boxed(lean_object* v_a_4681_, lean_object* v_declName_4682_, lean_object* v_decl_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_, lean_object* v___y_4691_){
_start:
{
lean_object* v_res_4692_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_dotCompletion___lam__0(v_a_4681_, v_declName_4682_, v_decl_4683_, v___y_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_);
v_res_4692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4692_, 0, _res.v0);
}
lean_dec(v___y_4690_);
lean_dec_ref(v___y_4689_);
lean_dec(v___y_4688_);
lean_dec_ref(v___y_4687_);
lean_dec_ref(v___y_4686_);
lean_dec(v___y_4685_);
lean_dec_ref(v___y_4684_);
return v_res_4692_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotCompletion___lam__1(lean_object* v_expr_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_, lean_object* v___y_4697_, lean_object* v___y_4698_, lean_object* v___y_4699_, lean_object* v___y_4700_){
_start:
{
lean_object* v_a_4706_; lean_object* v___y_4711_; lean_object* v___y_4715_; lean_object* v_a_4716_; lean_object* v___x_4719_; 
v___x_4719_ = lean_infer_type(v_expr_4693_, v___y_4697_, v___y_4698_, v___y_4699_, v___y_4700_);
if (lean_ptr_tag(v___x_4719_) == 0)
{
lean_object* v_a_4720_; lean_object* v___x_4722_; uint8_t v_isShared_4723_; uint8_t v_isSharedCheck_4732_; 
v_a_4720_ = lean_ctor_get(v___x_4719_, 0);
v_isSharedCheck_4732_ = !lean_is_exclusive(v___x_4719_);
if (v_isSharedCheck_4732_ == 0)
{
v___x_4722_ = v___x_4719_;
v_isShared_4723_ = v_isSharedCheck_4732_;
goto v_resetjp_4721_;
}
else
{
lean_inc(v_a_4720_);
lean_dec(v___x_4719_);
v___x_4722_ = lean_box(0);
v_isShared_4723_ = v_isSharedCheck_4732_;
goto v_resetjp_4721_;
}
v_resetjp_4721_:
{
lean_object* v___y_4724_; uint8_t v___y_4725_; lean_object* v_a_4726_; lean_object* v___y_4727_; uint8_t v___y_4728_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_Completion_dotCompletion_spec__0___redArg(v_a_4720_, v___y_4698_);
v___y_4724_ = _res.v0;
v___y_4725_ = _res.v1;
}
v_a_4726_ = lean_ctor_get(v___y_4724_, 0);
lean_inc(v_a_4726_);
lean_dec(v___y_4724_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet(v_a_4726_, v___y_4697_, v___y_4698_, v___y_4699_, v___y_4700_);
v___y_4727_ = _res.v0;
v___y_4728_ = _res.v1;
}
if (v___y_4728_ == 0)
{
lean_del_object(v___x_4722_);
v_a_4706_ = v___y_4727_;
goto v___jp_4705_;
}
else
{
lean_object* v___x_4730_; 
lean_inc(v___y_4727_);
if (v_isShared_4723_ == 0)
{
lean_ctor_set_tag(v___x_4722_, 1);
lean_ctor_set(v___x_4722_, 0, v___y_4727_);
v___x_4730_ = v___x_4722_;
goto v_reusejp_4729_;
}
else
{
lean_object* v_reuseFailAlloc_4731_; 
v_reuseFailAlloc_4731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4731_, 0, v___y_4727_);
v___x_4730_ = v_reuseFailAlloc_4731_;
goto v_reusejp_4729_;
}
v_reusejp_4729_:
{
v___y_4715_ = v___x_4730_;
v_a_4716_ = v___y_4727_;
goto v___jp_4714_;
}
}
}
}
else
{
lean_object* v_a_4733_; lean_object* v___x_4735_; uint8_t v_isShared_4736_; uint8_t v_isSharedCheck_4740_; 
v_a_4733_ = lean_ctor_get(v___x_4719_, 0);
v_isSharedCheck_4740_ = !lean_is_exclusive(v___x_4719_);
if (v_isSharedCheck_4740_ == 0)
{
v___x_4735_ = v___x_4719_;
v_isShared_4736_ = v_isSharedCheck_4740_;
goto v_resetjp_4734_;
}
else
{
lean_inc(v_a_4733_);
lean_dec(v___x_4719_);
v___x_4735_ = lean_box(0);
v_isShared_4736_ = v_isSharedCheck_4740_;
goto v_resetjp_4734_;
}
v_resetjp_4734_:
{
lean_object* v___x_4738_; 
lean_inc(v_a_4733_);
if (v_isShared_4736_ == 0)
{
v___x_4738_ = v___x_4735_;
goto v_reusejp_4737_;
}
else
{
lean_object* v_reuseFailAlloc_4739_; 
v_reuseFailAlloc_4739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4739_, 0, v_a_4733_);
v___x_4738_ = v_reuseFailAlloc_4739_;
goto v_reusejp_4737_;
}
v_reusejp_4737_:
{
v___y_4715_ = v___x_4738_;
v_a_4716_ = v_a_4733_;
goto v___jp_4714_;
}
}
}
v___jp_4702_:
{
lean_object* v___x_4703_; uint8_t v_tag_4704_; 
v___x_4703_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4704_ = 0;
struct lean_results_1 _res = {v___x_4703_, v_tag_4704_};
return _res;
}
v___jp_4705_:
{
if (!lean_is_scalar(v_a_4706_))
{
lean_object* v___f_4707_; 
v___f_4707_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_dotCompletion___lam__0___boxed), 11, 1);
lean_closure_set(v___f_4707_, 0, v_a_4706_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(v___f_4707_, v___y_4694_, v___y_4695_, v___y_4696_, v___y_4697_, v___y_4698_, v___y_4699_, v___y_4700_);
}
else
{
goto v___jp_4702_;
}
}
v___jp_4710_:
{
lean_object* v_a_4712_; uint8_t v_tag_4713_; 
v_a_4712_ = lean_ctor_get(v___y_4711_, 0);
lean_inc(v_a_4712_);
lean_dec_ref(v___y_4711_);
v_tag_4713_ = 1;
struct lean_results_1 _res = {v_a_4712_, v_tag_4713_};
return _res;
}
v___jp_4714_:
{
uint8_t v___x_4717_; 
v___x_4717_ = l_Lean_Exception_isInterrupt(v_a_4716_);
if (v___x_4717_ == 0)
{
uint8_t v___x_4718_; 
v___x_4718_ = l_Lean_Exception_isRuntime(v_a_4716_);
if (v___x_4718_ == 0)
{
lean_dec_ref(v___y_4715_);
goto v___jp_4702_;
}
else
{
v___y_4711_ = v___y_4715_;
goto v___jp_4710_;
}
}
else
{
lean_dec_ref(v_a_4716_);
v___y_4711_ = v___y_4715_;
goto v___jp_4710_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___lam__1___boxed(lean_object* v_expr_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_, lean_object* v___y_4745_, lean_object* v___y_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_){
_start:
{
lean_object* v_res_4750_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_dotCompletion___lam__1(v_expr_4741_, v___y_4742_, v___y_4743_, v___y_4744_, v___y_4745_, v___y_4746_, v___y_4747_, v___y_4748_);
v_res_4750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4750_, 0, _res.v0);
}
lean_dec(v___y_4748_);
lean_dec_ref(v___y_4747_);
lean_dec(v___y_4746_);
lean_dec_ref(v___y_4745_);
lean_dec_ref(v___y_4744_);
lean_dec(v___y_4743_);
lean_dec_ref(v___y_4742_);
return v_res_4750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotCompletion(lean_object* v_uri_4751_, lean_object* v_pos_4752_, lean_object* v_completionInfoPos_4753_, lean_object* v_ctx_4754_, lean_object* v_info_4755_, lean_object* v_a_4756_){
_start:
{
lean_object* v_lctx_4758_; lean_object* v_expr_4759_; lean_object* v___f_4760_; 
v_lctx_4758_ = lean_ctor_get(v_info_4755_, 1);
lean_inc_ref(v_lctx_4758_);
v_expr_4759_ = lean_ctor_get(v_info_4755_, 3);
lean_inc_ref(v_expr_4759_);
lean_dec_ref(v_info_4755_);
v___f_4760_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_dotCompletion___lam__1___boxed), 9, 1);
lean_closure_set(v___f_4760_, 0, v_expr_4759_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_4751_, v_pos_4752_, v_completionInfoPos_4753_, v_ctx_4754_, v_lctx_4758_, v___f_4760_, v_a_4756_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotCompletion___boxed(lean_object* v_uri_4763_, lean_object* v_pos_4764_, lean_object* v_completionInfoPos_4765_, lean_object* v_ctx_4766_, lean_object* v_info_4767_, lean_object* v_a_4768_, lean_object* v_a_4769_){
_start:
{
lean_object* v_res_4770_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_dotCompletion(v_uri_4763_, v_pos_4764_, v_completionInfoPos_4765_, v_ctx_4766_, v_info_4767_, v_a_4768_);
v_res_4770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4770_, 0, _res.v0);
}
lean_dec_ref(v_a_4768_);
return v_res_4770_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotIdCompletion___lam__0(lean_object* v___x_4771_, lean_object* v_id_4772_, lean_object* v_declName_4773_, lean_object* v_decl_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_){
_start:
{
lean_object* v___x_4783_; uint8_t v___x_4784_; 
v___x_4783_ = l_Lean_Name_getPrefix(v_declName_4773_);
lean_inc(v___x_4771_);
v___x_4784_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_getDotCompletionTypeNameSet_spec__0___redArg(v___x_4783_, v___x_4771_);
if (v___x_4784_ == 0)
{
lean_object* v___x_4785_; uint8_t v_tag_4786_; 
lean_dec_ref(v_decl_4774_);
lean_dec(v_declName_4773_);
lean_dec(v___x_4771_);
v___x_4785_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4786_ = 0;
struct lean_results_1 _res = {v___x_4785_, v_tag_4786_};
return _res;
}
else
{
lean_object* v___y_4787_; uint8_t v___y_4788_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_normPrivateName_x3f___redArg(v_declName_4773_, v___y_4781_);
v___y_4787_ = _res.v0;
v___y_4788_ = _res.v1;
}
if (lean_obj_tag(v___y_4787_) == 1)
{
lean_object* v_val_4789_; lean_object* v_info_4790_; lean_object* v_kind_4791_; lean_object* v_tags_4792_; lean_object* v___y_4793_; uint8_t v___y_4794_; 
v_val_4789_ = lean_ctor_get(v___y_4787_, 0);
lean_inc(v_val_4789_);
lean_dec_ref_known(v___y_4787_, 1);
v_info_4790_ = lean_ctor_get(v_decl_4774_, 0);
lean_inc_ref(v_info_4790_);
v_kind_4791_ = lean_ctor_get(v_decl_4774_, 1);
lean_inc_ref(v_kind_4791_);
v_tags_4792_ = lean_ctor_get(v_decl_4774_, 2);
lean_inc_ref(v_tags_4792_);
lean_dec_ref(v_decl_4774_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_isDotIdCompletionMethod(v___x_4771_, v_info_4790_, v___y_4778_, v___y_4779_, v___y_4780_, v___y_4781_);
v___y_4793_ = _res.v0;
v___y_4794_ = _res.v1;
}
if (v___y_4794_ == 0)
{
uint8_t v___x_4795_; 
v___x_4795_ = lean_unbox(v___y_4793_);
lean_dec(v___y_4793_);
if (v___x_4795_ == 0)
{
lean_object* v___x_4796_; uint8_t v_tag_4797_; 
lean_dec_ref(v_tags_4792_);
lean_dec_ref(v_kind_4791_);
lean_dec_ref(v_info_4790_);
lean_dec(v_val_4789_);
v___x_4796_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4797_ = 0;
struct lean_results_1 _res = {v___x_4796_, v_tag_4797_};
return _res;
}
else
{
lean_object* v___x_4798_; 
lean_inc(v___y_4781_);
lean_inc_ref(v___y_4780_);
lean_inc(v___y_4779_);
lean_inc_ref(v___y_4778_);
v___x_4798_ = lean_apply_5(v_kind_4791_, v___y_4778_, v___y_4779_, v___y_4780_, v___y_4781_, lean_box(0));
if (lean_ptr_tag(v___x_4798_) == 0)
{
lean_object* v_a_4799_; lean_object* v___x_4800_; 
v_a_4799_ = lean_ctor_get(v___x_4798_, 0);
lean_inc(v_a_4799_);
lean_dec_ref_known(v___x_4798_, 1);
lean_inc(v___y_4781_);
lean_inc_ref(v___y_4780_);
lean_inc(v___y_4779_);
lean_inc_ref(v___y_4778_);
v___x_4800_ = lean_apply_5(v_tags_4792_, v___y_4778_, v___y_4779_, v___y_4780_, v___y_4781_, lean_box(0));
if (lean_ptr_tag(v___x_4800_) == 0)
{
lean_object* v_a_4801_; lean_object* v___x_4803_; uint8_t v_isShared_4804_; uint8_t v_isSharedCheck_4835_; 
v_a_4801_ = lean_ctor_get(v___x_4800_, 0);
v_isSharedCheck_4835_ = !lean_is_exclusive(v___x_4800_);
if (v_isSharedCheck_4835_ == 0)
{
v___x_4803_ = v___x_4800_;
v_isShared_4804_ = v_isSharedCheck_4835_;
goto v_resetjp_4802_;
}
else
{
lean_inc(v_a_4801_);
lean_dec(v___x_4800_);
v___x_4803_ = lean_box(0);
v_isShared_4804_ = v_isSharedCheck_4835_;
goto v_resetjp_4802_;
}
v_resetjp_4802_:
{
uint8_t v___x_4805_; 
v___x_4805_ = l_Lean_Name_isAnonymous(v_id_4772_);
if (v___x_4805_ == 0)
{
lean_object* v___x_4806_; lean_object* v___y_4807_; uint8_t v___y_4808_; 
lean_del_object(v___x_4803_);
v___x_4806_ = l_Lean_Name_getPrefix(v_val_4789_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_matchDecl_x3f___redArg(v___x_4806_, v_id_4772_, v___x_4805_, v_val_4789_, v___y_4781_);
v___y_4807_ = _res.v0;
v___y_4808_ = _res.v1;
}
lean_dec(v___x_4806_);
if (lean_obj_tag(v___y_4807_) == 1)
{
lean_object* v_val_4809_; lean_object* v___x_4811_; uint8_t v_isShared_4812_; uint8_t v_isSharedCheck_4820_; 
v_val_4809_ = lean_ctor_get(v___y_4807_, 0);
v_isSharedCheck_4820_ = !lean_is_exclusive(v___y_4807_);
if (v_isSharedCheck_4820_ == 0)
{
v___x_4811_ = v___y_4807_;
v_isShared_4812_ = v_isSharedCheck_4820_;
goto v_resetjp_4810_;
}
else
{
lean_inc(v_val_4809_);
lean_dec(v___y_4807_);
v___x_4811_ = lean_box(0);
v_isShared_4812_ = v_isSharedCheck_4820_;
goto v_resetjp_4810_;
}
v_resetjp_4810_:
{
lean_object* v___x_4813_; lean_object* v___x_4815_; 
v___x_4813_ = l_Lean_ConstantInfo_name(v_info_4790_);
lean_dec_ref(v_info_4790_);
if (v_isShared_4812_ == 0)
{
lean_ctor_set_tag(v___x_4811_, 0);
lean_ctor_set(v___x_4811_, 0, v___x_4813_);
v___x_4815_ = v___x_4811_;
goto v_reusejp_4814_;
}
else
{
lean_object* v_reuseFailAlloc_4819_; 
v_reuseFailAlloc_4819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4819_, 0, v___x_4813_);
v___x_4815_ = v_reuseFailAlloc_4819_;
goto v_reusejp_4814_;
}
v_reusejp_4814_:
{
uint8_t v___x_4816_; 
v___x_4816_ = lean_unbox(v_a_4799_);
lean_dec(v_a_4799_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v_val_4809_, v___x_4815_, v___x_4816_, v_a_4801_, v___y_4775_, v___y_4776_);
}
}
}
else
{
lean_object* v___x_4821_; uint8_t v_tag_4822_; 
lean_dec(v___y_4807_);
lean_dec(v_a_4801_);
lean_dec(v_a_4799_);
lean_dec_ref(v_info_4790_);
v___x_4821_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4822_ = 0;
struct lean_results_1 _res = {v___x_4821_, v_tag_4822_};
return _res;
}
}
else
{
lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; lean_object* v___x_4828_; 
lean_dec(v_val_4789_);
v___x_4823_ = l_Lean_ConstantInfo_name(v_info_4790_);
lean_dec_ref(v_info_4790_);
v___x_4824_ = l_Lean_Name_getString_x21(v___x_4823_);
v___x_4825_ = lean_box(0);
v___x_4826_ = l_Lean_Name_str___override(v___x_4825_, v___x_4824_);
if (v_isShared_4804_ == 0)
{
lean_ctor_set(v___x_4803_, 0, v___x_4823_);
v___x_4828_ = v___x_4803_;
goto v_reusejp_4827_;
}
else
{
lean_object* v_reuseFailAlloc_4834_; 
v_reuseFailAlloc_4834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4834_, 0, v___x_4823_);
v___x_4828_ = v_reuseFailAlloc_4834_;
goto v_reusejp_4827_;
}
v_reusejp_4827_:
{
uint8_t v___x_4829_; lean_object* v___y_4830_; uint8_t v___y_4831_; lean_object* v___x_4832_; uint8_t v_tag_4833_; 
v___x_4829_ = lean_unbox(v_a_4799_);
lean_dec(v_a_4799_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addUnresolvedCompletionItem___redArg(v___x_4826_, v___x_4828_, v___x_4829_, v_a_4801_, v___y_4775_, v___y_4776_);
v___y_4830_ = _res.v0;
v___y_4831_ = _res.v1;
}
lean_dec(v___y_4830_);
v___x_4832_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4833_ = 0;
struct lean_results_1 _res = {v___x_4832_, v_tag_4833_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4836_; uint8_t v_tag_4837_; 
lean_dec(v_a_4799_);
lean_dec_ref(v_info_4790_);
lean_dec(v_val_4789_);
v_a_4836_ = lean_ctor_get(v___x_4800_, 0);
lean_inc(v_a_4836_);
lean_dec_ref_known(v___x_4800_, 1);
v_tag_4837_ = 1;
struct lean_results_1 _res = {v_a_4836_, v_tag_4837_};
return _res;
}
}
else
{
lean_object* v_a_4838_; uint8_t v_tag_4839_; 
lean_dec_ref(v_tags_4792_);
lean_dec_ref(v_info_4790_);
lean_dec(v_val_4789_);
v_a_4838_ = lean_ctor_get(v___x_4798_, 0);
lean_inc(v_a_4838_);
lean_dec_ref_known(v___x_4798_, 1);
v_tag_4839_ = 1;
struct lean_results_1 _res = {v_a_4838_, v_tag_4839_};
return _res;
}
}
}
else
{
uint8_t v_tag_4840_; 
lean_dec_ref(v_tags_4792_);
lean_dec_ref(v_kind_4791_);
lean_dec_ref(v_info_4790_);
lean_dec(v_val_4789_);
v_tag_4840_ = 1;
struct lean_results_1 _res = {v___y_4793_, v_tag_4840_};
return _res;
}
}
else
{
lean_object* v___x_4841_; uint8_t v_tag_4842_; 
lean_dec(v___y_4787_);
lean_dec_ref(v_decl_4774_);
lean_dec(v___x_4771_);
v___x_4841_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4842_ = 0;
struct lean_results_1 _res = {v___x_4841_, v_tag_4842_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__0___boxed(lean_object* v___x_4843_, lean_object* v_id_4844_, lean_object* v_declName_4845_, lean_object* v_decl_4846_, lean_object* v___y_4847_, lean_object* v___y_4848_, lean_object* v___y_4849_, lean_object* v___y_4850_, lean_object* v___y_4851_, lean_object* v___y_4852_, lean_object* v___y_4853_, lean_object* v___y_4854_){
_start:
{
lean_object* v_res_4855_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_dotIdCompletion___lam__0(v___x_4843_, v_id_4844_, v_declName_4845_, v_decl_4846_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_, v___y_4851_, v___y_4852_, v___y_4853_);
v_res_4855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4855_, 0, _res.v0);
}
lean_dec(v___y_4853_);
lean_dec_ref(v___y_4852_);
lean_dec(v___y_4851_);
lean_dec_ref(v___y_4850_);
lean_dec_ref(v___y_4849_);
lean_dec(v___y_4848_);
lean_dec_ref(v___y_4847_);
lean_dec(v_id_4844_);
return v_res_4855_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotIdCompletion___lam__1(lean_object* v_expectedType_x3f_4856_, lean_object* v_id_4857_, lean_object* v___y_4858_, lean_object* v___y_4859_, lean_object* v___y_4860_, lean_object* v___y_4861_, lean_object* v___y_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_){
_start:
{
if (lean_obj_tag(v_expectedType_x3f_4856_) == 1)
{
lean_object* v_val_4866_; lean_object* v___y_4867_; uint8_t v___y_4868_; 
v_val_4866_ = lean_ctor_get(v_expectedType_x3f_4856_, 0);
lean_inc(v_val_4866_);
lean_dec_ref_known(v_expectedType_x3f_4856_, 1);
{
struct lean_results_1 _res = l_Lean_Server_Completion_getDotIdCompletionTypeNames(v_val_4866_, v___y_4861_, v___y_4862_, v___y_4863_, v___y_4864_);
v___y_4867_ = _res.v0;
v___y_4868_ = _res.v1;
}
if (v___y_4868_ == 0)
{
lean_object* v___x_4869_; lean_object* v___x_4870_; uint8_t v___x_4871_; 
v___x_4869_ = lean_array_get_size(v___y_4867_);
v___x_4870_ = lean_unsigned_to_nat(0u);
v___x_4871_ = lean_nat_dec_eq(v___x_4869_, v___x_4870_);
if (v___x_4871_ == 0)
{
lean_object* v___x_4872_; lean_object* v___f_4873_; 
v___x_4872_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_NameSetModPrivate_ofArray(v___y_4867_);
lean_dec(v___y_4867_);
v___f_4873_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_dotIdCompletion___lam__0___boxed), 12, 2);
lean_closure_set(v___f_4873_, 0, v___x_4872_);
lean_closure_set(v___f_4873_, 1, v_id_4857_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_forEligibleDeclsWithCancellationM___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_idCompletionCore_spec__0(v___f_4873_, v___y_4858_, v___y_4859_, v___y_4860_, v___y_4861_, v___y_4862_, v___y_4863_, v___y_4864_);
}
else
{
lean_object* v___x_4876_; uint8_t v_tag_4877_; 
lean_dec(v___y_4867_);
lean_dec(v_id_4857_);
v___x_4876_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4877_ = 0;
struct lean_results_1 _res = {v___x_4876_, v_tag_4877_};
return _res;
}
}
else
{
uint8_t v_tag_4878_; 
lean_dec(v_id_4857_);
v_tag_4878_ = 1;
struct lean_results_1 _res = {v___y_4867_, v_tag_4878_};
return _res;
}
}
else
{
lean_object* v___x_4879_; uint8_t v_tag_4880_; 
lean_dec(v_id_4857_);
lean_dec(v_expectedType_x3f_4856_);
v___x_4879_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4880_ = 0;
struct lean_results_1 _res = {v___x_4879_, v_tag_4880_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___lam__1___boxed(lean_object* v_expectedType_x3f_4881_, lean_object* v_id_4882_, lean_object* v___y_4883_, lean_object* v___y_4884_, lean_object* v___y_4885_, lean_object* v___y_4886_, lean_object* v___y_4887_, lean_object* v___y_4888_, lean_object* v___y_4889_, lean_object* v___y_4890_){
_start:
{
lean_object* v_res_4891_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_dotIdCompletion___lam__1(v_expectedType_x3f_4881_, v_id_4882_, v___y_4883_, v___y_4884_, v___y_4885_, v___y_4886_, v___y_4887_, v___y_4888_, v___y_4889_);
v_res_4891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4891_, 0, _res.v0);
}
lean_dec(v___y_4889_);
lean_dec_ref(v___y_4888_);
lean_dec(v___y_4887_);
lean_dec_ref(v___y_4886_);
lean_dec_ref(v___y_4885_);
lean_dec(v___y_4884_);
lean_dec_ref(v___y_4883_);
return v_res_4891_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_dotIdCompletion(lean_object* v_uri_4892_, lean_object* v_pos_4893_, lean_object* v_completionInfoPos_4894_, lean_object* v_ctx_4895_, lean_object* v_lctx_4896_, lean_object* v_id_4897_, lean_object* v_expectedType_x3f_4898_, lean_object* v_a_4899_){
_start:
{
lean_object* v___y_4901_; 
v___y_4901_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_dotIdCompletion___lam__1___boxed), 10, 2);
lean_closure_set(v___y_4901_, 0, v_expectedType_x3f_4898_);
lean_closure_set(v___y_4901_, 1, v_id_4897_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_4892_, v_pos_4893_, v_completionInfoPos_4894_, v_ctx_4895_, v_lctx_4896_, v___y_4901_, v_a_4899_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_dotIdCompletion___boxed(lean_object* v_uri_4904_, lean_object* v_pos_4905_, lean_object* v_completionInfoPos_4906_, lean_object* v_ctx_4907_, lean_object* v_lctx_4908_, lean_object* v_id_4909_, lean_object* v_expectedType_x3f_4910_, lean_object* v_a_4911_, lean_object* v_a_4912_){
_start:
{
lean_object* v_res_4913_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_dotIdCompletion(v_uri_4904_, v_pos_4905_, v_completionInfoPos_4906_, v_ctx_4907_, v_lctx_4908_, v_id_4909_, v_expectedType_x3f_4910_, v_a_4911_);
v_res_4913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4913_, 0, _res.v0);
}
lean_dec_ref(v_a_4911_);
return v_res_4913_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(lean_object* v___y_4920_, lean_object* v_as_4921_, size_t v_sz_4922_, size_t v_i_4923_, lean_object* v_b_4924_, lean_object* v___y_4925_, lean_object* v___y_4926_){
_start:
{
lean_object* v_a_4929_; uint8_t v___x_4934_; 
v___x_4934_ = lean_usize_dec_lt(v_i_4923_, v_sz_4922_);
if (v___x_4934_ == 0)
{
lean_object* v___x_4935_; uint8_t v_tag_4936_; 
v___x_4935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4935_, 0, v_b_4924_);
v_tag_4936_ = 0;
struct lean_results_1 _res = {v___x_4935_, v_tag_4936_};
return _res;
}
else
{
lean_object* v___x_4937_; lean_object* v_a_4938_; 
v___x_4937_ = lean_box(0);
v_a_4938_ = lean_array_uget_borrowed(v_as_4921_, v_i_4923_);
if (lean_obj_tag(v_a_4938_) == 1)
{
lean_object* v_str_4939_; uint8_t v___x_4940_; 
v_str_4939_ = lean_ctor_get(v_a_4938_, 1);
v___x_4940_ = l_Lean_String_charactersIn(v___y_4920_, v_str_4939_);
if (v___x_4940_ == 0)
{
v_a_4929_ = v___x_4937_;
goto v___jp_4928_;
}
else
{
lean_object* v___x_4941_; lean_object* v___x_4942_; lean_object* v___x_4943_; lean_object* v___x_4944_; lean_object* v___y_4945_; uint8_t v___y_4946_; 
v___x_4941_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__1));
v___x_4942_ = lean_box(0);
v___x_4943_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___closed__2));
lean_inc_ref(v_str_4939_);
v___x_4944_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_4944_, 0, v_str_4939_);
lean_ctor_set(v___x_4944_, 1, v___x_4941_);
lean_ctor_set(v___x_4944_, 2, v___x_4942_);
lean_ctor_set(v___x_4944_, 3, v___x_4943_);
lean_ctor_set(v___x_4944_, 4, v___x_4942_);
lean_ctor_set(v___x_4944_, 5, v___x_4942_);
lean_ctor_set(v___x_4944_, 6, v___x_4942_);
lean_ctor_set(v___x_4944_, 7, v___x_4942_);
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg(v___x_4944_, v___x_4942_, v___y_4925_, v___y_4926_);
v___y_4945_ = _res.v0;
v___y_4946_ = _res.v1;
}
if (v___y_4946_ == 0)
{
if (lean_obj_tag(v___y_4945_) == 0)
{
struct lean_results_1 _res = {v___y_4945_, v___y_4946_};
return _res;
}
else
{
lean_dec_ref_known(v___y_4945_, 1);
v_a_4929_ = v___x_4937_;
goto v___jp_4928_;
}
}
else
{
struct lean_results_1 _res = {v___y_4945_, v___y_4946_};
return _res;
}
}
}
else
{
v_a_4929_ = v___x_4937_;
goto v___jp_4928_;
}
}
v___jp_4928_:
{
size_t v___x_4930_; size_t v___x_4931_; 
v___x_4930_ = ((size_t)1ULL);
v___x_4931_ = lean_usize_add(v_i_4923_, v___x_4930_);
v_i_4923_ = v___x_4931_;
v_b_4924_ = v_a_4929_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg___boxed(lean_object* v___y_4947_, lean_object* v_as_4948_, lean_object* v_sz_4949_, lean_object* v_i_4950_, lean_object* v_b_4951_, lean_object* v___y_4952_, lean_object* v___y_4953_, lean_object* v___y_4954_){
_start:
{
size_t v_sz_boxed_4955_; size_t v_i_boxed_4956_; lean_object* v_res_4957_; 
v_sz_boxed_4955_ = lean_unbox_usize(v_sz_4949_);
lean_dec(v_sz_4949_);
v_i_boxed_4956_ = lean_unbox_usize(v_i_4950_);
lean_dec(v_i_4950_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(v___y_4947_, v_as_4948_, v_sz_boxed_4955_, v_i_boxed_4956_, v_b_4951_, v___y_4952_, v___y_4953_);
v_res_4957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4957_, 0, _res.v0);
}
lean_dec(v___y_4953_);
lean_dec_ref(v___y_4952_);
lean_dec_ref(v_as_4948_);
lean_dec_ref(v___y_4947_);
return v_res_4957_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_fieldIdCompletion___lam__0(lean_object* v_structName_4958_, lean_object* v___y_4959_, lean_object* v___y_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_, lean_object* v___y_4965_, lean_object* v___y_4966_){
_start:
{
lean_object* v___x_4968_; lean_object* v_env_4969_; uint8_t v___x_4970_; lean_object* v_fieldNames_4971_; lean_object* v___x_4972_; size_t v_sz_4973_; size_t v___x_4974_; lean_object* v___y_4975_; uint8_t v___y_4976_; 
v___x_4968_ = lean_st_ref_get(v___y_4966_);
v_env_4969_ = lean_ctor_get(v___x_4968_, 0);
lean_inc_ref(v_env_4969_);
lean_dec(v___x_4968_);
v___x_4970_ = 0;
v_fieldNames_4971_ = l_Lean_getStructureFieldsFlattened(v_env_4969_, v_structName_4958_, v___x_4970_);
lean_dec_ref(v_env_4969_);
v___x_4972_ = lean_box(0);
v_sz_4973_ = lean_array_size(v_fieldNames_4971_);
v___x_4974_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(v___y_4959_, v_fieldNames_4971_, v_sz_4973_, v___x_4974_, v___x_4972_, v___y_4960_, v___y_4961_);
v___y_4975_ = _res.v0;
v___y_4976_ = _res.v1;
}
lean_dec_ref(v_fieldNames_4971_);
if (v___y_4976_ == 0)
{
if (lean_obj_tag(v___y_4975_) == 0)
{
struct lean_results_1 _res = {v___y_4975_, v___y_4976_};
return _res;
}
else
{
lean_object* v___x_4977_; uint8_t v_tag_4978_; 
lean_dec_ref_known(v___y_4975_, 1);
v___x_4977_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addItem___redArg___closed__0));
v_tag_4978_ = 0;
struct lean_results_1 _res = {v___x_4977_, v_tag_4978_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4975_, v___y_4976_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___lam__0___boxed(lean_object* v_structName_4979_, lean_object* v___y_4980_, lean_object* v___y_4981_, lean_object* v___y_4982_, lean_object* v___y_4983_, lean_object* v___y_4984_, lean_object* v___y_4985_, lean_object* v___y_4986_, lean_object* v___y_4987_, lean_object* v___y_4988_){
_start:
{
lean_object* v_res_4989_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_fieldIdCompletion___lam__0(v_structName_4979_, v___y_4980_, v___y_4981_, v___y_4982_, v___y_4983_, v___y_4984_, v___y_4985_, v___y_4986_, v___y_4987_);
v_res_4989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4989_, 0, _res.v0);
}
lean_dec(v___y_4987_);
lean_dec_ref(v___y_4986_);
lean_dec(v___y_4985_);
lean_dec_ref(v___y_4984_);
lean_dec_ref(v___y_4983_);
lean_dec(v___y_4982_);
lean_dec_ref(v___y_4981_);
lean_dec_ref(v___y_4980_);
return v_res_4989_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_fieldIdCompletion(lean_object* v_uri_4991_, lean_object* v_pos_4992_, lean_object* v_completionInfoPos_4993_, lean_object* v_ctx_4994_, lean_object* v_lctx_4995_, lean_object* v_id_4996_, lean_object* v_structName_4997_, lean_object* v_a_4998_){
_start:
{
lean_object* v___y_5001_; 
if (!lean_is_scalar(v_id_4996_))
{
lean_object* v_val_5006_; uint8_t v___x_5007_; lean_object* v___x_5008_; 
v_val_5006_ = lean_ctor_get(v_id_4996_, 0);
lean_inc(v_val_5006_);
lean_dec_ref_known(v_id_4996_, 1);
v___x_5007_ = 1;
v___x_5008_ = l_Lean_Name_toString(v_val_5006_, v___x_5007_);
v___y_5001_ = v___x_5008_;
goto v___jp_5000_;
}
else
{
lean_object* v___x_5005_; 
v___x_5005_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v___y_5001_ = v___x_5005_;
goto v___jp_5000_;
}
v___jp_5000_:
{
lean_object* v___f_5002_; 
v___f_5002_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_fieldIdCompletion___lam__0___boxed), 10, 2);
lean_closure_set(v___f_5002_, 0, v_structName_4997_);
lean_closure_set(v___f_5002_, 1, v___y_5001_);
return l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM(v_uri_4991_, v_pos_4992_, v_completionInfoPos_4993_, v_ctx_4994_, v_lctx_4995_, v___f_5002_, v_a_4998_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_fieldIdCompletion___boxed(lean_object* v_uri_5009_, lean_object* v_pos_5010_, lean_object* v_completionInfoPos_5011_, lean_object* v_ctx_5012_, lean_object* v_lctx_5013_, lean_object* v_id_5014_, lean_object* v_structName_5015_, lean_object* v_a_5016_, lean_object* v_a_5017_){
_start:
{
lean_object* v_res_5018_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_fieldIdCompletion(v_uri_5009_, v_pos_5010_, v_completionInfoPos_5011_, v_ctx_5012_, v_lctx_5013_, v_id_5014_, v_structName_5015_, v_a_5016_);
v_res_5018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5018_, 0, _res.v0);
}
lean_dec_ref(v_a_5016_);
return v_res_5018_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0(lean_object* v___y_5019_, lean_object* v_as_5020_, size_t v_sz_5021_, size_t v_i_5022_, lean_object* v_b_5023_, lean_object* v___y_5024_, lean_object* v___y_5025_, lean_object* v___y_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_, lean_object* v___y_5029_, lean_object* v___y_5030_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___redArg(v___y_5019_, v_as_5020_, v_sz_5021_, v_i_5022_, v_b_5023_, v___y_5024_, v___y_5025_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0___boxed(lean_object* v___y_5034_, lean_object* v_as_5035_, lean_object* v_sz_5036_, lean_object* v_i_5037_, lean_object* v_b_5038_, lean_object* v___y_5039_, lean_object* v___y_5040_, lean_object* v___y_5041_, lean_object* v___y_5042_, lean_object* v___y_5043_, lean_object* v___y_5044_, lean_object* v___y_5045_, lean_object* v___y_5046_){
_start:
{
size_t v_sz_boxed_5047_; size_t v_i_boxed_5048_; lean_object* v_res_5049_; 
v_sz_boxed_5047_ = lean_unbox_usize(v_sz_5036_);
lean_dec(v_sz_5036_);
v_i_boxed_5048_ = lean_unbox_usize(v_i_5037_);
lean_dec(v_i_5037_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_fieldIdCompletion_spec__0(v___y_5034_, v_as_5035_, v_sz_boxed_5047_, v_i_boxed_5048_, v_b_5038_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_, v___y_5043_, v___y_5044_, v___y_5045_);
v_res_5049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5049_, 0, _res.v0);
}
lean_dec(v___y_5045_);
lean_dec_ref(v___y_5044_);
lean_dec(v___y_5043_);
lean_dec_ref(v___y_5042_);
lean_dec_ref(v___y_5041_);
lean_dec(v___y_5040_);
lean_dec_ref(v___y_5039_);
lean_dec_ref(v_as_5035_);
lean_dec_ref(v___y_5034_);
return v_res_5049_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0(lean_object* v_fst_5050_, lean_object* v_caps_5051_, lean_object* v_mkItem_5052_, lean_object* v_stx_5053_, lean_object* v_ctx_5054_, uint8_t v_snd_5055_, lean_object* v_x_5056_, lean_object* v_____s_5057_){
_start:
{
lean_object* v_fst_5058_; lean_object* v_snd_5059_; lean_object* v___x_5061_; uint8_t v_isShared_5062_; uint8_t v_isSharedCheck_5111_; 
v_fst_5058_ = lean_ctor_get(v_x_5056_, 0);
v_snd_5059_ = lean_ctor_get(v_x_5056_, 1);
v_isSharedCheck_5111_ = !lean_is_exclusive(v_x_5056_);
if (v_isSharedCheck_5111_ == 0)
{
v___x_5061_ = v_x_5056_;
v_isShared_5062_ = v_isSharedCheck_5111_;
goto v_resetjp_5060_;
}
else
{
lean_inc(v_snd_5059_);
lean_inc(v_fst_5058_);
lean_dec(v_x_5056_);
v___x_5061_ = lean_box(0);
v_isShared_5062_ = v_isSharedCheck_5111_;
goto v_resetjp_5060_;
}
v_resetjp_5060_:
{
lean_object* v___y_5064_; uint8_t v___x_5070_; lean_object* v___x_5071_; lean_object* v___y_5073_; lean_object* v___y_5074_; uint8_t v___x_5092_; 
v___x_5070_ = 1;
lean_inc(v_fst_5058_);
v___x_5071_ = l_Lean_Name_toString(v_fst_5058_, v___x_5070_);
v___x_5092_ = l_Lean_String_charactersIn(v_fst_5050_, v___x_5071_);
if (v___x_5092_ == 0)
{
lean_object* v___x_5093_; 
lean_dec_ref(v___x_5071_);
lean_del_object(v___x_5061_);
lean_dec(v_snd_5059_);
lean_dec(v_fst_5058_);
lean_dec_ref(v_ctx_5054_);
lean_dec_ref(v_mkItem_5052_);
v___x_5093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5093_, 0, v_____s_5057_);
return v___x_5093_;
}
else
{
lean_object* v_textDocument_x3f_5094_; 
v_textDocument_x3f_5094_ = lean_ctor_get(v_caps_5051_, 0);
if (!lean_is_scalar(v_textDocument_x3f_5094_))
{
lean_object* v_val_5095_; lean_object* v_completion_x3f_5096_; 
v_val_5095_ = lean_ctor_get(v_textDocument_x3f_5094_, 0);
v_completion_x3f_5096_ = lean_ctor_get(v_val_5095_, 0);
if (!lean_is_scalar(v_completion_x3f_5096_))
{
lean_object* v_val_5097_; 
v_val_5097_ = lean_ctor_get(v_completion_x3f_5096_, 0);
if (!lean_is_scalar(v_val_5097_))
{
lean_object* v_val_5098_; 
v_val_5098_ = lean_ctor_get(v_val_5097_, 0);
if (!lean_is_scalar(v_val_5098_))
{
lean_object* v_val_5099_; uint8_t v___x_5100_; 
v_val_5099_ = lean_ctor_get(v_val_5098_, 0);
v___x_5100_ = lean_unbox(v_val_5099_);
if (v___x_5100_ == 0)
{
lean_dec_ref(v___x_5071_);
lean_del_object(v___x_5061_);
lean_dec_ref(v_ctx_5054_);
goto v___jp_5068_;
}
else
{
uint8_t v___x_5101_; lean_object* v___x_5102_; 
v___x_5101_ = 0;
v___x_5102_ = l_Lean_Syntax_getRange_x3f(v_stx_5053_, v___x_5101_);
if (lean_obj_tag(v___x_5102_) == 1)
{
lean_object* v_val_5103_; 
v_val_5103_ = lean_ctor_get(v___x_5102_, 0);
lean_inc(v_val_5103_);
lean_dec_ref_known(v___x_5102_, 1);
if (v_snd_5055_ == 0)
{
lean_object* v_start_5104_; lean_object* v_stop_5105_; 
v_start_5104_ = lean_ctor_get(v_val_5103_, 0);
lean_inc(v_start_5104_);
v_stop_5105_ = lean_ctor_get(v_val_5103_, 1);
lean_inc(v_stop_5105_);
lean_dec(v_val_5103_);
v___y_5073_ = v_start_5104_;
v___y_5074_ = v_stop_5105_;
goto v___jp_5072_;
}
else
{
lean_object* v_start_5106_; lean_object* v_stop_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; 
v_start_5106_ = lean_ctor_get(v_val_5103_, 0);
lean_inc(v_start_5106_);
v_stop_5107_ = lean_ctor_get(v_val_5103_, 1);
lean_inc(v_stop_5107_);
lean_dec(v_val_5103_);
v___x_5108_ = lean_unsigned_to_nat(1u);
v___x_5109_ = lean_nat_add(v_stop_5107_, v___x_5108_);
lean_dec(v_stop_5107_);
v___y_5073_ = v_start_5106_;
v___y_5074_ = v___x_5109_;
goto v___jp_5072_;
}
}
else
{
lean_object* v___x_5110_; 
lean_dec(v___x_5102_);
lean_dec_ref(v___x_5071_);
lean_del_object(v___x_5061_);
lean_dec_ref(v_ctx_5054_);
v___x_5110_ = lean_box(0);
v___y_5064_ = v___x_5110_;
goto v___jp_5063_;
}
}
}
else
{
lean_dec_ref(v___x_5071_);
lean_del_object(v___x_5061_);
lean_dec_ref(v_ctx_5054_);
goto v___jp_5068_;
}
}
else
{
lean_dec_ref(v___x_5071_);
lean_del_object(v___x_5061_);
lean_dec_ref(v_ctx_5054_);
goto v___jp_5068_;
}
}
else
{
lean_dec_ref(v___x_5071_);
lean_del_object(v___x_5061_);
lean_dec_ref(v_ctx_5054_);
goto v___jp_5068_;
}
}
else
{
lean_dec_ref(v___x_5071_);
lean_del_object(v___x_5061_);
lean_dec_ref(v_ctx_5054_);
goto v___jp_5068_;
}
}
v___jp_5063_:
{
lean_object* v___x_5065_; lean_object* v_items_5066_; lean_object* v___x_5067_; 
v___x_5065_ = lean_apply_3(v_mkItem_5052_, v_fst_5058_, v_snd_5059_, v___y_5064_);
v_items_5066_ = lean_array_push(v_____s_5057_, v___x_5065_);
v___x_5067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5067_, 0, v_items_5066_);
return v___x_5067_;
}
v___jp_5068_:
{
lean_object* v___x_5069_; 
v___x_5069_ = lean_box(0);
v___y_5064_ = v___x_5069_;
goto v___jp_5063_;
}
v___jp_5072_:
{
lean_object* v_toCommandContextInfo_5075_; lean_object* v___x_5077_; uint8_t v_isShared_5078_; uint8_t v_isSharedCheck_5089_; 
v_toCommandContextInfo_5075_ = lean_ctor_get(v_ctx_5054_, 0);
v_isSharedCheck_5089_ = !lean_is_exclusive(v_ctx_5054_);
if (v_isSharedCheck_5089_ == 0)
{
lean_object* v_unused_5090_; lean_object* v_unused_5091_; 
v_unused_5090_ = lean_ctor_get(v_ctx_5054_, 2);
lean_dec(v_unused_5090_);
v_unused_5091_ = lean_ctor_get(v_ctx_5054_, 1);
lean_dec(v_unused_5091_);
v___x_5077_ = v_ctx_5054_;
v_isShared_5078_ = v_isSharedCheck_5089_;
goto v_resetjp_5076_;
}
else
{
lean_inc(v_toCommandContextInfo_5075_);
lean_dec(v_ctx_5054_);
v___x_5077_ = lean_box(0);
v_isShared_5078_ = v_isSharedCheck_5089_;
goto v_resetjp_5076_;
}
v_resetjp_5076_:
{
lean_object* v_fileMap_5079_; lean_object* v___x_5080_; lean_object* v___x_5081_; lean_object* v_range_5083_; 
v_fileMap_5079_ = lean_ctor_get(v_toCommandContextInfo_5075_, 2);
lean_inc_ref_n(v_fileMap_5079_, 2);
lean_dec_ref(v_toCommandContextInfo_5075_);
v___x_5080_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5079_, v___y_5073_);
lean_dec(v___y_5073_);
v___x_5081_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5079_, v___y_5074_);
lean_dec(v___y_5074_);
if (v_isShared_5062_ == 0)
{
lean_ctor_set(v___x_5061_, 1, v___x_5081_);
lean_ctor_set(v___x_5061_, 0, v___x_5080_);
v_range_5083_ = v___x_5061_;
goto v_reusejp_5082_;
}
else
{
lean_object* v_reuseFailAlloc_5088_; 
v_reuseFailAlloc_5088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5088_, 0, v___x_5080_);
lean_ctor_set(v_reuseFailAlloc_5088_, 1, v___x_5081_);
v_range_5083_ = v_reuseFailAlloc_5088_;
goto v_reusejp_5082_;
}
v_reusejp_5082_:
{
lean_object* v___x_5085_; 
lean_inc_ref(v_range_5083_);
if (v_isShared_5078_ == 0)
{
lean_ctor_set(v___x_5077_, 2, v_range_5083_);
lean_ctor_set(v___x_5077_, 1, v_range_5083_);
lean_ctor_set(v___x_5077_, 0, v___x_5071_);
v___x_5085_ = v___x_5077_;
goto v_reusejp_5084_;
}
else
{
lean_object* v_reuseFailAlloc_5087_; 
v_reuseFailAlloc_5087_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5087_, 0, v___x_5071_);
lean_ctor_set(v_reuseFailAlloc_5087_, 1, v_range_5083_);
lean_ctor_set(v_reuseFailAlloc_5087_, 2, v_range_5083_);
v___x_5085_ = v_reuseFailAlloc_5087_;
goto v_reusejp_5084_;
}
v_reusejp_5084_:
{
lean_object* v___x_5086_; 
v___x_5086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5086_, 0, v___x_5085_);
v___y_5064_ = v___x_5086_;
goto v___jp_5063_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0___boxed(lean_object* v_fst_5112_, lean_object* v_caps_5113_, lean_object* v_mkItem_5114_, lean_object* v_stx_5115_, lean_object* v_ctx_5116_, lean_object* v_snd_5117_, lean_object* v_x_5118_, lean_object* v_____s_5119_){
_start:
{
uint8_t v_snd_822__boxed_5120_; lean_object* v_res_5121_; 
v_snd_822__boxed_5120_ = lean_unbox(v_snd_5117_);
v_res_5121_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0(v_fst_5112_, v_caps_5113_, v_mkItem_5114_, v_stx_5115_, v_ctx_5116_, v_snd_822__boxed_5120_, v_x_5118_, v_____s_5119_);
lean_dec(v_stx_5115_);
lean_dec_ref(v_caps_5113_);
lean_dec_ref(v_fst_5112_);
return v_res_5121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg(lean_object* v_inst_5123_, lean_object* v_entries_5124_, lean_object* v_stx_5125_, lean_object* v_caps_5126_, lean_object* v_ctx_5127_, lean_object* v_mkItem_5128_){
_start:
{
lean_object* v_fst_5130_; uint8_t v_snd_5131_; uint8_t v___x_5136_; lean_object* v___x_5137_; 
v___x_5136_ = 0;
v___x_5137_ = l_Lean_Syntax_getSubstring_x3f(v_stx_5125_, v___x_5136_, v___x_5136_);
if (!lean_is_scalar(v___x_5137_))
{
lean_object* v_val_5139_; lean_object* v_str_5140_; lean_object* v_startPos_5141_; lean_object* v_stopPos_5142_; uint8_t v___y_5144_; uint8_t v___x_5146_; 
v_val_5139_ = lean_ctor_get(v___x_5137_, 0);
lean_inc(v_val_5139_);
lean_dec_ref_known(v___x_5137_, 1);
v_str_5140_ = lean_ctor_get(v_val_5139_, 0);
lean_inc_ref(v_str_5140_);
v_startPos_5141_ = lean_ctor_get(v_val_5139_, 1);
lean_inc(v_startPos_5141_);
v_stopPos_5142_ = lean_ctor_get(v_val_5139_, 2);
lean_inc(v_stopPos_5142_);
lean_dec(v_val_5139_);
v___x_5146_ = lean_string_utf8_at_end(v_str_5140_, v_stopPos_5142_);
if (v___x_5146_ == 0)
{
uint32_t v___x_5147_; uint32_t v___x_5148_; uint8_t v___x_5149_; 
v___x_5147_ = lean_string_utf8_get(v_str_5140_, v_stopPos_5142_);
v___x_5148_ = 46;
v___x_5149_ = lean_uint32_dec_eq(v___x_5147_, v___x_5148_);
if (v___x_5149_ == 0)
{
v___y_5144_ = v___x_5149_;
goto v___jp_5143_;
}
else
{
lean_object* v___x_5150_; lean_object* v___x_5151_; lean_object* v___x_5152_; 
v___x_5150_ = lean_string_utf8_extract(v_str_5140_, v_startPos_5141_, v_stopPos_5142_);
lean_dec(v_stopPos_5142_);
lean_dec(v_startPos_5141_);
lean_dec_ref(v_str_5140_);
v___x_5151_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0));
v___x_5152_ = lean_string_append(v___x_5150_, v___x_5151_);
v_fst_5130_ = v___x_5152_;
v_snd_5131_ = v___x_5149_;
goto v___jp_5129_;
}
}
else
{
v___y_5144_ = v___x_5136_;
goto v___jp_5143_;
}
v___jp_5143_:
{
lean_object* v___x_5145_; 
v___x_5145_ = lean_string_utf8_extract(v_str_5140_, v_startPos_5141_, v_stopPos_5142_);
lean_dec(v_stopPos_5142_);
lean_dec(v_startPos_5141_);
lean_dec_ref(v_str_5140_);
v_fst_5130_ = v___x_5145_;
v_snd_5131_ = v___y_5144_;
goto v___jp_5129_;
}
}
else
{
lean_object* v___x_5138_; 
v___x_5138_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v_fst_5130_ = v___x_5138_;
v_snd_5131_ = v___x_5136_;
goto v___jp_5129_;
}
v___jp_5129_:
{
lean_object* v___x_5132_; lean_object* v___f_5133_; lean_object* v_items_5134_; lean_object* v___x_5135_; 
v___x_5132_ = lean_box(v_snd_5131_);
v___f_5133_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___lam__0___boxed), 8, 6);
lean_closure_set(v___f_5133_, 0, v_fst_5130_);
lean_closure_set(v___f_5133_, 1, v_caps_5126_);
lean_closure_set(v___f_5133_, 2, v_mkItem_5128_);
lean_closure_set(v___f_5133_, 3, v_stx_5125_);
lean_closure_set(v___f_5133_, 4, v_ctx_5127_);
lean_closure_set(v___f_5133_, 5, v___x_5132_);
v_items_5134_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0));
v___x_5135_ = lean_apply_4(v_inst_5123_, lean_box(0), v_entries_5124_, v_items_5134_, v___f_5133_);
return v___x_5135_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion(lean_object* v_Coll_5153_, lean_object* v_00_u03b1_5154_, lean_object* v_inst_5155_, lean_object* v_entries_5156_, lean_object* v_stx_5157_, lean_object* v_caps_5158_, lean_object* v_ctx_5159_, lean_object* v_mkItem_5160_){
_start:
{
lean_object* v___x_5161_; 
v___x_5161_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg(v_inst_5155_, v_entries_5156_, v_stx_5157_, v_caps_5158_, v_ctx_5159_, v_mkItem_5160_);
return v___x_5161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__0(lean_object* v___x_5167_, lean_object* v_completionInfoPos_5168_, lean_object* v_uri_5169_, lean_object* v_pos_5170_, lean_object* v_name_5171_, lean_object* v_decl_5172_, lean_object* v_textEdit_x3f_5173_){
_start:
{
lean_object* v_map_5174_; uint8_t v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; lean_object* v___y_5179_; lean_object* v___x_5193_; 
v_map_5174_ = lean_ctor_get(v___x_5167_, 0);
v___x_5175_ = 1;
lean_inc(v_name_5171_);
v___x_5176_ = l_Lean_Name_toString(v_name_5171_, v___x_5175_);
v___x_5177_ = ((lean_object*)(l_Lean_Server_Completion_optionCompletion___lam__0___closed__0));
v___x_5193_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5174_, v_name_5171_);
lean_dec(v_name_5171_);
if (!lean_is_scalar(v___x_5193_))
{
lean_object* v_val_5195_; 
v_val_5195_ = lean_ctor_get(v___x_5193_, 0);
lean_inc(v_val_5195_);
lean_dec_ref_known(v___x_5193_, 1);
v___y_5179_ = v_val_5195_;
goto v___jp_5178_;
}
else
{
lean_object* v_defValue_5194_; 
v_defValue_5194_ = lean_ctor_get(v_decl_5172_, 2);
lean_inc_ref(v_defValue_5194_);
v___y_5179_ = v_defValue_5194_;
goto v___jp_5178_;
}
v___jp_5178_:
{
lean_object* v_descr_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; lean_object* v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___x_5192_; 
v_descr_5180_ = lean_ctor_get(v_decl_5172_, 3);
lean_inc_ref(v_descr_5180_);
lean_dec_ref(v_decl_5172_);
v___x_5181_ = l_Lean_DataValue_str(v___y_5179_);
v___x_5182_ = lean_string_append(v___x_5177_, v___x_5181_);
lean_dec_ref(v___x_5181_);
v___x_5183_ = ((lean_object*)(l_Lean_Server_Completion_optionCompletion___lam__0___closed__1));
v___x_5184_ = lean_string_append(v___x_5182_, v___x_5183_);
v___x_5185_ = lean_string_append(v___x_5184_, v_descr_5180_);
lean_dec_ref(v_descr_5180_);
v___x_5186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5186_, 0, v___x_5185_);
v___x_5187_ = lean_box(0);
v___x_5188_ = ((lean_object*)(l_Lean_Server_Completion_optionCompletion___lam__0___closed__2));
v___x_5189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5189_, 0, v_completionInfoPos_5168_);
v___x_5190_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5190_, 0, v_uri_5169_);
lean_ctor_set(v___x_5190_, 1, v_pos_5170_);
lean_ctor_set(v___x_5190_, 2, v___x_5189_);
lean_ctor_set(v___x_5190_, 3, v___x_5187_);
v___x_5191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5191_, 0, v___x_5190_);
v___x_5192_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_5192_, 0, v___x_5176_);
lean_ctor_set(v___x_5192_, 1, v___x_5186_);
lean_ctor_set(v___x_5192_, 2, v___x_5187_);
lean_ctor_set(v___x_5192_, 3, v___x_5188_);
lean_ctor_set(v___x_5192_, 4, v_textEdit_x3f_5173_);
lean_ctor_set(v___x_5192_, 5, v___x_5187_);
lean_ctor_set(v___x_5192_, 6, v___x_5191_);
lean_ctor_set(v___x_5192_, 7, v___x_5187_);
return v___x_5192_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__0___boxed(lean_object* v___x_5196_, lean_object* v_completionInfoPos_5197_, lean_object* v_uri_5198_, lean_object* v_pos_5199_, lean_object* v_name_5200_, lean_object* v_decl_5201_, lean_object* v_textEdit_x3f_5202_){
_start:
{
lean_object* v_res_5203_; 
v_res_5203_ = l_Lean_Server_Completion_optionCompletion___lam__0(v___x_5196_, v_completionInfoPos_5197_, v_uri_5198_, v_pos_5199_, v_name_5200_, v_decl_5201_, v_textEdit_x3f_5202_);
lean_dec_ref(v___x_5196_);
return v_res_5203_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(lean_object* v_mkItem_5204_, lean_object* v_stx_5205_, lean_object* v_ctx_5206_, uint8_t v_snd_5207_, lean_object* v_fst_5208_, lean_object* v_caps_5209_, lean_object* v_init_5210_, lean_object* v_x_5211_){
_start:
{
if (!lean_is_scalar(v_x_5211_))
{
lean_object* v_k_5212_; lean_object* v_v_5213_; lean_object* v_l_5214_; lean_object* v_r_5215_; lean_object* v___x_5216_; lean_object* v_a_5217_; lean_object* v___x_5219_; uint8_t v_isShared_5220_; uint8_t v_isSharedCheck_5261_; 
v_k_5212_ = lean_ctor_get(v_x_5211_, 1);
lean_inc(v_k_5212_);
v_v_5213_ = lean_ctor_get(v_x_5211_, 2);
lean_inc(v_v_5213_);
v_l_5214_ = lean_ctor_get(v_x_5211_, 3);
lean_inc(v_l_5214_);
v_r_5215_ = lean_ctor_get(v_x_5211_, 4);
lean_inc(v_r_5215_);
lean_dec_ref_known(v_x_5211_, 5);
lean_inc_ref(v_ctx_5206_);
lean_inc_ref(v_mkItem_5204_);
v___x_5216_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(v_mkItem_5204_, v_stx_5205_, v_ctx_5206_, v_snd_5207_, v_fst_5208_, v_caps_5209_, v_init_5210_, v_l_5214_);
v_a_5217_ = lean_ctor_get(v___x_5216_, 0);
v_isSharedCheck_5261_ = !lean_is_exclusive(v___x_5216_);
if (v_isSharedCheck_5261_ == 0)
{
v___x_5219_ = v___x_5216_;
v_isShared_5220_ = v_isSharedCheck_5261_;
goto v_resetjp_5218_;
}
else
{
lean_inc(v_a_5217_);
lean_dec(v___x_5216_);
v___x_5219_ = lean_box(0);
v_isShared_5220_ = v_isSharedCheck_5261_;
goto v_resetjp_5218_;
}
v_resetjp_5218_:
{
lean_object* v___y_5222_; uint8_t v___x_5228_; lean_object* v___x_5229_; lean_object* v___y_5231_; lean_object* v___y_5232_; uint8_t v___x_5242_; 
v___x_5228_ = 1;
lean_inc(v_k_5212_);
v___x_5229_ = l_Lean_Name_toString(v_k_5212_, v___x_5228_);
v___x_5242_ = l_Lean_String_charactersIn(v_fst_5208_, v___x_5229_);
if (v___x_5242_ == 0)
{
lean_dec_ref(v___x_5229_);
lean_del_object(v___x_5219_);
lean_dec(v_v_5213_);
lean_dec(v_k_5212_);
v_init_5210_ = v_a_5217_;
v_x_5211_ = v_r_5215_;
goto _start;
}
else
{
lean_object* v_textDocument_x3f_5244_; 
v_textDocument_x3f_5244_ = lean_ctor_get(v_caps_5209_, 0);
if (!lean_is_scalar(v_textDocument_x3f_5244_))
{
lean_object* v_val_5245_; lean_object* v_completion_x3f_5246_; 
v_val_5245_ = lean_ctor_get(v_textDocument_x3f_5244_, 0);
v_completion_x3f_5246_ = lean_ctor_get(v_val_5245_, 0);
if (!lean_is_scalar(v_completion_x3f_5246_))
{
lean_object* v_val_5247_; 
v_val_5247_ = lean_ctor_get(v_completion_x3f_5246_, 0);
if (!lean_is_scalar(v_val_5247_))
{
lean_object* v_val_5248_; 
v_val_5248_ = lean_ctor_get(v_val_5247_, 0);
if (!lean_is_scalar(v_val_5248_))
{
lean_object* v_val_5249_; uint8_t v___x_5250_; 
v_val_5249_ = lean_ctor_get(v_val_5248_, 0);
v___x_5250_ = lean_unbox(v_val_5249_);
if (v___x_5250_ == 0)
{
lean_dec_ref(v___x_5229_);
lean_del_object(v___x_5219_);
goto v___jp_5226_;
}
else
{
uint8_t v___x_5251_; lean_object* v___x_5252_; 
v___x_5251_ = 0;
v___x_5252_ = l_Lean_Syntax_getRange_x3f(v_stx_5205_, v___x_5251_);
if (lean_obj_tag(v___x_5252_) == 1)
{
lean_object* v_val_5253_; 
v_val_5253_ = lean_ctor_get(v___x_5252_, 0);
lean_inc(v_val_5253_);
lean_dec_ref_known(v___x_5252_, 1);
if (v_snd_5207_ == 0)
{
lean_object* v_start_5254_; lean_object* v_stop_5255_; 
v_start_5254_ = lean_ctor_get(v_val_5253_, 0);
lean_inc(v_start_5254_);
v_stop_5255_ = lean_ctor_get(v_val_5253_, 1);
lean_inc(v_stop_5255_);
lean_dec(v_val_5253_);
v___y_5231_ = v_start_5254_;
v___y_5232_ = v_stop_5255_;
goto v___jp_5230_;
}
else
{
lean_object* v_start_5256_; lean_object* v_stop_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; 
v_start_5256_ = lean_ctor_get(v_val_5253_, 0);
lean_inc(v_start_5256_);
v_stop_5257_ = lean_ctor_get(v_val_5253_, 1);
lean_inc(v_stop_5257_);
lean_dec(v_val_5253_);
v___x_5258_ = lean_unsigned_to_nat(1u);
v___x_5259_ = lean_nat_add(v_stop_5257_, v___x_5258_);
lean_dec(v_stop_5257_);
v___y_5231_ = v_start_5256_;
v___y_5232_ = v___x_5259_;
goto v___jp_5230_;
}
}
else
{
lean_object* v___x_5260_; 
lean_dec(v___x_5252_);
lean_dec_ref(v___x_5229_);
lean_del_object(v___x_5219_);
v___x_5260_ = lean_box(0);
v___y_5222_ = v___x_5260_;
goto v___jp_5221_;
}
}
}
else
{
lean_dec_ref(v___x_5229_);
lean_del_object(v___x_5219_);
goto v___jp_5226_;
}
}
else
{
lean_dec_ref(v___x_5229_);
lean_del_object(v___x_5219_);
goto v___jp_5226_;
}
}
else
{
lean_dec_ref(v___x_5229_);
lean_del_object(v___x_5219_);
goto v___jp_5226_;
}
}
else
{
lean_dec_ref(v___x_5229_);
lean_del_object(v___x_5219_);
goto v___jp_5226_;
}
}
v___jp_5221_:
{
lean_object* v___x_5223_; lean_object* v_items_5224_; 
lean_inc_ref(v_mkItem_5204_);
v___x_5223_ = lean_apply_3(v_mkItem_5204_, v_k_5212_, v_v_5213_, v___y_5222_);
v_items_5224_ = lean_array_push(v_a_5217_, v___x_5223_);
v_init_5210_ = v_items_5224_;
v_x_5211_ = v_r_5215_;
goto _start;
}
v___jp_5226_:
{
lean_object* v___x_5227_; 
v___x_5227_ = lean_box(0);
v___y_5222_ = v___x_5227_;
goto v___jp_5221_;
}
v___jp_5230_:
{
lean_object* v_toCommandContextInfo_5233_; lean_object* v_fileMap_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v_range_5237_; lean_object* v___x_5238_; lean_object* v___x_5240_; 
v_toCommandContextInfo_5233_ = lean_ctor_get(v_ctx_5206_, 0);
v_fileMap_5234_ = lean_ctor_get(v_toCommandContextInfo_5233_, 2);
lean_inc_ref_n(v_fileMap_5234_, 2);
v___x_5235_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5234_, v___y_5231_);
lean_dec(v___y_5231_);
v___x_5236_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5234_, v___y_5232_);
lean_dec(v___y_5232_);
v_range_5237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_range_5237_, 0, v___x_5235_);
lean_ctor_set(v_range_5237_, 1, v___x_5236_);
lean_inc_ref(v_range_5237_);
v___x_5238_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5238_, 0, v___x_5229_);
lean_ctor_set(v___x_5238_, 1, v_range_5237_);
lean_ctor_set(v___x_5238_, 2, v_range_5237_);
if (v_isShared_5220_ == 0)
{
lean_ctor_set(v___x_5219_, 0, v___x_5238_);
v___x_5240_ = v___x_5219_;
goto v_reusejp_5239_;
}
else
{
lean_object* v_reuseFailAlloc_5241_; 
v_reuseFailAlloc_5241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5241_, 0, v___x_5238_);
v___x_5240_ = v_reuseFailAlloc_5241_;
goto v_reusejp_5239_;
}
v_reusejp_5239_:
{
v___y_5222_ = v___x_5240_;
goto v___jp_5221_;
}
}
}
}
else
{
lean_object* v___x_5262_; 
lean_dec_ref(v_ctx_5206_);
lean_dec_ref(v_mkItem_5204_);
v___x_5262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5262_, 0, v_init_5210_);
return v___x_5262_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0___boxed(lean_object* v_mkItem_5263_, lean_object* v_stx_5264_, lean_object* v_ctx_5265_, lean_object* v_snd_5266_, lean_object* v_fst_5267_, lean_object* v_caps_5268_, lean_object* v_init_5269_, lean_object* v_x_5270_){
_start:
{
uint8_t v_snd_1263__boxed_5271_; lean_object* v_res_5272_; 
v_snd_1263__boxed_5271_ = lean_unbox(v_snd_5266_);
v_res_5272_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(v_mkItem_5263_, v_stx_5264_, v_ctx_5265_, v_snd_1263__boxed_5271_, v_fst_5267_, v_caps_5268_, v_init_5269_, v_x_5270_);
lean_dec_ref(v_caps_5268_);
lean_dec_ref(v_fst_5267_);
lean_dec(v_stx_5264_);
return v_res_5272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0(lean_object* v_entries_5273_, lean_object* v_stx_5274_, lean_object* v_caps_5275_, lean_object* v_ctx_5276_, lean_object* v_mkItem_5277_){
_start:
{
lean_object* v_fst_5279_; uint8_t v_snd_5280_; uint8_t v___x_5284_; lean_object* v___x_5285_; 
v___x_5284_ = 0;
v___x_5285_ = l_Lean_Syntax_getSubstring_x3f(v_stx_5274_, v___x_5284_, v___x_5284_);
if (!lean_is_scalar(v___x_5285_))
{
lean_object* v_val_5287_; lean_object* v_str_5288_; lean_object* v_startPos_5289_; lean_object* v_stopPos_5290_; uint8_t v___y_5292_; uint8_t v___x_5294_; 
v_val_5287_ = lean_ctor_get(v___x_5285_, 0);
lean_inc(v_val_5287_);
lean_dec_ref_known(v___x_5285_, 1);
v_str_5288_ = lean_ctor_get(v_val_5287_, 0);
lean_inc_ref(v_str_5288_);
v_startPos_5289_ = lean_ctor_get(v_val_5287_, 1);
lean_inc(v_startPos_5289_);
v_stopPos_5290_ = lean_ctor_get(v_val_5287_, 2);
lean_inc(v_stopPos_5290_);
lean_dec(v_val_5287_);
v___x_5294_ = lean_string_utf8_at_end(v_str_5288_, v_stopPos_5290_);
if (v___x_5294_ == 0)
{
uint32_t v___x_5295_; uint32_t v___x_5296_; uint8_t v___x_5297_; 
v___x_5295_ = lean_string_utf8_get(v_str_5288_, v_stopPos_5290_);
v___x_5296_ = 46;
v___x_5297_ = lean_uint32_dec_eq(v___x_5295_, v___x_5296_);
if (v___x_5297_ == 0)
{
v___y_5292_ = v___x_5297_;
goto v___jp_5291_;
}
else
{
lean_object* v___x_5298_; lean_object* v___x_5299_; lean_object* v___x_5300_; 
v___x_5298_ = lean_string_utf8_extract(v_str_5288_, v_startPos_5289_, v_stopPos_5290_);
lean_dec(v_stopPos_5290_);
lean_dec(v_startPos_5289_);
lean_dec_ref(v_str_5288_);
v___x_5299_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0));
v___x_5300_ = lean_string_append(v___x_5298_, v___x_5299_);
v_fst_5279_ = v___x_5300_;
v_snd_5280_ = v___x_5297_;
goto v___jp_5278_;
}
}
else
{
v___y_5292_ = v___x_5284_;
goto v___jp_5291_;
}
v___jp_5291_:
{
lean_object* v___x_5293_; 
v___x_5293_ = lean_string_utf8_extract(v_str_5288_, v_startPos_5289_, v_stopPos_5290_);
lean_dec(v_stopPos_5290_);
lean_dec(v_startPos_5289_);
lean_dec_ref(v_str_5288_);
v_fst_5279_ = v___x_5293_;
v_snd_5280_ = v___y_5292_;
goto v___jp_5278_;
}
}
else
{
lean_object* v___x_5286_; 
v___x_5286_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v_fst_5279_ = v___x_5286_;
v_snd_5280_ = v___x_5284_;
goto v___jp_5278_;
}
v___jp_5278_:
{
lean_object* v_items_5281_; lean_object* v___x_5282_; lean_object* v_a_5283_; 
v_items_5281_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0));
v___x_5282_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0_spec__0(v_mkItem_5277_, v_stx_5274_, v_ctx_5276_, v_snd_5280_, v_fst_5279_, v_caps_5275_, v_items_5281_, v_entries_5273_);
lean_dec_ref(v_fst_5279_);
v_a_5283_ = lean_ctor_get(v___x_5282_, 0);
lean_inc(v_a_5283_);
lean_dec_ref(v___x_5282_);
return v_a_5283_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0___boxed(lean_object* v_entries_5301_, lean_object* v_stx_5302_, lean_object* v_caps_5303_, lean_object* v_ctx_5304_, lean_object* v_mkItem_5305_){
_start:
{
lean_object* v_res_5306_; 
v_res_5306_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0(v_entries_5301_, v_stx_5302_, v_caps_5303_, v_ctx_5304_, v_mkItem_5305_);
lean_dec_ref(v_caps_5303_);
lean_dec(v_stx_5302_);
return v_res_5306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_optionCompletion___lam__1(lean_object* v_completionInfoPos_5307_, lean_object* v_uri_5308_, lean_object* v_pos_5309_, lean_object* v_stx_5310_, lean_object* v_caps_5311_, lean_object* v_ctx_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_){
_start:
{
lean_object* v_ref_5318_; lean_object* v___y_5319_; uint8_t v___y_5320_; 
v_ref_5318_ = lean_ctor_get(v___y_5315_, 2);
{
struct lean_results_1 _res = l_Lean_getOptionDecls();
v___y_5319_ = _res.v0;
v___y_5320_ = _res.v1;
}
if (v___y_5320_ == 0)
{
lean_object* v___x_5321_; lean_object* v___f_5322_; lean_object* v___x_5323_; lean_object* v___x_5324_; lean_object* v___x_5325_; uint8_t v_tag_5326_; 
v___x_5321_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5315_);
v___f_5322_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_optionCompletion___lam__0___boxed), 7, 4);
lean_closure_set(v___f_5322_, 0, v___x_5321_);
lean_closure_set(v___f_5322_, 1, v_completionInfoPos_5307_);
lean_closure_set(v___f_5322_, 2, v_uri_5308_);
lean_closure_set(v___f_5322_, 3, v_pos_5309_);
v___x_5323_ = lean_unsigned_to_nat(1u);
v___x_5324_ = l_Lean_Syntax_getArg(v_stx_5310_, v___x_5323_);
v___x_5325_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_optionCompletion_spec__0(v___y_5319_, v___x_5324_, v_caps_5311_, v_ctx_5312_, v___f_5322_);
lean_dec(v___x_5324_);
v_tag_5326_ = 0;
struct lean_results_1 _res = {v___x_5325_, v_tag_5326_};
return _res;
}
else
{
lean_object* v___x_5327_; lean_object* v___x_5328_; lean_object* v___x_5329_; lean_object* v___x_5330_; uint8_t v_tag_5331_; 
lean_dec_ref(v_ctx_5312_);
lean_dec_ref(v_pos_5309_);
lean_dec_ref(v_uri_5308_);
lean_dec(v_completionInfoPos_5307_);
v___x_5327_ = lean_io_error_to_string(v___y_5319_);
v___x_5328_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5328_, 0, v___x_5327_);
v___x_5329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5329_, 0, v___x_5328_);
lean_inc(v_ref_5318_);
v___x_5330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5330_, 0, v_ref_5318_);
lean_ctor_set(v___x_5330_, 1, v___x_5329_);
v_tag_5331_ = 1;
struct lean_results_1 _res = {v___x_5330_, v_tag_5331_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___lam__1___boxed(lean_object* v_completionInfoPos_5332_, lean_object* v_uri_5333_, lean_object* v_pos_5334_, lean_object* v_stx_5335_, lean_object* v_caps_5336_, lean_object* v_ctx_5337_, lean_object* v___y_5338_, lean_object* v___y_5339_, lean_object* v___y_5340_, lean_object* v___y_5341_, lean_object* v___y_5342_){
_start:
{
lean_object* v_res_5343_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_optionCompletion___lam__1(v_completionInfoPos_5332_, v_uri_5333_, v_pos_5334_, v_stx_5335_, v_caps_5336_, v_ctx_5337_, v___y_5338_, v___y_5339_, v___y_5340_, v___y_5341_);
v_res_5343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5343_, 0, _res.v0);
}
lean_dec(v___y_5341_);
lean_dec_ref(v___y_5340_);
lean_dec(v___y_5339_);
lean_dec_ref(v___y_5338_);
lean_dec_ref(v_caps_5336_);
lean_dec(v_stx_5335_);
return v_res_5343_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__0(void){
_start:
{
lean_object* v___x_5344_; 
v___x_5344_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_5344_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__1(void){
_start:
{
lean_object* v___x_5345_; lean_object* v___x_5346_; 
v___x_5345_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__0, &l_Lean_Server_Completion_optionCompletion___closed__0_once, _init_l_Lean_Server_Completion_optionCompletion___closed__0);
v___x_5346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5346_, 0, v___x_5345_);
return v___x_5346_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__2(void){
_start:
{
lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5349_; 
v___x_5347_ = lean_unsigned_to_nat(32u);
v___x_5348_ = lean_mk_empty_array_with_capacity(v___x_5347_);
v___x_5349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5349_, 0, v___x_5348_);
return v___x_5349_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__3(void){
_start:
{
size_t v___x_5350_; lean_object* v___x_5351_; lean_object* v___x_5352_; lean_object* v___x_5353_; lean_object* v___x_5354_; lean_object* v___x_5355_; 
v___x_5350_ = ((size_t)5ULL);
v___x_5351_ = lean_unsigned_to_nat(0u);
v___x_5352_ = lean_unsigned_to_nat(32u);
v___x_5353_ = lean_mk_empty_array_with_capacity(v___x_5352_);
v___x_5354_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__2, &l_Lean_Server_Completion_optionCompletion___closed__2_once, _init_l_Lean_Server_Completion_optionCompletion___closed__2);
v___x_5355_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_5355_, 0, v___x_5354_);
lean_ctor_set(v___x_5355_, 1, v___x_5353_);
lean_ctor_set(v___x_5355_, 2, v___x_5351_);
lean_ctor_set(v___x_5355_, 3, v___x_5351_);
lean_ctor_set_usize(v___x_5355_, 4, v___x_5350_);
return v___x_5355_;
}
}
static lean_object* _init_l_Lean_Server_Completion_optionCompletion___closed__4(void){
_start:
{
lean_object* v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; lean_object* v___x_5359_; 
v___x_5356_ = lean_box(1);
v___x_5357_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__3, &l_Lean_Server_Completion_optionCompletion___closed__3_once, _init_l_Lean_Server_Completion_optionCompletion___closed__3);
v___x_5358_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__1, &l_Lean_Server_Completion_optionCompletion___closed__1_once, _init_l_Lean_Server_Completion_optionCompletion___closed__1);
v___x_5359_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5359_, 0, v___x_5358_);
lean_ctor_set(v___x_5359_, 1, v___x_5357_);
lean_ctor_set(v___x_5359_, 2, v___x_5356_);
return v___x_5359_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_optionCompletion(lean_object* v_uri_5360_, lean_object* v_pos_5361_, lean_object* v_completionInfoPos_5362_, lean_object* v_ctx_5363_, lean_object* v_stx_5364_, lean_object* v_caps_5365_){
_start:
{
lean_object* v___f_5367_; lean_object* v___x_5368_; 
lean_inc_ref(v_ctx_5363_);
v___f_5367_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_optionCompletion___lam__1___boxed), 11, 6);
lean_closure_set(v___f_5367_, 0, v_completionInfoPos_5362_);
lean_closure_set(v___f_5367_, 1, v_uri_5360_);
lean_closure_set(v___f_5367_, 2, v_pos_5361_);
lean_closure_set(v___f_5367_, 3, v_stx_5364_);
lean_closure_set(v___f_5367_, 4, v_caps_5365_);
lean_closure_set(v___f_5367_, 5, v_ctx_5363_);
v___x_5368_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__4, &l_Lean_Server_Completion_optionCompletion___closed__4_once, _init_l_Lean_Server_Completion_optionCompletion___closed__4);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_5363_, v___x_5368_, v___f_5367_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_optionCompletion___boxed(lean_object* v_uri_5371_, lean_object* v_pos_5372_, lean_object* v_completionInfoPos_5373_, lean_object* v_ctx_5374_, lean_object* v_stx_5375_, lean_object* v_caps_5376_, lean_object* v_a_5377_){
_start:
{
lean_object* v_res_5378_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_optionCompletion(v_uri_5371_, v_pos_5372_, v_completionInfoPos_5373_, v_ctx_5374_, v_stx_5375_, v_caps_5376_);
v_res_5378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5378_, 0, _res.v0);
}
return v_res_5378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0(lean_object* v_completionInfoPos_5388_, lean_object* v_uri_5389_, lean_object* v_pos_5390_, lean_object* v_name_5391_, lean_object* v_explan_5392_, lean_object* v_textEdit_x3f_5393_){
_start:
{
lean_object* v_metadata_5394_; lean_object* v_removedVersion_x3f_5395_; uint8_t v___x_5396_; lean_object* v___x_5397_; lean_object* v___x_5398_; uint8_t v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v___x_5402_; lean_object* v___x_5403_; lean_object* v___x_5404_; lean_object* v___x_5405_; lean_object* v___x_5406_; lean_object* v___x_5407_; 
v_metadata_5394_ = lean_ctor_get(v_explan_5392_, 1);
v_removedVersion_x3f_5395_ = lean_ctor_get(v_metadata_5394_, 2);
v___x_5396_ = 1;
v___x_5397_ = l_Lean_Name_toString(v_name_5391_, v___x_5396_);
v___x_5398_ = ((lean_object*)(l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__1));
v___x_5399_ = 1;
v___x_5400_ = l_Lean_ErrorExplanation_summaryWithSeverity(v_explan_5392_);
v___x_5401_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5401_, 0, v___x_5400_);
lean_ctor_set_uint8(v___x_5401_, sizeof(void*)*1, v___x_5399_);
v___x_5402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5402_, 0, v___x_5401_);
v___x_5403_ = ((lean_object*)(l_Lean_Server_Completion_optionCompletion___lam__0___closed__2));
v___x_5404_ = lean_box(0);
v___x_5405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5405_, 0, v_completionInfoPos_5388_);
v___x_5406_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5406_, 0, v_uri_5389_);
lean_ctor_set(v___x_5406_, 1, v_pos_5390_);
lean_ctor_set(v___x_5406_, 2, v___x_5405_);
lean_ctor_set(v___x_5406_, 3, v___x_5404_);
v___x_5407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5407_, 0, v___x_5406_);
if (!lean_is_scalar(v_removedVersion_x3f_5395_))
{
lean_object* v___x_5409_; lean_object* v___x_5410_; 
v___x_5409_ = ((lean_object*)(l_Lean_Server_Completion_errorNameCompletion___lam__0___closed__3));
v___x_5410_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_5410_, 0, v___x_5397_);
lean_ctor_set(v___x_5410_, 1, v___x_5398_);
lean_ctor_set(v___x_5410_, 2, v___x_5402_);
lean_ctor_set(v___x_5410_, 3, v___x_5403_);
lean_ctor_set(v___x_5410_, 4, v_textEdit_x3f_5393_);
lean_ctor_set(v___x_5410_, 5, v___x_5404_);
lean_ctor_set(v___x_5410_, 6, v___x_5407_);
lean_ctor_set(v___x_5410_, 7, v___x_5409_);
return v___x_5410_;
}
else
{
lean_object* v___x_5408_; 
v___x_5408_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_5408_, 0, v___x_5397_);
lean_ctor_set(v___x_5408_, 1, v___x_5398_);
lean_ctor_set(v___x_5408_, 2, v___x_5402_);
lean_ctor_set(v___x_5408_, 3, v___x_5403_);
lean_ctor_set(v___x_5408_, 4, v_textEdit_x3f_5393_);
lean_ctor_set(v___x_5408_, 5, v___x_5404_);
lean_ctor_set(v___x_5408_, 6, v___x_5407_);
lean_ctor_set(v___x_5408_, 7, v___x_5404_);
return v___x_5408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__0___boxed(lean_object* v_completionInfoPos_5411_, lean_object* v_uri_5412_, lean_object* v_pos_5413_, lean_object* v_name_5414_, lean_object* v_explan_5415_, lean_object* v_textEdit_x3f_5416_){
_start:
{
lean_object* v_res_5417_; 
v_res_5417_ = l_Lean_Server_Completion_errorNameCompletion___lam__0(v_completionInfoPos_5411_, v_uri_5412_, v_pos_5413_, v_name_5414_, v_explan_5415_, v_textEdit_x3f_5416_);
lean_dec_ref(v_explan_5415_);
return v_res_5417_;
}
}
LEAN_EXPORT uint8_t l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___lam__0(lean_object* v_e_5418_, lean_object* v_e_x27_5419_){
_start:
{
lean_object* v_fst_5420_; lean_object* v_fst_5421_; uint8_t v___x_5422_; lean_object* v___x_5423_; lean_object* v___x_5424_; uint8_t v___x_5425_; 
v_fst_5420_ = lean_ctor_get(v_e_5418_, 0);
lean_inc(v_fst_5420_);
lean_dec_ref(v_e_5418_);
v_fst_5421_ = lean_ctor_get(v_e_x27_5419_, 0);
lean_inc(v_fst_5421_);
lean_dec_ref(v_e_x27_5419_);
v___x_5422_ = 1;
v___x_5423_ = l_Lean_Name_toString(v_fst_5420_, v___x_5422_);
v___x_5424_ = l_Lean_Name_toString(v_fst_5421_, v___x_5422_);
v___x_5425_ = lean_string_dec_lt(v___x_5423_, v___x_5424_);
lean_dec_ref(v___x_5424_);
lean_dec_ref(v___x_5423_);
return v___x_5425_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___lam__0___boxed(lean_object* v_e_5426_, lean_object* v_e_x27_5427_){
_start:
{
uint8_t v_res_5428_; lean_object* v_r_5429_; 
v_res_5428_ = l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___lam__0(v_e_5426_, v_e_x27_5427_);
v_r_5429_ = lean_box(v_res_5428_);
return v_r_5429_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(lean_object* v_init_5430_, lean_object* v_x_5431_){
_start:
{
if (!lean_is_scalar(v_x_5431_))
{
lean_object* v_k_5432_; lean_object* v_v_5433_; lean_object* v_l_5434_; lean_object* v_r_5435_; lean_object* v___x_5436_; lean_object* v___x_5437_; lean_object* v___x_5438_; 
v_k_5432_ = lean_ctor_get(v_x_5431_, 1);
v_v_5433_ = lean_ctor_get(v_x_5431_, 2);
v_l_5434_ = lean_ctor_get(v_x_5431_, 3);
v_r_5435_ = lean_ctor_get(v_x_5431_, 4);
v___x_5436_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(v_init_5430_, v_l_5434_);
lean_inc(v_v_5433_);
lean_inc(v_k_5432_);
v___x_5437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5437_, 0, v_k_5432_);
lean_ctor_set(v___x_5437_, 1, v_v_5433_);
v___x_5438_ = lean_array_push(v___x_5436_, v___x_5437_);
v_init_5430_ = v___x_5438_;
v_x_5431_ = v_r_5435_;
goto _start;
}
else
{
return v_init_5430_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1___boxed(lean_object* v_init_5440_, lean_object* v_x_5441_){
_start:
{
lean_object* v_res_5442_; 
v_res_5442_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(v_init_5440_, v_x_5441_);
lean_dec(v_x_5441_);
return v_res_5442_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(uint8_t v___x_5443_, lean_object* v_e_5444_, lean_object* v_e_x27_5445_){
_start:
{
lean_object* v_fst_5446_; lean_object* v_fst_5447_; lean_object* v___x_5448_; lean_object* v___x_5449_; uint8_t v___x_5450_; 
v_fst_5446_ = lean_ctor_get(v_e_5444_, 0);
lean_inc(v_fst_5446_);
lean_dec_ref(v_e_5444_);
v_fst_5447_ = lean_ctor_get(v_e_x27_5445_, 0);
lean_inc(v_fst_5447_);
lean_dec_ref(v_e_x27_5445_);
v___x_5448_ = l_Lean_Name_toString(v_fst_5446_, v___x_5443_);
v___x_5449_ = l_Lean_Name_toString(v_fst_5447_, v___x_5443_);
v___x_5450_ = lean_string_dec_lt(v___x_5448_, v___x_5449_);
lean_dec_ref(v___x_5449_);
lean_dec_ref(v___x_5448_);
return v___x_5450_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v___x_5451_, lean_object* v_e_5452_, lean_object* v_e_x27_5453_){
_start:
{
uint8_t v___x_1396__boxed_5454_; uint8_t v_res_5455_; lean_object* v_r_5456_; 
v___x_1396__boxed_5454_ = lean_unbox(v___x_5451_);
v_res_5455_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_1396__boxed_5454_, v_e_5452_, v_e_x27_5453_);
v_r_5456_ = lean_box(v_res_5455_);
return v_r_5456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(lean_object* v_as_5457_, size_t v_lo_5458_, size_t v_hi_5459_, size_t v_i_5460_, size_t v_k_5461_){
_start:
{
uint8_t v___x_5462_; 
v___x_5462_ = lean_usize_dec_lt(v_k_5461_, v_hi_5459_);
if (v___x_5462_ == 0)
{
uint8_t v___x_5463_; 
v___x_5463_ = lean_usize_dec_eq(v_lo_5458_, v_hi_5459_);
if (v___x_5463_ == 0)
{
lean_object* v_as_5464_; uint8_t v___x_5465_; 
v_as_5464_ = lean_array_uswap(v_as_5457_, v_i_5460_, v_hi_5459_);
v___x_5465_ = lean_usize_dec_le(v_hi_5459_, v_i_5460_);
if (v___x_5465_ == 0)
{
lean_object* v___x_5466_; size_t v___x_5467_; size_t v___x_5468_; 
v___x_5466_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(v_as_5464_, v_lo_5458_, v_i_5460_, v_lo_5458_, v_lo_5458_);
v___x_5467_ = ((size_t)1ULL);
v___x_5468_ = lean_usize_add(v_i_5460_, v___x_5467_);
v_as_5457_ = v___x_5466_;
v_lo_5458_ = v___x_5468_;
v_i_5460_ = v___x_5468_;
v_k_5461_ = v___x_5468_;
goto _start;
}
else
{
return v_as_5464_;
}
}
else
{
return v_as_5457_;
}
}
else
{
lean_object* v___y_5471_; uint8_t v___x_5483_; 
v___x_5483_ = lean_usize_dec_eq(v_k_5461_, v_lo_5458_);
if (v___x_5483_ == 0)
{
v___y_5471_ = v_as_5457_;
goto v___jp_5470_;
}
else
{
size_t v___x_5484_; size_t v___x_5485_; size_t v___x_5486_; size_t v_mid_5487_; lean_object* v___y_5489_; lean_object* v___y_5495_; lean_object* v___x_5500_; lean_object* v___x_5501_; uint8_t v___x_5502_; 
v___x_5484_ = lean_usize_sub(v_hi_5459_, v_lo_5458_);
v___x_5485_ = ((size_t)1ULL);
v___x_5486_ = lean_usize_shift_right(v___x_5484_, v___x_5485_);
v_mid_5487_ = lean_usize_add(v_lo_5458_, v___x_5486_);
v___x_5500_ = lean_array_uget_borrowed(v_as_5457_, v_mid_5487_);
v___x_5501_ = lean_array_uget_borrowed(v_as_5457_, v_lo_5458_);
lean_inc(v___x_5501_);
lean_inc(v___x_5500_);
v___x_5502_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_5462_, v___x_5500_, v___x_5501_);
if (v___x_5502_ == 0)
{
v___y_5495_ = v_as_5457_;
goto v___jp_5494_;
}
else
{
lean_object* v___x_5503_; 
v___x_5503_ = lean_array_uswap(v_as_5457_, v_lo_5458_, v_mid_5487_);
v___y_5495_ = v___x_5503_;
goto v___jp_5494_;
}
v___jp_5488_:
{
lean_object* v___x_5490_; lean_object* v___x_5491_; uint8_t v___x_5492_; 
v___x_5490_ = lean_array_uget_borrowed(v___y_5489_, v_mid_5487_);
v___x_5491_ = lean_array_uget_borrowed(v___y_5489_, v_hi_5459_);
lean_inc(v___x_5491_);
lean_inc(v___x_5490_);
v___x_5492_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_5462_, v___x_5490_, v___x_5491_);
if (v___x_5492_ == 0)
{
v___y_5471_ = v___y_5489_;
goto v___jp_5470_;
}
else
{
lean_object* v___x_5493_; 
v___x_5493_ = lean_array_uswap(v___y_5489_, v_mid_5487_, v_hi_5459_);
v___y_5471_ = v___x_5493_;
goto v___jp_5470_;
}
}
v___jp_5494_:
{
lean_object* v___x_5496_; lean_object* v___x_5497_; uint8_t v___x_5498_; 
v___x_5496_ = lean_array_uget_borrowed(v___y_5495_, v_hi_5459_);
v___x_5497_ = lean_array_uget_borrowed(v___y_5495_, v_lo_5458_);
lean_inc(v___x_5497_);
lean_inc(v___x_5496_);
v___x_5498_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_5462_, v___x_5496_, v___x_5497_);
if (v___x_5498_ == 0)
{
v___y_5489_ = v___y_5495_;
goto v___jp_5488_;
}
else
{
lean_object* v___x_5499_; 
v___x_5499_ = lean_array_uswap(v___y_5495_, v_lo_5458_, v_hi_5459_);
v___y_5489_ = v___x_5499_;
goto v___jp_5488_;
}
}
}
v___jp_5470_:
{
lean_object* v___x_5472_; lean_object* v___x_5473_; uint8_t v___x_5474_; 
v___x_5472_ = lean_array_uget_borrowed(v___y_5471_, v_k_5461_);
v___x_5473_ = lean_array_uget_borrowed(v___y_5471_, v_hi_5459_);
lean_inc(v___x_5473_);
lean_inc(v___x_5472_);
v___x_5474_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___lam__0(v___x_5462_, v___x_5472_, v___x_5473_);
if (v___x_5474_ == 0)
{
size_t v___x_5475_; size_t v___x_5476_; 
v___x_5475_ = ((size_t)1ULL);
v___x_5476_ = lean_usize_add(v_k_5461_, v___x_5475_);
v_as_5457_ = v___y_5471_;
v_k_5461_ = v___x_5476_;
goto _start;
}
else
{
lean_object* v___x_5478_; size_t v___x_5479_; size_t v___x_5480_; size_t v___x_5481_; 
v___x_5478_ = lean_array_uswap(v___y_5471_, v_i_5460_, v_k_5461_);
v___x_5479_ = ((size_t)1ULL);
v___x_5480_ = lean_usize_add(v_i_5460_, v___x_5479_);
v___x_5481_ = lean_usize_add(v_k_5461_, v___x_5479_);
v_as_5457_ = v___x_5478_;
v_i_5460_ = v___x_5480_;
v_k_5461_ = v___x_5481_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg___boxed(lean_object* v_as_5504_, lean_object* v_lo_5505_, lean_object* v_hi_5506_, lean_object* v_i_5507_, lean_object* v_k_5508_){
_start:
{
size_t v_lo_boxed_5509_; size_t v_hi_boxed_5510_; size_t v_i_boxed_5511_; size_t v_k_boxed_5512_; lean_object* v_res_5513_; 
v_lo_boxed_5509_ = lean_unbox_usize(v_lo_5505_);
lean_dec(v_lo_5505_);
v_hi_boxed_5510_ = lean_unbox_usize(v_hi_5506_);
lean_dec(v_hi_5506_);
v_i_boxed_5511_ = lean_unbox_usize(v_i_5507_);
lean_dec(v_i_5507_);
v_k_boxed_5512_ = lean_unbox_usize(v_k_5508_);
lean_dec(v_k_5508_);
v_res_5513_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(v_as_5504_, v_lo_boxed_5509_, v_hi_boxed_5510_, v_i_boxed_5511_, v_k_boxed_5512_);
return v_res_5513_;
}
}
static lean_object* _init_l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_5515_; lean_object* v___x_5516_; 
v___x_5515_ = lean_box(1);
v___x_5516_ = lean_thunk_pure(v___x_5515_);
return v___x_5516_;
}
}
static lean_object* _init_l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_5517_; lean_object* v___x_5518_; lean_object* v___x_5519_; 
v___x_5517_ = lean_obj_once(&l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__1, &l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__1_once, _init_l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__1);
v___x_5518_ = lean_box(0);
v___x_5519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5519_, 0, v___x_5518_);
lean_ctor_set(v___x_5519_, 1, v___x_5517_);
return v___x_5519_;
}
}
static lean_object* _init_l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_5520_; lean_object* v___x_5521_; 
v___x_5520_ = lean_obj_once(&l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__2, &l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__2_once, _init_l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__2);
v___x_5521_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_5520_);
return v___x_5521_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(lean_object* v___y_5524_){
_start:
{
lean_object* v___f_5526_; lean_object* v___x_5527_; lean_object* v_env_5528_; lean_object* v___x_5529_; lean_object* v_toEnvExtension_5530_; lean_object* v_asyncMode_5531_; lean_object* v___x_5532_; uint8_t v___x_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; lean_object* v_state_5536_; lean_object* v_snd_5537_; lean_object* v___x_5538_; lean_object* v___x_5539_; lean_object* v___x_5540_; lean_object* v___x_5541_; lean_object* v___x_5542_; lean_object* v___y_5544_; lean_object* v___y_5545_; uint8_t v___x_5555_; 
v___f_5526_ = ((lean_object*)(l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__0));
v___x_5527_ = lean_st_ref_get(v___y_5524_);
v_env_5528_ = lean_ctor_get(v___x_5527_, 0);
lean_inc_ref(v_env_5528_);
lean_dec(v___x_5527_);
v___x_5529_ = l_Lean_errorExplanationExt;
v_toEnvExtension_5530_ = lean_ctor_get(v___x_5529_, 0);
v_asyncMode_5531_ = lean_ctor_get(v_toEnvExtension_5530_, 2);
v___x_5532_ = lean_box(0);
v___x_5533_ = 0;
v___x_5534_ = lean_obj_once(&l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__3, &l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__3_once, _init_l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__3);
v___x_5535_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5534_, v_toEnvExtension_5530_, v_env_5528_, v_asyncMode_5531_, v___x_5532_, v___x_5533_);
lean_dec_ref(v_env_5528_);
v_state_5536_ = lean_ctor_get(v___x_5535_, 1);
lean_inc(v_state_5536_);
lean_dec(v___x_5535_);
v_snd_5537_ = lean_ctor_get(v_state_5536_, 1);
lean_inc(v_snd_5537_);
lean_dec(v_state_5536_);
v___x_5538_ = lean_thunk_get_own(v_snd_5537_);
lean_dec(v_snd_5537_);
v___x_5539_ = lean_unsigned_to_nat(0u);
v___x_5540_ = ((lean_object*)(l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___closed__4));
v___x_5541_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(v___x_5540_, v___x_5538_);
lean_dec(v___x_5538_);
v___x_5542_ = lean_array_get_size(v___x_5541_);
v___x_5555_ = lean_nat_dec_eq(v___x_5542_, v___x_5539_);
if (v___x_5555_ == 0)
{
lean_object* v___x_5556_; lean_object* v___x_5557_; lean_object* v___y_5559_; uint8_t v___x_5561_; 
v___x_5556_ = lean_unsigned_to_nat(1u);
v___x_5557_ = lean_nat_sub(v___x_5542_, v___x_5556_);
v___x_5561_ = lean_nat_dec_le(v___x_5539_, v___x_5557_);
if (v___x_5561_ == 0)
{
lean_inc(v___x_5557_);
v___y_5559_ = v___x_5557_;
goto v___jp_5558_;
}
else
{
v___y_5559_ = v___x_5539_;
goto v___jp_5558_;
}
v___jp_5558_:
{
uint8_t v___x_5560_; 
v___x_5560_ = lean_nat_dec_le(v___y_5559_, v___x_5557_);
if (v___x_5560_ == 0)
{
lean_dec(v___x_5557_);
lean_inc(v___y_5559_);
v___y_5544_ = v___y_5559_;
v___y_5545_ = v___y_5559_;
goto v___jp_5543_;
}
else
{
v___y_5544_ = v___y_5559_;
v___y_5545_ = v___x_5557_;
goto v___jp_5543_;
}
}
}
else
{
uint8_t v_tag_5562_; 
v_tag_5562_ = 0;
struct lean_results_1 _res = {v___x_5541_, v_tag_5562_};
return _res;
}
v___jp_5543_:
{
size_t v___x_5546_; lean_object* v___x_5547_; uint8_t v___x_5548_; 
v___x_5546_ = lean_usize_of_nat(v___x_5542_);
v___x_5547_ = lean_usize_to_nat(v___x_5546_);
v___x_5548_ = lean_nat_dec_eq(v___x_5547_, v___x_5542_);
lean_dec(v___x_5547_);
if (v___x_5548_ == 0)
{
lean_object* v___x_5549_; uint8_t v_tag_5550_; 
v___x_5549_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_5526_, v___x_5542_, v___x_5541_, v___y_5544_, v___y_5545_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_5545_);
v_tag_5550_ = 0;
struct lean_results_1 _res = {v___x_5549_, v_tag_5550_};
return _res;
}
else
{
size_t v_lo_5551_; size_t v_hi_5552_; lean_object* v___x_5553_; uint8_t v_tag_5554_; 
v_lo_5551_ = lean_usize_of_nat(v___y_5544_);
lean_dec(v___y_5544_);
v_hi_5552_ = lean_usize_of_nat(v___y_5545_);
lean_dec(v___y_5545_);
v___x_5553_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(v___x_5541_, v_lo_5551_, v_hi_5552_, v_lo_5551_, v_lo_5551_);
v_tag_5554_ = 0;
struct lean_results_1 _res = {v___x_5553_, v_tag_5554_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg___boxed(lean_object* v___y_5563_, lean_object* v___y_5564_){
_start:
{
lean_object* v_res_5565_; 
{
struct lean_results_1 _res = l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(v___y_5563_);
v_res_5565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5565_, 0, _res.v0);
}
lean_dec(v___y_5563_);
return v_res_5565_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3(lean_object* v_mkItem_5566_, lean_object* v_stx_5567_, lean_object* v_ctx_5568_, uint8_t v_snd_5569_, lean_object* v_fst_5570_, lean_object* v_caps_5571_, lean_object* v_as_5572_, size_t v_sz_5573_, size_t v_i_5574_, lean_object* v_b_5575_){
_start:
{
lean_object* v_a_5577_; uint8_t v___x_5581_; 
v___x_5581_ = lean_usize_dec_lt(v_i_5574_, v_sz_5573_);
if (v___x_5581_ == 0)
{
lean_dec_ref(v_ctx_5568_);
lean_dec_ref(v_mkItem_5566_);
return v_b_5575_;
}
else
{
lean_object* v_a_5582_; lean_object* v_fst_5583_; lean_object* v_snd_5584_; lean_object* v___x_5586_; uint8_t v_isShared_5587_; uint8_t v_isSharedCheck_5625_; 
v_a_5582_ = lean_array_uget(v_as_5572_, v_i_5574_);
v_fst_5583_ = lean_ctor_get(v_a_5582_, 0);
v_snd_5584_ = lean_ctor_get(v_a_5582_, 1);
v_isSharedCheck_5625_ = !lean_is_exclusive(v_a_5582_);
if (v_isSharedCheck_5625_ == 0)
{
v___x_5586_ = v_a_5582_;
v_isShared_5587_ = v_isSharedCheck_5625_;
goto v_resetjp_5585_;
}
else
{
lean_inc(v_snd_5584_);
lean_inc(v_fst_5583_);
lean_dec(v_a_5582_);
v___x_5586_ = lean_box(0);
v_isShared_5587_ = v_isSharedCheck_5625_;
goto v_resetjp_5585_;
}
v_resetjp_5585_:
{
lean_object* v___y_5589_; lean_object* v___x_5594_; lean_object* v___y_5596_; lean_object* v___y_5597_; uint8_t v___x_5607_; 
lean_inc(v_fst_5583_);
v___x_5594_ = l_Lean_Name_toString(v_fst_5583_, v___x_5581_);
v___x_5607_ = l_Lean_String_charactersIn(v_fst_5570_, v___x_5594_);
if (v___x_5607_ == 0)
{
lean_dec_ref(v___x_5594_);
lean_del_object(v___x_5586_);
lean_dec(v_snd_5584_);
lean_dec(v_fst_5583_);
v_a_5577_ = v_b_5575_;
goto v___jp_5576_;
}
else
{
lean_object* v_textDocument_x3f_5608_; 
v_textDocument_x3f_5608_ = lean_ctor_get(v_caps_5571_, 0);
if (!lean_is_scalar(v_textDocument_x3f_5608_))
{
lean_object* v_val_5609_; lean_object* v_completion_x3f_5610_; 
v_val_5609_ = lean_ctor_get(v_textDocument_x3f_5608_, 0);
v_completion_x3f_5610_ = lean_ctor_get(v_val_5609_, 0);
if (!lean_is_scalar(v_completion_x3f_5610_))
{
lean_object* v_val_5611_; 
v_val_5611_ = lean_ctor_get(v_completion_x3f_5610_, 0);
if (!lean_is_scalar(v_val_5611_))
{
lean_object* v_val_5612_; 
v_val_5612_ = lean_ctor_get(v_val_5611_, 0);
if (!lean_is_scalar(v_val_5612_))
{
lean_object* v_val_5613_; uint8_t v___x_5614_; 
v_val_5613_ = lean_ctor_get(v_val_5612_, 0);
v___x_5614_ = lean_unbox(v_val_5613_);
if (v___x_5614_ == 0)
{
lean_dec_ref(v___x_5594_);
lean_del_object(v___x_5586_);
goto v___jp_5592_;
}
else
{
uint8_t v___x_5615_; lean_object* v___x_5616_; 
v___x_5615_ = 0;
v___x_5616_ = l_Lean_Syntax_getRange_x3f(v_stx_5567_, v___x_5615_);
if (lean_obj_tag(v___x_5616_) == 1)
{
lean_object* v_val_5617_; 
v_val_5617_ = lean_ctor_get(v___x_5616_, 0);
lean_inc(v_val_5617_);
lean_dec_ref_known(v___x_5616_, 1);
if (v_snd_5569_ == 0)
{
lean_object* v_start_5618_; lean_object* v_stop_5619_; 
v_start_5618_ = lean_ctor_get(v_val_5617_, 0);
lean_inc(v_start_5618_);
v_stop_5619_ = lean_ctor_get(v_val_5617_, 1);
lean_inc(v_stop_5619_);
lean_dec(v_val_5617_);
v___y_5596_ = v_start_5618_;
v___y_5597_ = v_stop_5619_;
goto v___jp_5595_;
}
else
{
lean_object* v_start_5620_; lean_object* v_stop_5621_; lean_object* v___x_5622_; lean_object* v___x_5623_; 
v_start_5620_ = lean_ctor_get(v_val_5617_, 0);
lean_inc(v_start_5620_);
v_stop_5621_ = lean_ctor_get(v_val_5617_, 1);
lean_inc(v_stop_5621_);
lean_dec(v_val_5617_);
v___x_5622_ = lean_unsigned_to_nat(1u);
v___x_5623_ = lean_nat_add(v_stop_5621_, v___x_5622_);
lean_dec(v_stop_5621_);
v___y_5596_ = v_start_5620_;
v___y_5597_ = v___x_5623_;
goto v___jp_5595_;
}
}
else
{
lean_object* v___x_5624_; 
lean_dec(v___x_5616_);
lean_dec_ref(v___x_5594_);
lean_del_object(v___x_5586_);
v___x_5624_ = lean_box(0);
v___y_5589_ = v___x_5624_;
goto v___jp_5588_;
}
}
}
else
{
lean_dec_ref(v___x_5594_);
lean_del_object(v___x_5586_);
goto v___jp_5592_;
}
}
else
{
lean_dec_ref(v___x_5594_);
lean_del_object(v___x_5586_);
goto v___jp_5592_;
}
}
else
{
lean_dec_ref(v___x_5594_);
lean_del_object(v___x_5586_);
goto v___jp_5592_;
}
}
else
{
lean_dec_ref(v___x_5594_);
lean_del_object(v___x_5586_);
goto v___jp_5592_;
}
}
v___jp_5588_:
{
lean_object* v___x_5590_; lean_object* v_items_5591_; 
lean_inc_ref(v_mkItem_5566_);
v___x_5590_ = lean_apply_3(v_mkItem_5566_, v_fst_5583_, v_snd_5584_, v___y_5589_);
v_items_5591_ = lean_array_push(v_b_5575_, v___x_5590_);
v_a_5577_ = v_items_5591_;
goto v___jp_5576_;
}
v___jp_5592_:
{
lean_object* v___x_5593_; 
v___x_5593_ = lean_box(0);
v___y_5589_ = v___x_5593_;
goto v___jp_5588_;
}
v___jp_5595_:
{
lean_object* v_toCommandContextInfo_5598_; lean_object* v_fileMap_5599_; lean_object* v___x_5600_; lean_object* v___x_5601_; lean_object* v_range_5603_; 
v_toCommandContextInfo_5598_ = lean_ctor_get(v_ctx_5568_, 0);
v_fileMap_5599_ = lean_ctor_get(v_toCommandContextInfo_5598_, 2);
lean_inc_ref_n(v_fileMap_5599_, 2);
v___x_5600_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5599_, v___y_5596_);
lean_dec(v___y_5596_);
v___x_5601_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_5599_, v___y_5597_);
lean_dec(v___y_5597_);
if (v_isShared_5587_ == 0)
{
lean_ctor_set(v___x_5586_, 1, v___x_5601_);
lean_ctor_set(v___x_5586_, 0, v___x_5600_);
v_range_5603_ = v___x_5586_;
goto v_reusejp_5602_;
}
else
{
lean_object* v_reuseFailAlloc_5606_; 
v_reuseFailAlloc_5606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5606_, 0, v___x_5600_);
lean_ctor_set(v_reuseFailAlloc_5606_, 1, v___x_5601_);
v_range_5603_ = v_reuseFailAlloc_5606_;
goto v_reusejp_5602_;
}
v_reusejp_5602_:
{
lean_object* v___x_5604_; lean_object* v___x_5605_; 
lean_inc_ref(v_range_5603_);
v___x_5604_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5604_, 0, v___x_5594_);
lean_ctor_set(v___x_5604_, 1, v_range_5603_);
lean_ctor_set(v___x_5604_, 2, v_range_5603_);
v___x_5605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5605_, 0, v___x_5604_);
v___y_5589_ = v___x_5605_;
goto v___jp_5588_;
}
}
}
}
v___jp_5576_:
{
size_t v___x_5578_; size_t v___x_5579_; 
v___x_5578_ = ((size_t)1ULL);
v___x_5579_ = lean_usize_add(v_i_5574_, v___x_5578_);
v_i_5574_ = v___x_5579_;
v_b_5575_ = v_a_5577_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3___boxed(lean_object* v_mkItem_5626_, lean_object* v_stx_5627_, lean_object* v_ctx_5628_, lean_object* v_snd_5629_, lean_object* v_fst_5630_, lean_object* v_caps_5631_, lean_object* v_as_5632_, lean_object* v_sz_5633_, lean_object* v_i_5634_, lean_object* v_b_5635_){
_start:
{
uint8_t v_snd_1584__boxed_5636_; size_t v_sz_boxed_5637_; size_t v_i_boxed_5638_; lean_object* v_res_5639_; 
v_snd_1584__boxed_5636_ = lean_unbox(v_snd_5629_);
v_sz_boxed_5637_ = lean_unbox_usize(v_sz_5633_);
lean_dec(v_sz_5633_);
v_i_boxed_5638_ = lean_unbox_usize(v_i_5634_);
lean_dec(v_i_5634_);
v_res_5639_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3(v_mkItem_5626_, v_stx_5627_, v_ctx_5628_, v_snd_1584__boxed_5636_, v_fst_5630_, v_caps_5631_, v_as_5632_, v_sz_boxed_5637_, v_i_boxed_5638_, v_b_5635_);
lean_dec_ref(v_as_5632_);
lean_dec_ref(v_caps_5631_);
lean_dec_ref(v_fst_5630_);
lean_dec(v_stx_5627_);
return v_res_5639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1(lean_object* v_entries_5640_, lean_object* v_stx_5641_, lean_object* v_caps_5642_, lean_object* v_ctx_5643_, lean_object* v_mkItem_5644_){
_start:
{
lean_object* v_fst_5646_; uint8_t v_snd_5647_; uint8_t v___x_5652_; lean_object* v___x_5653_; 
v___x_5652_ = 0;
v___x_5653_ = l_Lean_Syntax_getSubstring_x3f(v_stx_5641_, v___x_5652_, v___x_5652_);
if (!lean_is_scalar(v___x_5653_))
{
lean_object* v_val_5655_; lean_object* v_str_5656_; lean_object* v_startPos_5657_; lean_object* v_stopPos_5658_; uint8_t v___y_5660_; uint8_t v___x_5662_; 
v_val_5655_ = lean_ctor_get(v___x_5653_, 0);
lean_inc(v_val_5655_);
lean_dec_ref_known(v___x_5653_, 1);
v_str_5656_ = lean_ctor_get(v_val_5655_, 0);
lean_inc_ref(v_str_5656_);
v_startPos_5657_ = lean_ctor_get(v_val_5655_, 1);
lean_inc(v_startPos_5657_);
v_stopPos_5658_ = lean_ctor_get(v_val_5655_, 2);
lean_inc(v_stopPos_5658_);
lean_dec(v_val_5655_);
v___x_5662_ = lean_string_utf8_at_end(v_str_5656_, v_stopPos_5658_);
if (v___x_5662_ == 0)
{
uint32_t v___x_5663_; uint32_t v___x_5664_; uint8_t v___x_5665_; 
v___x_5663_ = lean_string_utf8_get(v_str_5656_, v_stopPos_5658_);
v___x_5664_ = 46;
v___x_5665_ = lean_uint32_dec_eq(v___x_5663_, v___x_5664_);
if (v___x_5665_ == 0)
{
v___y_5660_ = v___x_5665_;
goto v___jp_5659_;
}
else
{
lean_object* v___x_5666_; lean_object* v___x_5667_; lean_object* v___x_5668_; 
v___x_5666_ = lean_string_utf8_extract(v_str_5656_, v_startPos_5657_, v_stopPos_5658_);
lean_dec(v_stopPos_5658_);
lean_dec(v_startPos_5657_);
lean_dec_ref(v_str_5656_);
v___x_5667_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0));
v___x_5668_ = lean_string_append(v___x_5666_, v___x_5667_);
v_fst_5646_ = v___x_5668_;
v_snd_5647_ = v___x_5665_;
goto v___jp_5645_;
}
}
else
{
v___y_5660_ = v___x_5652_;
goto v___jp_5659_;
}
v___jp_5659_:
{
lean_object* v___x_5661_; 
v___x_5661_ = lean_string_utf8_extract(v_str_5656_, v_startPos_5657_, v_stopPos_5658_);
lean_dec(v_stopPos_5658_);
lean_dec(v_startPos_5657_);
lean_dec_ref(v_str_5656_);
v_fst_5646_ = v___x_5661_;
v_snd_5647_ = v___y_5660_;
goto v___jp_5645_;
}
}
else
{
lean_object* v___x_5654_; 
v___x_5654_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v_fst_5646_ = v___x_5654_;
v_snd_5647_ = v___x_5652_;
goto v___jp_5645_;
}
v___jp_5645_:
{
lean_object* v_items_5648_; size_t v_sz_5649_; size_t v___x_5650_; lean_object* v___x_5651_; 
v_items_5648_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_runM___closed__0));
v_sz_5649_ = lean_array_size(v_entries_5640_);
v___x_5650_ = ((size_t)0ULL);
v___x_5651_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1_spec__3(v_mkItem_5644_, v_stx_5641_, v_ctx_5643_, v_snd_5647_, v_fst_5646_, v_caps_5642_, v_entries_5640_, v_sz_5649_, v___x_5650_, v_items_5648_);
lean_dec_ref(v_fst_5646_);
return v___x_5651_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1___boxed(lean_object* v_entries_5669_, lean_object* v_stx_5670_, lean_object* v_caps_5671_, lean_object* v_ctx_5672_, lean_object* v_mkItem_5673_){
_start:
{
lean_object* v_res_5674_; 
v_res_5674_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1(v_entries_5669_, v_stx_5670_, v_caps_5671_, v_ctx_5672_, v_mkItem_5673_);
lean_dec_ref(v_caps_5671_);
lean_dec(v_stx_5670_);
lean_dec_ref(v_entries_5669_);
return v_res_5674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_errorNameCompletion___lam__1(lean_object* v_partialId_5675_, lean_object* v_caps_5676_, lean_object* v_ctx_5677_, lean_object* v___f_5678_, lean_object* v___y_5679_, lean_object* v___y_5680_, lean_object* v___y_5681_, lean_object* v___y_5682_){
_start:
{
lean_object* v___y_5684_; uint8_t v___y_5685_; lean_object* v___x_5686_; uint8_t v_tag_5687_; 
{
struct lean_results_1 _res = l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(v___y_5682_);
v___y_5684_ = _res.v0;
v___y_5685_ = _res.v1;
}
v___x_5686_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___at___00Lean_Server_Completion_errorNameCompletion_spec__1(v___y_5684_, v_partialId_5675_, v_caps_5676_, v_ctx_5677_, v___f_5678_);
lean_dec(v___y_5684_);
v_tag_5687_ = 0;
struct lean_results_1 _res = {v___x_5686_, v_tag_5687_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___lam__1___boxed(lean_object* v_partialId_5688_, lean_object* v_caps_5689_, lean_object* v_ctx_5690_, lean_object* v___f_5691_, lean_object* v___y_5692_, lean_object* v___y_5693_, lean_object* v___y_5694_, lean_object* v___y_5695_, lean_object* v___y_5696_){
_start:
{
lean_object* v_res_5697_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_errorNameCompletion___lam__1(v_partialId_5688_, v_caps_5689_, v_ctx_5690_, v___f_5691_, v___y_5692_, v___y_5693_, v___y_5694_, v___y_5695_);
v_res_5697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5697_, 0, _res.v0);
}
lean_dec(v___y_5695_);
lean_dec_ref(v___y_5694_);
lean_dec(v___y_5693_);
lean_dec_ref(v___y_5692_);
lean_dec_ref(v_caps_5689_);
lean_dec(v_partialId_5688_);
return v_res_5697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_errorNameCompletion(lean_object* v_uri_5698_, lean_object* v_pos_5699_, lean_object* v_completionInfoPos_5700_, lean_object* v_ctx_5701_, lean_object* v_partialId_5702_, lean_object* v_caps_5703_){
_start:
{
lean_object* v___f_5705_; lean_object* v___f_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v___x_5709_; 
v___f_5705_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_errorNameCompletion___lam__0___boxed), 6, 3);
lean_closure_set(v___f_5705_, 0, v_completionInfoPos_5700_);
lean_closure_set(v___f_5705_, 1, v_uri_5698_);
lean_closure_set(v___f_5705_, 2, v_pos_5699_);
lean_inc_ref(v_ctx_5701_);
v___f_5706_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_errorNameCompletion___lam__1___boxed), 9, 4);
lean_closure_set(v___f_5706_, 0, v_partialId_5702_);
lean_closure_set(v___f_5706_, 1, v_caps_5703_);
lean_closure_set(v___f_5706_, 2, v_ctx_5701_);
lean_closure_set(v___f_5706_, 3, v___f_5705_);
v___x_5707_ = lean_unsigned_to_nat(32u);
v___x_5708_ = lean_mk_empty_array_with_capacity(v___x_5707_);
lean_dec_ref(v___x_5708_);
v___x_5709_ = lean_obj_once(&l_Lean_Server_Completion_optionCompletion___closed__4, &l_Lean_Server_Completion_optionCompletion___closed__4_once, _init_l_Lean_Server_Completion_optionCompletion___closed__4);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_5701_, v___x_5709_, v___f_5706_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_errorNameCompletion___boxed(lean_object* v_uri_5712_, lean_object* v_pos_5713_, lean_object* v_completionInfoPos_5714_, lean_object* v_ctx_5715_, lean_object* v_partialId_5716_, lean_object* v_caps_5717_, lean_object* v_a_5718_){
_start:
{
lean_object* v_res_5719_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_errorNameCompletion(v_uri_5712_, v_pos_5713_, v_completionInfoPos_5714_, v_ctx_5715_, v_partialId_5716_, v_caps_5717_);
v_res_5719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5719_, 0, _res.v0);
}
return v_res_5719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0(lean_object* v___y_5720_, lean_object* v___y_5721_, lean_object* v___y_5722_, lean_object* v___y_5723_){
_start:
{
return l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___redArg(v___y_5723_);
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0___boxed(lean_object* v___y_5727_, lean_object* v___y_5728_, lean_object* v___y_5729_, lean_object* v___y_5730_, lean_object* v___y_5731_){
_start:
{
lean_object* v_res_5732_; 
{
struct lean_results_1 _res = l_Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0(v___y_5727_, v___y_5728_, v___y_5729_, v___y_5730_);
v_res_5732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5732_, 0, _res.v0);
}
lean_dec(v___y_5730_);
lean_dec_ref(v___y_5729_);
lean_dec(v___y_5728_);
lean_dec_ref(v___y_5727_);
return v_res_5732_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0(lean_object* v_init_5733_, lean_object* v_t_5734_){
_start:
{
lean_object* v___x_5735_; 
v___x_5735_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0_spec__1(v_init_5733_, v_t_5734_);
return v___x_5735_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0___boxed(lean_object* v_init_5736_, lean_object* v_t_5737_){
_start:
{
lean_object* v_res_5738_; 
v_res_5738_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__0(v_init_5736_, v_t_5737_);
lean_dec(v_t_5737_);
return v_res_5738_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1(lean_object* v_n_5739_, lean_object* v_as_5740_, size_t v_lo_5741_, size_t v_hi_5742_, size_t v_i_5743_, size_t v_k_5744_, lean_object* v_hli_5745_, lean_object* v_hik_5746_, lean_object* v_hkh_5747_, lean_object* v_hhn_5748_){
_start:
{
lean_object* v___x_5749_; 
v___x_5749_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___redArg(v_as_5740_, v_lo_5741_, v_hi_5742_, v_i_5743_, v_k_5744_);
return v___x_5749_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1___boxed(lean_object* v_n_5750_, lean_object* v_as_5751_, lean_object* v_lo_5752_, lean_object* v_hi_5753_, lean_object* v_i_5754_, lean_object* v_k_5755_, lean_object* v_hli_5756_, lean_object* v_hik_5757_, lean_object* v_hkh_5758_, lean_object* v_hhn_5759_){
_start:
{
size_t v_lo_boxed_5760_; size_t v_hi_boxed_5761_; size_t v_i_boxed_5762_; size_t v_k_boxed_5763_; lean_object* v_res_5764_; 
v_lo_boxed_5760_ = lean_unbox_usize(v_lo_5752_);
lean_dec(v_lo_5752_);
v_hi_boxed_5761_ = lean_unbox_usize(v_hi_5753_);
lean_dec(v_hi_5753_);
v_i_boxed_5762_ = lean_unbox_usize(v_i_5754_);
lean_dec(v_i_5754_);
v_k_boxed_5763_ = lean_unbox_usize(v_k_5755_);
lean_dec(v_k_5755_);
v_res_5764_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanations___at___00Lean_Server_Completion_errorNameCompletion_spec__0_spec__1(v_n_5750_, v_as_5751_, v_lo_boxed_5760_, v_hi_boxed_5761_, v_i_boxed_5762_, v_k_boxed_5763_, v_hli_5756_, v_hik_5757_, v_hkh_5758_, v_hhn_5759_);
lean_dec(v_n_5750_);
return v_res_5764_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0(lean_object* v_completionInfoPos_5765_, lean_object* v_uri_5766_, lean_object* v_pos_5767_, size_t v_sz_5768_, size_t v_i_5769_, lean_object* v_bs_5770_){
_start:
{
uint8_t v___x_5771_; 
v___x_5771_ = lean_usize_dec_lt(v_i_5769_, v_sz_5768_);
if (v___x_5771_ == 0)
{
lean_dec_ref(v_pos_5767_);
lean_dec_ref(v_uri_5766_);
lean_dec(v_completionInfoPos_5765_);
return v_bs_5770_;
}
else
{
lean_object* v_v_5772_; lean_object* v_userName_5773_; lean_object* v_docString_5774_; lean_object* v___x_5775_; lean_object* v_bs_x27_5776_; lean_object* v___x_5777_; lean_object* v___y_5779_; 
v_v_5772_ = lean_array_uget_borrowed(v_bs_5770_, v_i_5769_);
v_userName_5773_ = lean_ctor_get(v_v_5772_, 1);
lean_inc_ref(v_userName_5773_);
v_docString_5774_ = lean_ctor_get(v_v_5772_, 3);
lean_inc(v_docString_5774_);
v___x_5775_ = lean_unsigned_to_nat(0u);
v_bs_x27_5776_ = lean_array_uset(v_bs_5770_, v_i_5769_, v___x_5775_);
v___x_5777_ = lean_box(0);
if (!lean_is_scalar(v_docString_5774_))
{
lean_object* v_val_5789_; lean_object* v___x_5791_; uint8_t v_isShared_5792_; uint8_t v_isSharedCheck_5798_; 
v_val_5789_ = lean_ctor_get(v_docString_5774_, 0);
v_isSharedCheck_5798_ = !lean_is_exclusive(v_docString_5774_);
if (v_isSharedCheck_5798_ == 0)
{
v___x_5791_ = v_docString_5774_;
v_isShared_5792_ = v_isSharedCheck_5798_;
goto v_resetjp_5790_;
}
else
{
lean_inc(v_val_5789_);
lean_dec(v_docString_5774_);
v___x_5791_ = lean_box(0);
v_isShared_5792_ = v_isSharedCheck_5798_;
goto v_resetjp_5790_;
}
v_resetjp_5790_:
{
uint8_t v___x_5793_; lean_object* v___x_5794_; lean_object* v___x_5796_; 
v___x_5793_ = 1;
v___x_5794_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5794_, 0, v_val_5789_);
lean_ctor_set_uint8(v___x_5794_, sizeof(void*)*1, v___x_5793_);
if (v_isShared_5792_ == 0)
{
lean_ctor_set(v___x_5791_, 0, v___x_5794_);
v___x_5796_ = v___x_5791_;
goto v_reusejp_5795_;
}
else
{
lean_object* v_reuseFailAlloc_5797_; 
v_reuseFailAlloc_5797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5797_, 0, v___x_5794_);
v___x_5796_ = v_reuseFailAlloc_5797_;
goto v_reusejp_5795_;
}
v_reusejp_5795_:
{
v___y_5779_ = v___x_5796_;
goto v___jp_5778_;
}
}
}
else
{
v___y_5779_ = v___x_5777_;
goto v___jp_5778_;
}
v___jp_5778_:
{
lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; size_t v___x_5785_; size_t v___x_5786_; lean_object* v___x_5787_; 
v___x_5780_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addKeywordCompletionItem___redArg___closed__2));
lean_inc(v_completionInfoPos_5765_);
v___x_5781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5781_, 0, v_completionInfoPos_5765_);
lean_inc_ref(v_pos_5767_);
lean_inc_ref(v_uri_5766_);
v___x_5782_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5782_, 0, v_uri_5766_);
lean_ctor_set(v___x_5782_, 1, v_pos_5767_);
lean_ctor_set(v___x_5782_, 2, v___x_5781_);
lean_ctor_set(v___x_5782_, 3, v___x_5777_);
v___x_5783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5783_, 0, v___x_5782_);
v___x_5784_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_5784_, 0, v_userName_5773_);
lean_ctor_set(v___x_5784_, 1, v___x_5777_);
lean_ctor_set(v___x_5784_, 2, v___y_5779_);
lean_ctor_set(v___x_5784_, 3, v___x_5780_);
lean_ctor_set(v___x_5784_, 4, v___x_5777_);
lean_ctor_set(v___x_5784_, 5, v___x_5777_);
lean_ctor_set(v___x_5784_, 6, v___x_5783_);
lean_ctor_set(v___x_5784_, 7, v___x_5777_);
v___x_5785_ = ((size_t)1ULL);
v___x_5786_ = lean_usize_add(v_i_5769_, v___x_5785_);
v___x_5787_ = lean_array_uset(v_bs_x27_5776_, v_i_5769_, v___x_5784_);
v_i_5769_ = v___x_5786_;
v_bs_5770_ = v___x_5787_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0___boxed(lean_object* v_completionInfoPos_5799_, lean_object* v_uri_5800_, lean_object* v_pos_5801_, lean_object* v_sz_5802_, lean_object* v_i_5803_, lean_object* v_bs_5804_){
_start:
{
size_t v_sz_boxed_5805_; size_t v_i_boxed_5806_; lean_object* v_res_5807_; 
v_sz_boxed_5805_ = lean_unbox_usize(v_sz_5802_);
lean_dec(v_sz_5802_);
v_i_boxed_5806_ = lean_unbox_usize(v_i_5803_);
lean_dec(v_i_5803_);
v_res_5807_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0(v_completionInfoPos_5799_, v_uri_5800_, v_pos_5801_, v_sz_boxed_5805_, v_i_boxed_5806_, v_bs_5804_);
return v_res_5807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_tacticCompletion___lam__0(uint8_t v___x_5808_, lean_object* v_completionInfoPos_5809_, lean_object* v_uri_5810_, lean_object* v_pos_5811_, lean_object* v___y_5812_, lean_object* v___y_5813_, lean_object* v___y_5814_, lean_object* v___y_5815_){
_start:
{
lean_object* v___y_5817_; uint8_t v___y_5818_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Doc_allTacticDocs(v___x_5808_, v___y_5812_, v___y_5813_, v___y_5814_, v___y_5815_);
v___y_5817_ = _res.v0;
v___y_5818_ = _res.v1;
}
if (v___y_5818_ == 0)
{
size_t v_sz_5819_; size_t v___x_5820_; lean_object* v___x_5821_; uint8_t v_tag_5822_; 
v_sz_5819_ = lean_array_size(v___y_5817_);
v___x_5820_ = ((size_t)0ULL);
v___x_5821_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_tacticCompletion_spec__0(v_completionInfoPos_5809_, v_uri_5810_, v_pos_5811_, v_sz_5819_, v___x_5820_, v___y_5817_);
v_tag_5822_ = 0;
struct lean_results_1 _res = {v___x_5821_, v_tag_5822_};
return _res;
}
else
{
uint8_t v_tag_5823_; 
lean_dec_ref(v_pos_5811_);
lean_dec_ref(v_uri_5810_);
lean_dec(v_completionInfoPos_5809_);
v_tag_5823_ = 1;
struct lean_results_1 _res = {v___y_5817_, v_tag_5823_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___lam__0___boxed(lean_object* v___x_5824_, lean_object* v_completionInfoPos_5825_, lean_object* v_uri_5826_, lean_object* v_pos_5827_, lean_object* v___y_5828_, lean_object* v___y_5829_, lean_object* v___y_5830_, lean_object* v___y_5831_, lean_object* v___y_5832_){
_start:
{
uint8_t v___x_345__boxed_5833_; lean_object* v_res_5834_; 
v___x_345__boxed_5833_ = lean_unbox(v___x_5824_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_tacticCompletion___lam__0(v___x_345__boxed_5833_, v_completionInfoPos_5825_, v_uri_5826_, v_pos_5827_, v___y_5828_, v___y_5829_, v___y_5830_, v___y_5831_);
v_res_5834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5834_, 0, _res.v0);
}
lean_dec(v___y_5831_);
lean_dec_ref(v___y_5830_);
lean_dec(v___y_5829_);
lean_dec_ref(v___y_5828_);
return v_res_5834_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_tacticCompletion(lean_object* v_uri_5835_, lean_object* v_pos_5836_, lean_object* v_completionInfoPos_5837_, lean_object* v_ctx_5838_){
_start:
{
lean_object* v___x_5840_; uint8_t v___x_5841_; lean_object* v___x_5842_; lean_object* v___f_5843_; 
v___x_5840_ = l_Lean_LocalContext_empty;
v___x_5841_ = 0;
v___x_5842_ = lean_box(v___x_5841_);
v___f_5843_ = lean_alloc_closure((void*)(l_Lean_Server_Completion_tacticCompletion___lam__0___boxed), 9, 4);
lean_closure_set(v___f_5843_, 0, v___x_5842_);
lean_closure_set(v___f_5843_, 1, v_completionInfoPos_5837_);
lean_closure_set(v___f_5843_, 2, v_uri_5835_);
lean_closure_set(v___f_5843_, 3, v_pos_5836_);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_5838_, v___x_5840_, v___f_5843_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_tacticCompletion___boxed(lean_object* v_uri_5846_, lean_object* v_pos_5847_, lean_object* v_completionInfoPos_5848_, lean_object* v_ctx_5849_, lean_object* v_a_5850_){
_start:
{
lean_object* v_res_5851_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_tacticCompletion(v_uri_5846_, v_pos_5847_, v_completionInfoPos_5848_, v_ctx_5849_);
v_res_5851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5851_, 0, _res.v0);
}
return v_res_5851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0___redArg(lean_object* v_a_5852_, lean_object* v_b_5853_){
_start:
{
lean_object* v_array_5854_; lean_object* v_start_5855_; lean_object* v_stop_5856_; lean_object* v___x_5858_; uint8_t v_isShared_5859_; uint8_t v_isSharedCheck_5869_; 
v_array_5854_ = lean_ctor_get(v_a_5852_, 0);
v_start_5855_ = lean_ctor_get(v_a_5852_, 1);
v_stop_5856_ = lean_ctor_get(v_a_5852_, 2);
v_isSharedCheck_5869_ = !lean_is_exclusive(v_a_5852_);
if (v_isSharedCheck_5869_ == 0)
{
v___x_5858_ = v_a_5852_;
v_isShared_5859_ = v_isSharedCheck_5869_;
goto v_resetjp_5857_;
}
else
{
lean_inc(v_stop_5856_);
lean_inc(v_start_5855_);
lean_inc(v_array_5854_);
lean_dec(v_a_5852_);
v___x_5858_ = lean_box(0);
v_isShared_5859_ = v_isSharedCheck_5869_;
goto v_resetjp_5857_;
}
v_resetjp_5857_:
{
uint8_t v___x_5860_; 
v___x_5860_ = lean_nat_dec_lt(v_start_5855_, v_stop_5856_);
if (v___x_5860_ == 0)
{
lean_del_object(v___x_5858_);
lean_dec(v_stop_5856_);
lean_dec(v_start_5855_);
lean_dec_ref(v_array_5854_);
return v_b_5853_;
}
else
{
lean_object* v___x_5861_; lean_object* v___x_5862_; lean_object* v___x_5864_; 
v___x_5861_ = lean_unsigned_to_nat(1u);
v___x_5862_ = lean_nat_add(v_start_5855_, v___x_5861_);
lean_inc_ref(v_array_5854_);
if (v_isShared_5859_ == 0)
{
lean_ctor_set(v___x_5858_, 1, v___x_5862_);
v___x_5864_ = v___x_5858_;
goto v_reusejp_5863_;
}
else
{
lean_object* v_reuseFailAlloc_5868_; 
v_reuseFailAlloc_5868_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5868_, 0, v_array_5854_);
lean_ctor_set(v_reuseFailAlloc_5868_, 1, v___x_5862_);
lean_ctor_set(v_reuseFailAlloc_5868_, 2, v_stop_5856_);
v___x_5864_ = v_reuseFailAlloc_5868_;
goto v_reusejp_5863_;
}
v_reusejp_5863_:
{
lean_object* v___x_5865_; lean_object* v___x_5866_; 
v___x_5865_ = lean_array_fget(v_array_5854_, v_start_5855_);
lean_dec(v_start_5855_);
lean_dec_ref(v_array_5854_);
v___x_5866_ = lean_array_push(v_b_5853_, v___x_5865_);
v_a_5852_ = v___x_5864_;
v_b_5853_ = v___x_5866_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate(lean_object* v_scopeNames_5872_, lean_object* v_idx_5873_){
_start:
{
lean_object* v___x_5874_; lean_object* v___x_5875_; lean_object* v___x_5876_; lean_object* v___x_5877_; lean_object* v___x_5878_; lean_object* v___x_5879_; lean_object* v___x_5880_; 
v___x_5874_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_trailingDotCompletion___redArg___closed__0));
v___x_5875_ = lean_array_get_size(v_scopeNames_5872_);
v___x_5876_ = l_Array_toSubarray___redArg(v_scopeNames_5872_, v_idx_5873_, v___x_5875_);
v___x_5877_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0));
v___x_5878_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0___redArg(v___x_5876_, v___x_5877_);
v___x_5879_ = lean_array_to_list(v___x_5878_);
v___x_5880_ = l_String_intercalate(v___x_5874_, v___x_5879_);
return v___x_5880_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0(lean_object* v_inst_5881_, lean_object* v_R_5882_, lean_object* v_a_5883_, lean_object* v_b_5884_){
_start:
{
lean_object* v___x_5885_; 
v___x_5885_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate_spec__0___redArg(v_a_5883_, v_b_5884_);
return v___x_5885_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(lean_object* v_upperBound_5886_, lean_object* v_next_5887_, lean_object* v_scopeNames_5888_, lean_object* v_idComponents_5889_, lean_object* v_a_5890_, uint8_t v_b_5891_){
_start:
{
uint8_t v___x_5892_; 
v___x_5892_ = lean_nat_dec_lt(v_a_5890_, v_upperBound_5886_);
if (v___x_5892_ == 0)
{
lean_dec(v_a_5890_);
return v_b_5891_;
}
else
{
uint8_t v___x_5893_; lean_object* v___x_5894_; lean_object* v___x_5895_; uint8_t v___x_5896_; 
v___x_5893_ = 0;
v___x_5894_ = lean_nat_add(v_next_5887_, v_a_5890_);
v___x_5895_ = lean_array_get_size(v_scopeNames_5888_);
v___x_5896_ = lean_nat_dec_lt(v___x_5894_, v___x_5895_);
if (v___x_5896_ == 0)
{
lean_dec(v___x_5894_);
lean_dec(v_a_5890_);
return v___x_5893_;
}
else
{
lean_object* v___x_5897_; lean_object* v___x_5898_; lean_object* v___x_5899_; uint8_t v___x_5900_; 
v___x_5897_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v___x_5898_ = lean_array_fget_borrowed(v_scopeNames_5888_, v___x_5894_);
lean_dec(v___x_5894_);
v___x_5899_ = lean_array_get_borrowed(v___x_5897_, v_idComponents_5889_, v_a_5890_);
v___x_5900_ = lean_string_dec_eq(v___x_5899_, v___x_5898_);
if (v___x_5900_ == 0)
{
lean_dec(v_a_5890_);
return v___x_5893_;
}
else
{
lean_object* v___x_5901_; lean_object* v___x_5902_; 
v___x_5901_ = lean_unsigned_to_nat(1u);
v___x_5902_ = lean_nat_add(v_a_5890_, v___x_5901_);
lean_dec(v_a_5890_);
v_a_5890_ = v___x_5902_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg___boxed(lean_object* v_upperBound_5904_, lean_object* v_next_5905_, lean_object* v_scopeNames_5906_, lean_object* v_idComponents_5907_, lean_object* v_a_5908_, lean_object* v_b_5909_){
_start:
{
uint8_t v_b_boxed_5910_; uint8_t v_res_5911_; lean_object* v_r_5912_; 
v_b_boxed_5910_ = lean_unbox(v_b_5909_);
v_res_5911_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(v_upperBound_5904_, v_next_5905_, v_scopeNames_5906_, v_idComponents_5907_, v_a_5908_, v_b_boxed_5910_);
lean_dec_ref(v_idComponents_5907_);
lean_dec_ref(v_scopeNames_5906_);
lean_dec(v_next_5905_);
lean_dec(v_upperBound_5904_);
v_r_5912_ = lean_box(v_res_5911_);
return v_r_5912_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(lean_object* v_upperBound_5913_, lean_object* v_idComponents_5914_, lean_object* v_scopeNames_5915_, lean_object* v_a_5916_, lean_object* v_b_5917_){
_start:
{
lean_object* v_a_5919_; uint8_t v___x_5923_; 
v___x_5923_ = lean_nat_dec_lt(v_a_5916_, v_upperBound_5913_);
if (v___x_5923_ == 0)
{
lean_dec(v_a_5916_);
lean_dec_ref(v_scopeNames_5915_);
return v_b_5917_;
}
else
{
lean_object* v___x_5924_; lean_object* v___x_5925_; lean_object* v___x_5926_; uint8_t v___x_5927_; 
v___x_5924_ = lean_array_get_size(v_idComponents_5914_);
v___x_5925_ = lean_unsigned_to_nat(1u);
v___x_5926_ = lean_nat_sub(v___x_5924_, v___x_5925_);
v___x_5927_ = lean_nat_dec_lt(v___x_5926_, v___x_5924_);
if (v___x_5927_ == 0)
{
lean_object* v___x_5928_; lean_object* v___x_5929_; 
lean_dec(v___x_5926_);
lean_inc(v_a_5916_);
lean_inc_ref(v_scopeNames_5915_);
v___x_5928_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate(v_scopeNames_5915_, v_a_5916_);
v___x_5929_ = lean_array_push(v_b_5917_, v___x_5928_);
v_a_5919_ = v___x_5929_;
goto v___jp_5918_;
}
else
{
lean_object* v___x_5930_; lean_object* v___x_5931_; lean_object* v___x_5932_; uint8_t v___x_5933_; 
v___x_5930_ = lean_nat_add(v_a_5916_, v___x_5924_);
v___x_5931_ = lean_nat_sub(v___x_5930_, v___x_5925_);
lean_dec(v___x_5930_);
v___x_5932_ = lean_array_get_size(v_scopeNames_5915_);
v___x_5933_ = lean_nat_dec_lt(v___x_5931_, v___x_5932_);
if (v___x_5933_ == 0)
{
lean_dec(v___x_5931_);
lean_dec(v___x_5926_);
v_a_5919_ = v_b_5917_;
goto v___jp_5918_;
}
else
{
lean_object* v___x_5934_; lean_object* v___x_5935_; uint8_t v___x_5936_; 
v___x_5934_ = lean_array_fget_borrowed(v_idComponents_5914_, v___x_5926_);
v___x_5935_ = lean_array_fget_borrowed(v_scopeNames_5915_, v___x_5931_);
v___x_5936_ = l_Lean_String_charactersIn(v___x_5934_, v___x_5935_);
if (v___x_5936_ == 0)
{
lean_dec(v___x_5931_);
lean_dec(v___x_5926_);
v_a_5919_ = v_b_5917_;
goto v___jp_5918_;
}
else
{
lean_object* v___x_5937_; uint8_t v___x_5938_; 
v___x_5937_ = lean_unsigned_to_nat(0u);
v___x_5938_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(v___x_5926_, v_a_5916_, v_scopeNames_5915_, v_idComponents_5914_, v___x_5937_, v___x_5923_);
lean_dec(v___x_5926_);
if (v___x_5938_ == 0)
{
lean_dec(v___x_5931_);
v_a_5919_ = v_b_5917_;
goto v___jp_5918_;
}
else
{
lean_object* v___x_5939_; lean_object* v___x_5940_; 
lean_inc_ref(v_scopeNames_5915_);
v___x_5939_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate(v_scopeNames_5915_, v___x_5931_);
v___x_5940_ = lean_array_push(v_b_5917_, v___x_5939_);
v_a_5919_ = v___x_5940_;
goto v___jp_5918_;
}
}
}
}
}
v___jp_5918_:
{
lean_object* v___x_5920_; lean_object* v___x_5921_; 
v___x_5920_ = lean_unsigned_to_nat(1u);
v___x_5921_ = lean_nat_add(v_a_5916_, v___x_5920_);
lean_dec(v_a_5916_);
v_a_5916_ = v___x_5921_;
v_b_5917_ = v_a_5919_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg___boxed(lean_object* v_upperBound_5941_, lean_object* v_idComponents_5942_, lean_object* v_scopeNames_5943_, lean_object* v_a_5944_, lean_object* v_b_5945_){
_start:
{
lean_object* v_res_5946_; 
v_res_5946_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(v_upperBound_5941_, v_idComponents_5942_, v_scopeNames_5943_, v_a_5944_, v_b_5945_);
lean_dec_ref(v_idComponents_5942_);
lean_dec(v_upperBound_5941_);
return v_res_5946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates(lean_object* v_idComponents_5947_, lean_object* v_scopeNames_5948_){
_start:
{
lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v_r_5951_; lean_object* v___x_5952_; 
v___x_5949_ = lean_unsigned_to_nat(0u);
v___x_5950_ = lean_array_get_size(v_scopeNames_5948_);
v_r_5951_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0));
v___x_5952_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(v___x_5950_, v_idComponents_5947_, v_scopeNames_5948_, v___x_5949_, v_r_5951_);
return v___x_5952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates___boxed(lean_object* v_idComponents_5953_, lean_object* v_scopeNames_5954_){
_start:
{
lean_object* v_res_5955_; 
v_res_5955_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates(v_idComponents_5953_, v_scopeNames_5954_);
lean_dec_ref(v_idComponents_5953_);
return v_res_5955_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0(lean_object* v_upperBound_5956_, lean_object* v_next_5957_, lean_object* v_scopeNames_5958_, lean_object* v_idComponents_5959_, lean_object* v_inst_5960_, lean_object* v_R_5961_, lean_object* v_a_5962_, uint8_t v_b_5963_, lean_object* v_c_5964_){
_start:
{
uint8_t v___x_5965_; 
v___x_5965_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___redArg(v_upperBound_5956_, v_next_5957_, v_scopeNames_5958_, v_idComponents_5959_, v_a_5962_, v_b_5963_);
return v___x_5965_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0___boxed(lean_object* v_upperBound_5966_, lean_object* v_next_5967_, lean_object* v_scopeNames_5968_, lean_object* v_idComponents_5969_, lean_object* v_inst_5970_, lean_object* v_R_5971_, lean_object* v_a_5972_, lean_object* v_b_5973_, lean_object* v_c_5974_){
_start:
{
uint8_t v_b_boxed_5975_; uint8_t v_res_5976_; lean_object* v_r_5977_; 
v_b_boxed_5975_ = lean_unbox(v_b_5973_);
v_res_5976_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__0(v_upperBound_5966_, v_next_5967_, v_scopeNames_5968_, v_idComponents_5969_, v_inst_5970_, v_R_5971_, v_a_5972_, v_b_boxed_5975_, v_c_5974_);
lean_dec_ref(v_idComponents_5969_);
lean_dec_ref(v_scopeNames_5968_);
lean_dec(v_next_5967_);
lean_dec(v_upperBound_5966_);
v_r_5977_ = lean_box(v_res_5976_);
return v_r_5977_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1(lean_object* v_upperBound_5978_, lean_object* v_idComponents_5979_, lean_object* v_scopeNames_5980_, lean_object* v_inst_5981_, lean_object* v_R_5982_, lean_object* v_a_5983_, lean_object* v_b_5984_, lean_object* v_c_5985_){
_start:
{
lean_object* v___x_5986_; 
v___x_5986_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___redArg(v_upperBound_5978_, v_idComponents_5979_, v_scopeNames_5980_, v_a_5983_, v_b_5984_);
return v___x_5986_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1___boxed(lean_object* v_upperBound_5987_, lean_object* v_idComponents_5988_, lean_object* v_scopeNames_5989_, lean_object* v_inst_5990_, lean_object* v_R_5991_, lean_object* v_a_5992_, lean_object* v_b_5993_, lean_object* v_c_5994_){
_start:
{
lean_object* v_res_5995_; 
v_res_5995_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_spec__1(v_upperBound_5987_, v_idComponents_5988_, v_scopeNames_5989_, v_inst_5990_, v_R_5991_, v_a_5992_, v_b_5993_, v_c_5994_);
lean_dec_ref(v_idComponents_5988_);
lean_dec(v_upperBound_5987_);
return v_res_5995_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_Completion_endSectionCompletion___lam__0(lean_object* v_x_5996_){
_start:
{
lean_object* v___x_5997_; lean_object* v___x_5998_; uint8_t v___x_5999_; 
v___x_5997_ = lean_string_utf8_byte_size(v_x_5996_);
v___x_5998_ = lean_unsigned_to_nat(0u);
v___x_5999_ = lean_nat_dec_eq(v___x_5997_, v___x_5998_);
if (v___x_5999_ == 0)
{
uint8_t v___x_6000_; 
v___x_6000_ = 1;
return v___x_6000_;
}
else
{
uint8_t v___x_6001_; 
v___x_6001_ = 0;
return v___x_6001_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion___lam__0___boxed(lean_object* v_x_6002_){
_start:
{
uint8_t v_res_6003_; lean_object* v_r_6004_; 
v_res_6003_ = l_Lean_Server_Completion_endSectionCompletion___lam__0(v_x_6002_);
lean_dec_ref(v_x_6002_);
v_r_6004_ = lean_box(v_res_6003_);
return v_r_6004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1___redArg(lean_object* v_a_6005_, lean_object* v_b_6006_){
_start:
{
lean_object* v_revComponents_6007_; lean_object* v_pos_6008_; lean_object* v___x_6010_; uint8_t v_isShared_6011_; uint8_t v_isSharedCheck_6024_; 
v_revComponents_6007_ = lean_ctor_get(v_a_6005_, 0);
v_pos_6008_ = lean_ctor_get(v_a_6005_, 1);
v_isSharedCheck_6024_ = !lean_is_exclusive(v_a_6005_);
if (v_isSharedCheck_6024_ == 0)
{
v___x_6010_ = v_a_6005_;
v_isShared_6011_ = v_isSharedCheck_6024_;
goto v_resetjp_6009_;
}
else
{
lean_inc(v_pos_6008_);
lean_inc(v_revComponents_6007_);
lean_dec(v_a_6005_);
v___x_6010_ = lean_box(0);
v_isShared_6011_ = v_isSharedCheck_6024_;
goto v_resetjp_6009_;
}
v_resetjp_6009_:
{
lean_object* v_zero_6012_; uint8_t v_isZero_6013_; 
v_zero_6012_ = lean_unsigned_to_nat(0u);
v_isZero_6013_ = lean_nat_dec_eq(v_pos_6008_, v_zero_6012_);
if (v_isZero_6013_ == 1)
{
lean_del_object(v___x_6010_);
lean_dec(v_pos_6008_);
lean_dec_ref(v_revComponents_6007_);
return v_b_6006_;
}
else
{
lean_object* v_one_6014_; lean_object* v_n_6015_; lean_object* v___x_6017_; 
v_one_6014_ = lean_unsigned_to_nat(1u);
v_n_6015_ = lean_nat_sub(v_pos_6008_, v_one_6014_);
lean_dec(v_pos_6008_);
lean_inc(v_n_6015_);
lean_inc_ref(v_revComponents_6007_);
if (v_isShared_6011_ == 0)
{
lean_ctor_set(v___x_6010_, 1, v_n_6015_);
v___x_6017_ = v___x_6010_;
goto v_reusejp_6016_;
}
else
{
lean_object* v_reuseFailAlloc_6023_; 
v_reuseFailAlloc_6023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6023_, 0, v_revComponents_6007_);
lean_ctor_set(v_reuseFailAlloc_6023_, 1, v_n_6015_);
v___x_6017_ = v_reuseFailAlloc_6023_;
goto v_reusejp_6016_;
}
v_reusejp_6016_:
{
lean_object* v___x_6018_; uint8_t v___x_6019_; lean_object* v___x_6020_; lean_object* v___x_6021_; 
v___x_6018_ = lean_array_fget(v_revComponents_6007_, v_n_6015_);
lean_dec(v_n_6015_);
lean_dec_ref(v_revComponents_6007_);
v___x_6019_ = 1;
v___x_6020_ = l_Lean_Name_toString(v___x_6018_, v___x_6019_);
v___x_6021_ = lean_array_push(v_b_6006_, v___x_6020_);
v_a_6005_ = v___x_6017_;
v_b_6006_ = v___x_6021_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0(lean_object* v_completionInfoPos_6025_, lean_object* v_uri_6026_, lean_object* v_pos_6027_, size_t v_sz_6028_, size_t v_i_6029_, lean_object* v_bs_6030_){
_start:
{
uint8_t v___x_6031_; 
v___x_6031_ = lean_usize_dec_lt(v_i_6029_, v_sz_6028_);
if (v___x_6031_ == 0)
{
lean_dec_ref(v_pos_6027_);
lean_dec_ref(v_uri_6026_);
lean_dec(v_completionInfoPos_6025_);
return v_bs_6030_;
}
else
{
lean_object* v_v_6032_; lean_object* v___x_6033_; lean_object* v_bs_x27_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; lean_object* v___x_6040_; size_t v___x_6041_; size_t v___x_6042_; lean_object* v___x_6043_; 
v_v_6032_ = lean_array_uget(v_bs_6030_, v_i_6029_);
v___x_6033_ = lean_unsigned_to_nat(0u);
v_bs_x27_6034_ = lean_array_uset(v_bs_6030_, v_i_6029_, v___x_6033_);
v___x_6035_ = lean_box(0);
v___x_6036_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_addNamespaceCompletionItem___redArg___closed__2));
lean_inc(v_completionInfoPos_6025_);
v___x_6037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6037_, 0, v_completionInfoPos_6025_);
lean_inc_ref(v_pos_6027_);
lean_inc_ref(v_uri_6026_);
v___x_6038_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6038_, 0, v_uri_6026_);
lean_ctor_set(v___x_6038_, 1, v_pos_6027_);
lean_ctor_set(v___x_6038_, 2, v___x_6037_);
lean_ctor_set(v___x_6038_, 3, v___x_6035_);
v___x_6039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6039_, 0, v___x_6038_);
v___x_6040_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_6040_, 0, v_v_6032_);
lean_ctor_set(v___x_6040_, 1, v___x_6035_);
lean_ctor_set(v___x_6040_, 2, v___x_6035_);
lean_ctor_set(v___x_6040_, 3, v___x_6036_);
lean_ctor_set(v___x_6040_, 4, v___x_6035_);
lean_ctor_set(v___x_6040_, 5, v___x_6035_);
lean_ctor_set(v___x_6040_, 6, v___x_6039_);
lean_ctor_set(v___x_6040_, 7, v___x_6035_);
v___x_6041_ = ((size_t)1ULL);
v___x_6042_ = lean_usize_add(v_i_6029_, v___x_6041_);
v___x_6043_ = lean_array_uset(v_bs_x27_6034_, v_i_6029_, v___x_6040_);
v_i_6029_ = v___x_6042_;
v_bs_6030_ = v___x_6043_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0___boxed(lean_object* v_completionInfoPos_6045_, lean_object* v_uri_6046_, lean_object* v_pos_6047_, lean_object* v_sz_6048_, lean_object* v_i_6049_, lean_object* v_bs_6050_){
_start:
{
size_t v_sz_boxed_6051_; size_t v_i_boxed_6052_; lean_object* v_res_6053_; 
v_sz_boxed_6051_ = lean_unbox_usize(v_sz_6048_);
lean_dec(v_sz_6048_);
v_i_boxed_6052_ = lean_unbox_usize(v_i_6049_);
lean_dec(v_i_6049_);
v_res_6053_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0(v_completionInfoPos_6045_, v_uri_6046_, v_pos_6047_, v_sz_boxed_6051_, v_i_boxed_6052_, v_bs_6050_);
return v_res_6053_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_endSectionCompletion(lean_object* v_uri_6055_, lean_object* v_pos_6056_, lean_object* v_completionInfoPos_6057_, lean_object* v_id_x3f_6058_, uint8_t v_danglingDot_6059_, lean_object* v_scopeNames_6060_){
_start:
{
lean_object* v___f_6062_; lean_object* v_idComponents_6064_; lean_object* v___y_6075_; 
v___f_6062_ = ((lean_object*)(l_Lean_Server_Completion_endSectionCompletion___closed__0));
if (!lean_is_scalar(v_id_x3f_6058_))
{
lean_object* v_val_6079_; lean_object* v___x_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; 
v_val_6079_ = lean_ctor_get(v_id_x3f_6058_, 0);
lean_inc(v_val_6079_);
lean_dec_ref_known(v_id_x3f_6058_, 1);
v___x_6080_ = l_Lean_Name_iter(v_val_6079_);
v___x_6081_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0));
v___x_6082_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1___redArg(v___x_6080_, v___x_6081_);
v___y_6075_ = v___x_6082_;
goto v___jp_6074_;
}
else
{
lean_object* v___x_6078_; 
v___x_6078_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates_mkCandidate___closed__0));
v___y_6075_ = v___x_6078_;
goto v___jp_6074_;
}
v___jp_6063_:
{
lean_object* v___x_6065_; lean_object* v___x_6066_; lean_object* v___x_6067_; lean_object* v_scopeNames_6068_; lean_object* v_candidates_6069_; size_t v_sz_6070_; size_t v___x_6071_; lean_object* v___x_6072_; uint8_t v_tag_6073_; 
v___x_6065_ = lean_array_mk(v_scopeNames_6060_);
v___x_6066_ = lean_array_pop(v___x_6065_);
v___x_6067_ = l_Array_takeWhile___redArg(v___f_6062_, v___x_6066_);
lean_dec_ref(v___x_6066_);
v_scopeNames_6068_ = l_Array_reverse___redArg(v___x_6067_);
v_candidates_6069_ = l___private_Lean_Server_Completion_CompletionCollectors_0__Lean_Server_Completion_findEndSectionCompletionCandidates(v_idComponents_6064_, v_scopeNames_6068_);
lean_dec_ref(v_idComponents_6064_);
v_sz_6070_ = lean_array_size(v_candidates_6069_);
v___x_6071_ = ((size_t)0ULL);
v___x_6072_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Completion_endSectionCompletion_spec__0(v_completionInfoPos_6057_, v_uri_6055_, v_pos_6056_, v_sz_6070_, v___x_6071_, v_candidates_6069_);
v_tag_6073_ = 0;
struct lean_results_1 _res = {v___x_6072_, v_tag_6073_};
return _res;
}
v___jp_6074_:
{
if (v_danglingDot_6059_ == 0)
{
v_idComponents_6064_ = v___y_6075_;
goto v___jp_6063_;
}
else
{
lean_object* v___x_6076_; lean_object* v_idComponents_6077_; 
v___x_6076_ = ((lean_object*)(l_Lean_Server_Completion_fieldIdCompletion___closed__0));
v_idComponents_6077_ = lean_array_push(v___y_6075_, v___x_6076_);
v_idComponents_6064_ = v_idComponents_6077_;
goto v___jp_6063_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_endSectionCompletion___boxed(lean_object* v_uri_6083_, lean_object* v_pos_6084_, lean_object* v_completionInfoPos_6085_, lean_object* v_id_x3f_6086_, lean_object* v_danglingDot_6087_, lean_object* v_scopeNames_6088_, lean_object* v_a_6089_){
_start:
{
uint8_t v_danglingDot_boxed_6090_; lean_object* v_res_6091_; 
v_danglingDot_boxed_6090_ = lean_unbox(v_danglingDot_6087_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_endSectionCompletion(v_uri_6083_, v_pos_6084_, v_completionInfoPos_6085_, v_id_x3f_6086_, v_danglingDot_boxed_6090_, v_scopeNames_6088_);
v_res_6091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6091_, 0, _res.v0);
}
return v_res_6091_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1(lean_object* v_inst_6092_, lean_object* v_R_6093_, lean_object* v_a_6094_, lean_object* v_b_6095_){
_start:
{
lean_object* v___x_6096_; 
v___x_6096_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Server_Completion_endSectionCompletion_spec__1___redArg(v_a_6094_, v_b_6095_);
return v___x_6096_;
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
