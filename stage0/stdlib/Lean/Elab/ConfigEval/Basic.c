// Lean compiler output
// Module: Lean.Elab.ConfigEval.Basic
// Imports: public import Lean.Elab.ConfigEval.Types public import Lean.Elab.SyntheticMVars import Lean.Elab.ConfigEval.Util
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
lean_object* l_Lean_stringToMessageData(lean_object*);
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadExceptOfMonadExceptOf___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_instBEqInternalExceptionId_beq(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_instMonadMacroAdapterTermElabM;
extern lean_object* l_Lean_Meta_instMonadMCtxMetaM;
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_instAddErrorMessageContextTermElabM;
lean_object* l_Lean_Elab_Term_elabTermEnsuringType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instantiateMVars___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_logUnassignedUsingErrorInfos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_throwAbortTerm___redArg(lean_object*);
uint8_t l_Lean_Expr_hasSorry(lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(lean_object*);
lean_object* l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_instIteratorLoopIdSearchStep___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pattern_Char_instToForwardSearcherCharDefaultForwardSearcherForallBoolBeq___redArg___lam__0___boxed(lean_object*);
uint8_t l_String_Slice_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_Syntax_identComponents(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint8_t l_Lean_Elab_isAbortExceptionId(lean_object*);
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_Lean_Elab_abortTermExceptionId;
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkCIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesIdent(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addTermInfo_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedFileMap_default;
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Elab_InfoTree_substitute(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l_Lean_Syntax_hasMissing(lean_object*);
uint8_t l_Lean_Syntax_isAtom(lean_object*);
uint8_t l_Lean_Syntax_isMissing(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_LocalContext_empty;
lean_object* l_List_get_x3fInternal___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Name_getString_x21(lean_object*);
struct lean_results_1 l_Lean_Linter_mkReplacementHint___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
extern lean_object* l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Linter_checkDeprecatedAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_appendCore(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermWithRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermWithRef___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermWithRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermWithRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__1;
static const lean_closure_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__2_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__3_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__4_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__5_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__6_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__7_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__8_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__9_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__10;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__11;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__13;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__14;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__16;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__17;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__19;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__20;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__22;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Could not evaluate the expression"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__23 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__23_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__24;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nof type `"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__25 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__25_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__26;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__27 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__27_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__29 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__29_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Expression contains `sorry`:"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__31 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__31_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__32;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__0 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__0_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__1 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__1_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__2 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__2_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__3 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__3_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__5 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__5_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__7 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__7_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__8 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__8_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Could not evaluate the expression:"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withWHNF(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_root(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_root___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getRootStr___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_prevRoot_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_prevRoot_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_prevRoot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_prevRoot___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_ConfigEval_ConfigItem_getCurrOptionName_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_ConfigEval_ConfigItem_getCurrOptionName_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getCurrOptionName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_shift(lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Option is not boolean-valued, so `("};
static const lean_object* l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__1;
static const lean_string_object l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = " := ...)` syntax must be used"};
static const lean_object* l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__2_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Invalid configuration option"};
static const lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__1;
static const lean_string_object l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " for `"};
static const lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot set option"};
static const lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__1;
static const lean_string_object l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = " using configuration syntax."};
static const lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__0;
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addCompletionInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addCompletionInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__1(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_Slice_Pattern_Char_instToForwardSearcherCharDefaultForwardSearcherForallBoolBeq___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__4(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__1_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__2_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__2, .m_arity = 8, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__2_value)} };
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__3_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__3, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__3_value)} };
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__4_value;
static const lean_string_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__6_value;
static const lean_string_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__8_value;
static const lean_string_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__10_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__10 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__10_value;
static const lean_string_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__11_value;
static const lean_string_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__12 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__12_value;
static const lean_string_object l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__13 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1_spec__3(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception: "};
static const lean_object* l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__0 = (const lean_object*)&l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_trySet(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 78, 141, 85, 50, 255, 216, 83)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__3;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__4;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "_cfg_dummy"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(46, 239, 32, 15, 23, 237, 128, 232)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__7;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ConfigEval"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(102, 213, 240, 228, 24, 48, 9, 246)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg___boxed(lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_runConfigElab___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__0_value;
static const lean_array_object l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*8 + 16, .m_other = 8, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__3;
static const lean_ctor_object l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__5;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__6;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__7;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__8;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__10;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__11;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__12;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__13;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__14;
static lean_once_cell_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_runConfigElab___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_runConfigElab(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_runConfigElab___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermWithRef___redArg(lean_object* v_inst_1_, lean_object* v_stx_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v_evalTerm_10_; lean_object* v_toCold_11_; lean_object* v_currRecDepth_12_; lean_object* v_ref_13_; uint16_t v_optionFlags_14_; uint8_t v_suppressElabErrors_15_; uint8_t v_checkDeprecated_16_; uint8_t v_isRecordingDeps_17_; lean_object* v_ref_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v_evalTerm_10_ = lean_ctor_get(v_inst_1_, 0);
lean_inc_ref(v_evalTerm_10_);
lean_dec_ref(v_inst_1_);
v_toCold_11_ = lean_ctor_get(v_a_7_, 0);
v_currRecDepth_12_ = lean_ctor_get(v_a_7_, 1);
v_ref_13_ = lean_ctor_get(v_a_7_, 2);
v_optionFlags_14_ = lean_ctor_get_uint16(v_a_7_, sizeof(void*)*3);
v_suppressElabErrors_15_ = lean_ctor_get_uint8(v_a_7_, sizeof(void*)*3 + 2);
v_checkDeprecated_16_ = lean_ctor_get_uint8(v_a_7_, sizeof(void*)*3 + 3);
v_isRecordingDeps_17_ = lean_ctor_get_uint8(v_a_7_, sizeof(void*)*3 + 4);
v_ref_18_ = l_Lean_replaceRef(v_stx_2_, v_ref_13_);
lean_inc(v_currRecDepth_12_);
lean_inc_ref(v_toCold_11_);
v___x_19_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_19_, 0, v_toCold_11_);
lean_ctor_set(v___x_19_, 1, v_currRecDepth_12_);
lean_ctor_set(v___x_19_, 2, v_ref_18_);
lean_ctor_set_uint16(v___x_19_, sizeof(void*)*3, v_optionFlags_14_);
lean_ctor_set_uint8(v___x_19_, sizeof(void*)*3 + 2, v_suppressElabErrors_15_);
lean_ctor_set_uint8(v___x_19_, sizeof(void*)*3 + 3, v_checkDeprecated_16_);
lean_ctor_set_uint8(v___x_19_, sizeof(void*)*3 + 4, v_isRecordingDeps_17_);
lean_inc(v_a_8_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_a_3_);
v___x_20_ = lean_apply_8(v_evalTerm_10_, v_stx_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v___x_19_, v_a_8_, lean_box(0));
if (lean_ptr_tag(v___x_20_) == 0)
{
lean_object* v_a_21_; lean_object* v_fst_22_; uint8_t v_tag_23_; 
v_a_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc(v_a_21_);
lean_dec_ref_known(v___x_20_, 1);
v_fst_22_ = lean_ctor_get(v_a_21_, 0);
lean_inc(v_fst_22_);
lean_dec(v_a_21_);
v_tag_23_ = 0;
struct lean_results_1 _res = {v_fst_22_, v_tag_23_};
return _res;
}
else
{
lean_object* v_a_24_; uint8_t v_tag_25_; 
v_a_24_ = lean_ctor_get(v___x_20_, 0);
lean_inc(v_a_24_);
lean_dec_ref_known(v___x_20_, 1);
v_tag_25_ = 1;
struct lean_results_1 _res = {v_a_24_, v_tag_25_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermWithRef___redArg___boxed(lean_object* v_inst_26_, lean_object* v_stx_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
lean_object* v_res_35_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermWithRef___redArg(v_inst_26_, v_stx_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_, v_a_33_);
v_res_35_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_35_, 0, _res.v0);
}
lean_dec(v_a_33_);
lean_dec_ref(v_a_32_);
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
lean_dec(v_a_29_);
lean_dec_ref(v_a_28_);
return v_res_35_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermWithRef(lean_object* v_00_u03b1_36_, lean_object* v_inst_37_, lean_object* v_stx_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_){
_start:
{
return l_Lean_Elab_ConfigEval_evalTermWithRef___redArg(v_inst_37_, v_stx_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermWithRef___boxed(lean_object* v_00_u03b1_48_, lean_object* v_inst_49_, lean_object* v_stx_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermWithRef(v_00_u03b1_48_, v_inst_49_, v_stx_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
return v_res_58_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__0(void){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = l_instMonadEIO___redArg();
return v___x_59_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__1(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__0, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__0_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__0);
v___x_61_ = l_StateRefT_x27_instMonad___redArg(v___x_60_);
return v___x_61_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__10(void){
_start:
{
lean_object* v___x_70_; lean_object* v___f_71_; 
v___x_70_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_71_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_71_, 0, v___x_70_);
return v___f_71_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__11(void){
_start:
{
lean_object* v___x_72_; lean_object* v___f_73_; 
v___x_72_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_73_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_73_, 0, v___x_72_);
return v___f_73_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12(void){
_start:
{
lean_object* v___f_74_; lean_object* v___f_75_; lean_object* v___x_76_; 
v___f_74_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__11, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__11_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__11);
v___f_75_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__10);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___f_75_);
lean_ctor_set(v___x_76_, 1, v___f_74_);
return v___x_76_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__13(void){
_start:
{
lean_object* v___x_77_; lean_object* v___f_78_; 
v___x_77_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12);
v___f_78_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_78_, 0, v___x_77_);
return v___f_78_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__14(void){
_start:
{
lean_object* v___x_79_; lean_object* v___f_80_; 
v___x_79_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__12);
v___f_80_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_80_, 0, v___x_79_);
return v___f_80_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15(void){
_start:
{
lean_object* v___f_81_; lean_object* v___f_82_; lean_object* v___x_83_; 
v___f_81_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__14, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__14_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__14);
v___f_82_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__13, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__13_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__13);
v___x_83_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_83_, 0, v___f_82_);
lean_ctor_set(v___x_83_, 1, v___f_81_);
return v___x_83_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__16(void){
_start:
{
lean_object* v___x_84_; lean_object* v___f_85_; 
v___x_84_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15);
v___f_85_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_85_, 0, v___x_84_);
return v___f_85_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__17(void){
_start:
{
lean_object* v___x_86_; lean_object* v___f_87_; 
v___x_86_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__15);
v___f_87_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_87_, 0, v___x_86_);
return v___f_87_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18(void){
_start:
{
lean_object* v___f_88_; lean_object* v___f_89_; lean_object* v___x_90_; 
v___f_88_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__17, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__17_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__17);
v___f_89_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__16, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__16_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__16);
v___x_90_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_90_, 0, v___f_89_);
lean_ctor_set(v___x_90_, 1, v___f_88_);
return v___x_90_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__19(void){
_start:
{
lean_object* v___x_91_; lean_object* v___f_92_; 
v___x_91_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18);
v___f_92_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_92_, 0, v___x_91_);
return v___f_92_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__20(void){
_start:
{
lean_object* v___x_93_; lean_object* v___f_94_; 
v___x_93_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__18);
v___f_94_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_94_, 0, v___x_93_);
return v___f_94_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21(void){
_start:
{
lean_object* v___f_95_; lean_object* v___f_96_; lean_object* v___x_97_; 
v___f_95_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__20, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__20_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__20);
v___f_96_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__19, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__19_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__19);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___f_96_);
lean_ctor_set(v___x_97_, 1, v___f_95_);
return v___x_97_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__22(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21);
v___x_99_ = l_instMonadExceptOfMonadExceptOf___redArg(v___x_98_);
return v___x_99_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__24(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__23));
v___x_102_ = l_Lean_stringToMessageData(v___x_101_);
return v___x_102_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__26(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_104_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__25));
v___x_105_ = l_Lean_stringToMessageData(v___x_104_);
return v___x_105_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28(void){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_107_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__27));
v___x_108_ = l_Lean_stringToMessageData(v___x_107_);
return v___x_108_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__29));
v___x_111_ = l_Lean_stringToMessageData(v___x_110_);
return v___x_111_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__32(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_113_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__31));
v___x_114_ = l_Lean_stringToMessageData(v___x_113_);
return v___x_114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___redArg(lean_object* v_inst_115_, lean_object* v_stx_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_){
_start:
{
lean_object* v___x_124_; lean_object* v_toApplicative_125_; lean_object* v_toFunctor_126_; lean_object* v_toSeq_127_; lean_object* v_toSeqLeft_128_; lean_object* v_toSeqRight_129_; lean_object* v___f_130_; lean_object* v___f_131_; lean_object* v___f_132_; lean_object* v___f_133_; lean_object* v___x_134_; lean_object* v___f_135_; lean_object* v___f_136_; lean_object* v___f_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v_toApplicative_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_326_; 
v___x_124_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__1);
v_toApplicative_125_ = lean_ctor_get(v___x_124_, 0);
v_toFunctor_126_ = lean_ctor_get(v_toApplicative_125_, 0);
v_toSeq_127_ = lean_ctor_get(v_toApplicative_125_, 2);
v_toSeqLeft_128_ = lean_ctor_get(v_toApplicative_125_, 3);
v_toSeqRight_129_ = lean_ctor_get(v_toApplicative_125_, 4);
v___f_130_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__2));
v___f_131_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_126_, 2);
v___f_132_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_132_, 0, v_toFunctor_126_);
v___f_133_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_133_, 0, v_toFunctor_126_);
v___x_134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_134_, 0, v___f_132_);
lean_ctor_set(v___x_134_, 1, v___f_133_);
lean_inc(v_toSeqRight_129_);
v___f_135_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_135_, 0, v_toSeqRight_129_);
lean_inc(v_toSeqLeft_128_);
v___f_136_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_136_, 0, v_toSeqLeft_128_);
lean_inc(v_toSeq_127_);
v___f_137_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_137_, 0, v_toSeq_127_);
v___x_138_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_138_, 0, v___x_134_);
lean_ctor_set(v___x_138_, 1, v___f_130_);
lean_ctor_set(v___x_138_, 2, v___f_137_);
lean_ctor_set(v___x_138_, 3, v___f_136_);
lean_ctor_set(v___x_138_, 4, v___f_135_);
v___x_139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_139_, 0, v___x_138_);
lean_ctor_set(v___x_139_, 1, v___f_131_);
v___x_140_ = l_StateRefT_x27_instMonad___redArg(v___x_139_);
v_toApplicative_141_ = lean_ctor_get(v___x_140_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v___x_140_);
if (v_isSharedCheck_326_ == 0)
{
lean_object* v_unused_327_; 
v_unused_327_ = lean_ctor_get(v___x_140_, 1);
lean_dec(v_unused_327_);
v___x_143_ = v___x_140_;
v_isShared_144_ = v_isSharedCheck_326_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_toApplicative_141_);
lean_dec(v___x_140_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_326_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v_toFunctor_145_; lean_object* v_toSeq_146_; lean_object* v_toSeqLeft_147_; lean_object* v_toSeqRight_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_324_; 
v_toFunctor_145_ = lean_ctor_get(v_toApplicative_141_, 0);
v_toSeq_146_ = lean_ctor_get(v_toApplicative_141_, 2);
v_toSeqLeft_147_ = lean_ctor_get(v_toApplicative_141_, 3);
v_toSeqRight_148_ = lean_ctor_get(v_toApplicative_141_, 4);
v_isSharedCheck_324_ = !lean_is_exclusive(v_toApplicative_141_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; 
v_unused_325_ = lean_ctor_get(v_toApplicative_141_, 1);
lean_dec(v_unused_325_);
v___x_150_ = v_toApplicative_141_;
v_isShared_151_ = v_isSharedCheck_324_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_toSeqRight_148_);
lean_inc(v_toSeqLeft_147_);
lean_inc(v_toSeq_146_);
lean_inc(v_toFunctor_145_);
lean_dec(v_toApplicative_141_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_324_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___f_152_; lean_object* v___f_153_; lean_object* v___f_154_; lean_object* v___f_155_; lean_object* v___x_156_; lean_object* v___f_157_; lean_object* v___f_158_; lean_object* v___f_159_; lean_object* v___x_161_; 
v___f_152_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__4));
v___f_153_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__5));
lean_inc_ref(v_toFunctor_145_);
v___f_154_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_154_, 0, v_toFunctor_145_);
v___f_155_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_155_, 0, v_toFunctor_145_);
v___x_156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_156_, 0, v___f_154_);
lean_ctor_set(v___x_156_, 1, v___f_155_);
v___f_157_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_157_, 0, v_toSeqRight_148_);
v___f_158_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_158_, 0, v_toSeqLeft_147_);
v___f_159_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_159_, 0, v_toSeq_146_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 4, v___f_157_);
lean_ctor_set(v___x_150_, 3, v___f_158_);
lean_ctor_set(v___x_150_, 2, v___f_159_);
lean_ctor_set(v___x_150_, 1, v___f_152_);
lean_ctor_set(v___x_150_, 0, v___x_156_);
v___x_161_ = v___x_150_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v___f_152_);
lean_ctor_set(v_reuseFailAlloc_323_, 2, v___f_159_);
lean_ctor_set(v_reuseFailAlloc_323_, 3, v___f_158_);
lean_ctor_set(v_reuseFailAlloc_323_, 4, v___f_157_);
v___x_161_ = v_reuseFailAlloc_323_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
lean_object* v___x_163_; 
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 1, v___f_153_);
lean_ctor_set(v___x_143_, 0, v___x_161_);
v___x_163_ = v___x_143_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_161_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v___f_153_);
v___x_163_ = v_reuseFailAlloc_322_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
lean_object* v___x_164_; lean_object* v_toApplicative_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_320_; 
v___x_164_ = l_StateRefT_x27_instMonad___redArg(v___x_163_);
v_toApplicative_165_ = lean_ctor_get(v___x_164_, 0);
v_isSharedCheck_320_ = !lean_is_exclusive(v___x_164_);
if (v_isSharedCheck_320_ == 0)
{
lean_object* v_unused_321_; 
v_unused_321_ = lean_ctor_get(v___x_164_, 1);
lean_dec(v_unused_321_);
v___x_167_ = v___x_164_;
v_isShared_168_ = v_isSharedCheck_320_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_toApplicative_165_);
lean_dec(v___x_164_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_320_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v_toFunctor_169_; lean_object* v_toSeq_170_; lean_object* v_toSeqLeft_171_; lean_object* v_toSeqRight_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_318_; 
v_toFunctor_169_ = lean_ctor_get(v_toApplicative_165_, 0);
v_toSeq_170_ = lean_ctor_get(v_toApplicative_165_, 2);
v_toSeqLeft_171_ = lean_ctor_get(v_toApplicative_165_, 3);
v_toSeqRight_172_ = lean_ctor_get(v_toApplicative_165_, 4);
v_isSharedCheck_318_ = !lean_is_exclusive(v_toApplicative_165_);
if (v_isSharedCheck_318_ == 0)
{
lean_object* v_unused_319_; 
v_unused_319_ = lean_ctor_get(v_toApplicative_165_, 1);
lean_dec(v_unused_319_);
v___x_174_ = v_toApplicative_165_;
v_isShared_175_ = v_isSharedCheck_318_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_toSeqRight_172_);
lean_inc(v_toSeqLeft_171_);
lean_inc(v_toSeq_170_);
lean_inc(v_toFunctor_169_);
lean_dec(v_toApplicative_165_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_318_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___f_176_; lean_object* v___f_177_; lean_object* v___f_178_; lean_object* v___f_179_; lean_object* v___x_180_; lean_object* v___f_181_; lean_object* v___f_182_; lean_object* v___f_183_; lean_object* v___x_185_; 
v___f_176_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__6));
v___f_177_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__7));
lean_inc_ref(v_toFunctor_169_);
v___f_178_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_178_, 0, v_toFunctor_169_);
v___f_179_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_179_, 0, v_toFunctor_169_);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v___f_178_);
lean_ctor_set(v___x_180_, 1, v___f_179_);
v___f_181_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_181_, 0, v_toSeqRight_172_);
v___f_182_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_182_, 0, v_toSeqLeft_171_);
v___f_183_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_183_, 0, v_toSeq_170_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 4, v___f_181_);
lean_ctor_set(v___x_174_, 3, v___f_182_);
lean_ctor_set(v___x_174_, 2, v___f_183_);
lean_ctor_set(v___x_174_, 1, v___f_176_);
lean_ctor_set(v___x_174_, 0, v___x_180_);
v___x_185_ = v___x_174_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v___f_176_);
lean_ctor_set(v_reuseFailAlloc_317_, 2, v___f_183_);
lean_ctor_set(v_reuseFailAlloc_317_, 3, v___f_182_);
lean_ctor_set(v_reuseFailAlloc_317_, 4, v___f_181_);
v___x_185_ = v_reuseFailAlloc_317_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_187_; 
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 1, v___f_177_);
lean_ctor_set(v___x_167_, 0, v___x_185_);
v___x_187_ = v___x_167_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v___f_177_);
v___x_187_ = v_reuseFailAlloc_316_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
lean_object* v___x_188_; lean_object* v_toMonadQuotation_189_; lean_object* v_toMonadRef_190_; lean_object* v___x_191_; lean_object* v_getMCtx_192_; lean_object* v_modifyMCtx_193_; lean_object* v___f_194_; lean_object* v___x_195_; lean_object* v___f_196_; lean_object* v___x_197_; lean_object* v___f_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v_evalExpr_205_; lean_object* v_expectedType_x3f_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_315_; 
v___x_188_ = l_Lean_Elab_Term_instMonadMacroAdapterTermElabM;
v_toMonadQuotation_189_ = lean_ctor_get(v___x_188_, 0);
v_toMonadRef_190_ = lean_ctor_get(v_toMonadQuotation_189_, 0);
v___x_191_ = l_Lean_Meta_instMonadMCtxMetaM;
v_getMCtx_192_ = lean_ctor_get(v___x_191_, 0);
v_modifyMCtx_193_ = lean_ctor_get(v___x_191_, 1);
v___f_194_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__8));
v___x_195_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__9));
lean_inc(v_modifyMCtx_193_);
v___f_196_ = lean_alloc_closure((void*)(l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_196_, 0, v_modifyMCtx_193_);
lean_closure_set(v___f_196_, 1, v___x_195_);
lean_inc(v_getMCtx_192_);
v___x_197_ = lean_alloc_closure((void*)(l_StateRefT_x27_lift___boxed), 6, 5);
lean_closure_set(v___x_197_, 0, lean_box(0));
lean_closure_set(v___x_197_, 1, lean_box(0));
lean_closure_set(v___x_197_, 2, lean_box(0));
lean_closure_set(v___x_197_, 3, lean_box(0));
lean_closure_set(v___x_197_, 4, v_getMCtx_192_);
v___f_198_ = lean_alloc_closure((void*)(l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_198_, 0, v___f_196_);
lean_closure_set(v___f_198_, 1, v___f_194_);
v___x_199_ = lean_alloc_closure((void*)(l_ReaderT_instMonadLift___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___x_199_, 0, lean_box(0));
lean_closure_set(v___x_199_, 1, v___x_197_);
v___x_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___f_198_);
v___x_201_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__21);
v___x_202_ = l_Lean_Elab_Term_instAddErrorMessageContextTermElabM;
lean_inc_ref(v_toMonadRef_190_);
v___x_203_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_203_, 0, v___x_201_);
lean_ctor_set(v___x_203_, 1, v_toMonadRef_190_);
lean_ctor_set(v___x_203_, 2, v___x_202_);
v___x_204_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__22, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__22_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__22);
v_evalExpr_205_ = lean_ctor_get(v_inst_115_, 0);
v_expectedType_x3f_206_ = lean_ctor_get(v_inst_115_, 1);
v_isSharedCheck_315_ = !lean_is_exclusive(v_inst_115_);
if (v_isSharedCheck_315_ == 0)
{
v___x_208_ = v_inst_115_;
v_isShared_209_ = v_isSharedCheck_315_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_expectedType_x3f_206_);
lean_inc(v_evalExpr_205_);
lean_dec(v_inst_115_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_315_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
uint8_t v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v_toCold_215_; lean_object* v_currRecDepth_216_; lean_object* v_ref_217_; uint16_t v_optionFlags_218_; uint8_t v_suppressElabErrors_219_; uint8_t v_checkDeprecated_220_; uint8_t v_isRecordingDeps_221_; uint8_t v___x_222_; lean_object* v_ref_223_; lean_object* v___x_224_; lean_object* v___y_225_; uint8_t v___y_226_; 
v___x_210_ = 1;
v___x_211_ = lean_box(0);
v___x_212_ = lean_box(v___x_210_);
v___x_213_ = lean_box(v___x_210_);
lean_inc(v_expectedType_x3f_206_);
lean_inc(v_stx_116_);
v___x_214_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_214_, 0, v_stx_116_);
lean_closure_set(v___x_214_, 1, v_expectedType_x3f_206_);
lean_closure_set(v___x_214_, 2, v___x_212_);
lean_closure_set(v___x_214_, 3, v___x_213_);
lean_closure_set(v___x_214_, 4, v___x_211_);
v_toCold_215_ = lean_ctor_get(v_a_121_, 0);
v_currRecDepth_216_ = lean_ctor_get(v_a_121_, 1);
v_ref_217_ = lean_ctor_get(v_a_121_, 2);
v_optionFlags_218_ = lean_ctor_get_uint16(v_a_121_, sizeof(void*)*3);
v_suppressElabErrors_219_ = lean_ctor_get_uint8(v_a_121_, sizeof(void*)*3 + 2);
v_checkDeprecated_220_ = lean_ctor_get_uint8(v_a_121_, sizeof(void*)*3 + 3);
v_isRecordingDeps_221_ = lean_ctor_get_uint8(v_a_121_, sizeof(void*)*3 + 4);
v___x_222_ = 1;
v_ref_223_ = l_Lean_replaceRef(v_stx_116_, v_ref_217_);
lean_dec(v_stx_116_);
lean_inc(v_currRecDepth_216_);
lean_inc_ref(v_toCold_215_);
v___x_224_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_224_, 0, v_toCold_215_);
lean_ctor_set(v___x_224_, 1, v_currRecDepth_216_);
lean_ctor_set(v___x_224_, 2, v_ref_223_);
lean_ctor_set_uint16(v___x_224_, sizeof(void*)*3, v_optionFlags_218_);
lean_ctor_set_uint8(v___x_224_, sizeof(void*)*3 + 2, v_suppressElabErrors_219_);
lean_ctor_set_uint8(v___x_224_, sizeof(void*)*3 + 3, v_checkDeprecated_220_);
lean_ctor_set_uint8(v___x_224_, sizeof(void*)*3 + 4, v_isRecordingDeps_221_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_214_, v___x_222_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, v___x_224_, v_a_122_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
if (v___y_226_ == 0)
{
lean_object* v___x_3201__overap_227_; lean_object* v___x_228_; 
lean_inc_ref(v___x_187_);
v___x_3201__overap_227_ = l_Lean_instantiateMVars___redArg(v___x_187_, v___x_200_, v___y_225_);
lean_inc(v_a_122_);
lean_inc_ref(v___x_224_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
v___x_228_ = lean_apply_7(v___x_3201__overap_227_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, v___x_224_, v_a_122_, lean_box(0));
if (lean_obj_tag(v___x_228_) == 0)
{
lean_object* v_a_229_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v___y_233_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_247_; lean_object* v___y_248_; lean_object* v___y_249_; lean_object* v___y_250_; lean_object* v___y_251_; lean_object* v___y_252_; lean_object* v___y_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_280_; lean_object* v___y_293_; lean_object* v___y_294_; lean_object* v___y_295_; lean_object* v___y_296_; lean_object* v___y_297_; lean_object* v___y_298_; uint8_t v___x_306_; 
v_a_229_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_a_229_);
lean_dec_ref_known(v___x_228_, 1);
v___x_306_ = l_Lean_Expr_hasSorry(v_a_229_);
if (v___x_306_ == 0)
{
v___y_275_ = v_a_117_;
v___y_276_ = v_a_118_;
v___y_277_ = v_a_119_;
v___y_278_ = v_a_120_;
v___y_279_ = v___x_224_;
v___y_280_ = v_a_122_;
goto v___jp_274_;
}
else
{
uint8_t v___x_307_; 
v___x_307_ = l_Lean_Expr_hasSyntheticSorry(v_a_229_);
if (v___x_307_ == 0)
{
v___y_293_ = v_a_117_;
v___y_294_ = v_a_118_;
v___y_295_ = v_a_119_;
v___y_296_ = v_a_120_;
v___y_297_ = v___x_224_;
v___y_298_ = v_a_122_;
goto v___jp_292_;
}
else
{
lean_object* v___x_3209__overap_308_; lean_object* v___x_309_; 
v___x_3209__overap_308_ = l_Lean_Elab_throwAbortTerm___redArg(v___x_204_);
lean_inc(v_a_122_);
lean_inc_ref(v___x_224_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
v___x_309_ = lean_apply_7(v___x_3209__overap_308_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, v___x_224_, v_a_122_, lean_box(0));
if (lean_obj_tag(v___x_309_) == 0)
{
lean_dec_ref_known(v___x_309_, 1);
v___y_293_ = v_a_117_;
v___y_294_ = v_a_118_;
v___y_295_ = v_a_119_;
v___y_296_ = v_a_120_;
v___y_297_ = v___x_224_;
v___y_298_ = v_a_122_;
goto v___jp_292_;
}
else
{
lean_object* v_a_310_; uint8_t v_tag_311_; 
lean_dec(v_a_229_);
lean_dec_ref_known(v___x_224_, 3);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref(v_evalExpr_205_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
v_a_310_ = lean_ctor_get(v___x_309_, 0);
lean_inc(v_a_310_);
lean_dec_ref_known(v___x_309_, 1);
v_tag_311_ = 1;
struct lean_results_1 _res = {v_a_310_, v_tag_311_};
return _res;
}
}
}
v___jp_230_:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_241_; 
v___x_238_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__24, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__24_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__24);
v___x_239_ = l_Lean_indentExpr(v_a_229_);
if (v_isShared_209_ == 0)
{
lean_ctor_set_tag(v___x_208_, 8);
lean_ctor_set(v___x_208_, 1, v___x_239_);
lean_ctor_set(v___x_208_, 0, v___x_238_);
v___x_241_ = v___x_208_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_238_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v___x_239_);
v___x_241_ = v_reuseFailAlloc_245_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
lean_object* v___x_242_; lean_object* v___x_3203__overap_243_; lean_object* v___x_244_; 
v___x_242_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
lean_ctor_set(v___x_242_, 1, v___y_237_);
v___x_3203__overap_243_ = l_Lean_throwError___redArg(v___x_187_, v___x_203_, v___x_242_);
lean_inc(v___y_231_);
lean_inc(v___y_236_);
lean_inc_ref(v___y_233_);
lean_inc(v___y_232_);
lean_inc_ref(v___y_234_);
v___x_244_ = lean_apply_7(v___x_3203__overap_243_, v___y_234_, v___y_232_, v___y_233_, v___y_236_, v___y_235_, v___y_231_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_244_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_244_);
lean_dec_ref(v___x_244_);
return _res;
}
}
v___jp_246_:
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_252_);
lean_inc_ref(v___y_251_);
lean_inc(v___y_250_);
lean_inc_ref(v___y_249_);
lean_inc(v_a_229_);
v___x_254_ = lean_apply_6(v_evalExpr_205_, v_a_229_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, lean_box(0));
if (lean_ptr_tag(v___x_254_) == 0)
{
lean_dec_ref(v___y_251_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_254_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_254_);
lean_dec_ref(v___x_254_);
return _res;
}
else
{
lean_object* v_a_255_; uint8_t v___x_256_; 
v_a_255_ = lean_ctor_get(v___x_254_, 0);
lean_inc(v_a_255_);
v___x_256_ = l_Lean_Exception_isInterrupt(v_a_255_);
if (v___x_256_ == 0)
{
uint8_t v___x_257_; 
lean_inc(v_a_255_);
v___x_257_ = l_Lean_Exception_isRuntime(v_a_255_);
if (v___x_257_ == 0)
{
if (lean_obj_tag(v_a_255_) == 0)
{
lean_dec_ref_known(v_a_255_, 2);
lean_dec_ref(v___y_251_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_254_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_254_);
lean_dec_ref(v___x_254_);
return _res;
}
else
{
lean_object* v_id_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_272_; 
v_id_258_ = lean_ctor_get(v_a_255_, 0);
v_isSharedCheck_272_ = !lean_is_exclusive(v_a_255_);
if (v_isSharedCheck_272_ == 0)
{
lean_object* v_unused_273_; 
v_unused_273_ = lean_ctor_get(v_a_255_, 1);
lean_dec(v_unused_273_);
v___x_260_ = v_a_255_;
v_isShared_261_ = v_isSharedCheck_272_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_id_258_);
lean_dec(v_a_255_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_272_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
uint8_t v___x_262_; 
v___x_262_ = l_Lean_instBEqInternalExceptionId_beq(v___x_253_, v_id_258_);
lean_dec(v_id_258_);
if (v___x_262_ == 0)
{
lean_del_object(v___x_260_);
lean_dec_ref(v___y_251_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_254_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_254_);
lean_dec_ref(v___x_254_);
return _res;
}
else
{
lean_dec_ref_known(v___x_254_, 1);
if (lean_obj_tag(v_expectedType_x3f_206_) == 1)
{
lean_object* v_val_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_267_; 
v_val_263_ = lean_ctor_get(v_expectedType_x3f_206_, 0);
lean_inc(v_val_263_);
lean_dec_ref_known(v_expectedType_x3f_206_, 1);
v___x_264_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__26, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__26_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__26);
v___x_265_ = l_Lean_MessageData_ofExpr(v_val_263_);
if (v_isShared_261_ == 0)
{
lean_ctor_set_tag(v___x_260_, 8);
lean_ctor_set(v___x_260_, 1, v___x_265_);
lean_ctor_set(v___x_260_, 0, v___x_264_);
v___x_267_ = v___x_260_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_270_, 1, v___x_265_);
v___x_267_ = v_reuseFailAlloc_270_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_268_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28);
v___x_269_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_267_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___y_231_ = v___y_252_;
v___y_232_ = v___y_248_;
v___y_233_ = v___y_249_;
v___y_234_ = v___y_247_;
v___y_235_ = v___y_251_;
v___y_236_ = v___y_250_;
v___y_237_ = v___x_269_;
goto v___jp_230_;
}
}
else
{
lean_object* v___x_271_; 
lean_del_object(v___x_260_);
lean_dec(v_expectedType_x3f_206_);
v___x_271_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30);
v___y_231_ = v___y_252_;
v___y_232_ = v___y_248_;
v___y_233_ = v___y_249_;
v___y_234_ = v___y_247_;
v___y_235_ = v___y_251_;
v___y_236_ = v___y_250_;
v___y_237_ = v___x_271_;
goto v___jp_230_;
}
}
}
}
}
else
{
lean_dec(v_a_255_);
lean_dec_ref(v___y_251_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_254_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_254_);
lean_dec_ref(v___x_254_);
return _res;
}
}
else
{
lean_dec(v_a_255_);
lean_dec_ref(v___y_251_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_254_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_254_);
lean_dec_ref(v___x_254_);
return _res;
}
}
}
v___jp_274_:
{
lean_object* v___y_281_; uint8_t v___y_282_; 
lean_inc(v_a_229_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v_a_229_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v___y_281_ = _res.v0;
v___y_282_ = _res.v1;
}
if (v___y_282_ == 0)
{
lean_object* v___y_283_; uint8_t v___y_284_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_281_, v___x_211_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
lean_dec(v___y_281_);
if (v___y_284_ == 0)
{
uint8_t v___x_285_; 
v___x_285_ = lean_unbox(v___y_283_);
lean_dec(v___y_283_);
if (v___x_285_ == 0)
{
v___y_247_ = v___y_275_;
v___y_248_ = v___y_276_;
v___y_249_ = v___y_277_;
v___y_250_ = v___y_278_;
v___y_251_ = v___y_279_;
v___y_252_ = v___y_280_;
goto v___jp_246_;
}
else
{
lean_object* v___x_3205__overap_286_; lean_object* v___x_287_; 
v___x_3205__overap_286_ = l_Lean_Elab_throwAbortTerm___redArg(v___x_204_);
lean_inc(v___y_280_);
lean_inc_ref(v___y_279_);
lean_inc(v___y_278_);
lean_inc_ref(v___y_277_);
lean_inc(v___y_276_);
lean_inc_ref(v___y_275_);
v___x_287_ = lean_apply_7(v___x_3205__overap_286_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, lean_box(0));
if (lean_obj_tag(v___x_287_) == 0)
{
lean_dec_ref_known(v___x_287_, 1);
v___y_247_ = v___y_275_;
v___y_248_ = v___y_276_;
v___y_249_ = v___y_277_;
v___y_250_ = v___y_278_;
v___y_251_ = v___y_279_;
v___y_252_ = v___y_280_;
goto v___jp_246_;
}
else
{
lean_object* v_a_288_; uint8_t v_tag_289_; 
lean_dec_ref(v___y_279_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref(v_evalExpr_205_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
v_a_288_ = lean_ctor_get(v___x_287_, 0);
lean_inc(v_a_288_);
lean_dec_ref_known(v___x_287_, 1);
v_tag_289_ = 1;
struct lean_results_1 _res = {v_a_288_, v_tag_289_};
return _res;
}
}
}
else
{
uint8_t v_tag_290_; 
lean_dec_ref(v___y_279_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref(v_evalExpr_205_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
v_tag_290_ = 1;
struct lean_results_1 _res = {v___y_283_, v_tag_290_};
return _res;
}
}
else
{
uint8_t v_tag_291_; 
lean_dec_ref(v___y_279_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref(v_evalExpr_205_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
v_tag_291_ = 1;
struct lean_results_1 _res = {v___y_281_, v_tag_291_};
return _res;
}
}
v___jp_292_:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_3207__overap_302_; lean_object* v___x_303_; 
v___x_299_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__32, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__32_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__32);
lean_inc(v_a_229_);
v___x_300_ = l_Lean_indentExpr(v_a_229_);
v___x_301_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_301_, 0, v___x_299_);
lean_ctor_set(v___x_301_, 1, v___x_300_);
lean_inc_ref(v___x_203_);
lean_inc_ref(v___x_187_);
v___x_3207__overap_302_ = l_Lean_throwError___redArg(v___x_187_, v___x_203_, v___x_301_);
lean_inc(v___y_298_);
lean_inc_ref(v___y_297_);
lean_inc(v___y_296_);
lean_inc_ref(v___y_295_);
lean_inc(v___y_294_);
lean_inc_ref(v___y_293_);
v___x_303_ = lean_apply_7(v___x_3207__overap_302_, v___y_293_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, lean_box(0));
if (lean_obj_tag(v___x_303_) == 0)
{
lean_dec_ref_known(v___x_303_, 1);
v___y_275_ = v___y_293_;
v___y_276_ = v___y_294_;
v___y_277_ = v___y_295_;
v___y_278_ = v___y_296_;
v___y_279_ = v___y_297_;
v___y_280_ = v___y_298_;
goto v___jp_274_;
}
else
{
lean_object* v_a_304_; uint8_t v_tag_305_; 
lean_dec_ref(v___y_297_);
lean_dec(v_a_229_);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref(v_evalExpr_205_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
v_a_304_ = lean_ctor_get(v___x_303_, 0);
lean_inc(v_a_304_);
lean_dec_ref_known(v___x_303_, 1);
v_tag_305_ = 1;
struct lean_results_1 _res = {v_a_304_, v_tag_305_};
return _res;
}
}
}
else
{
lean_object* v_a_312_; uint8_t v_tag_313_; 
lean_dec_ref_known(v___x_224_, 3);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref(v_evalExpr_205_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref(v___x_187_);
v_a_312_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_a_312_);
lean_dec_ref_known(v___x_228_, 1);
v_tag_313_ = 1;
struct lean_results_1 _res = {v_a_312_, v_tag_313_};
return _res;
}
}
else
{
uint8_t v_tag_314_; 
lean_dec_ref_known(v___x_224_, 3);
lean_del_object(v___x_208_);
lean_dec(v_expectedType_x3f_206_);
lean_dec_ref(v_evalExpr_205_);
lean_dec_ref_known(v___x_203_, 3);
lean_dec_ref_known(v___x_200_, 2);
lean_dec_ref(v___x_187_);
v_tag_314_ = 1;
struct lean_results_1 _res = {v___y_225_, v_tag_314_};
return _res;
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
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___boxed(lean_object* v_inst_328_, lean_object* v_stx_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___redArg(v_inst_328_, v_stx_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_);
v_res_337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_337_, 0, _res.v0);
}
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
lean_dec(v_a_331_);
lean_dec_ref(v_a_330_);
return v_res_337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab(lean_object* v_00_u03b1_338_, lean_object* v_inst_339_, lean_object* v_stx_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
return l_Lean_Elab_ConfigEval_evalExprWithElab___redArg(v_inst_339_, v_stx_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___boxed(lean_object* v_00_u03b1_350_, lean_object* v_inst_351_, lean_object* v_stx_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_){
_start:
{
lean_object* v_res_360_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab(v_00_u03b1_350_, v_inst_351_, v_stx_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec(v_a_358_);
lean_dec_ref(v_a_357_);
lean_dec(v_a_356_);
lean_dec_ref(v_a_355_);
lean_dec(v_a_354_);
lean_dec_ref(v_a_353_);
return v_res_360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___redArg(lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_stx_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
lean_object* v_evalTerm_371_; lean_object* v_toCold_372_; lean_object* v_currRecDepth_373_; lean_object* v_ref_374_; uint16_t v_optionFlags_375_; uint8_t v_suppressElabErrors_376_; uint8_t v_checkDeprecated_377_; uint8_t v_isRecordingDeps_378_; lean_object* v___x_379_; lean_object* v_ref_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v_evalTerm_371_ = lean_ctor_get(v_inst_361_, 0);
lean_inc_ref(v_evalTerm_371_);
lean_dec_ref(v_inst_361_);
v_toCold_372_ = lean_ctor_get(v_a_368_, 0);
v_currRecDepth_373_ = lean_ctor_get(v_a_368_, 1);
v_ref_374_ = lean_ctor_get(v_a_368_, 2);
v_optionFlags_375_ = lean_ctor_get_uint16(v_a_368_, sizeof(void*)*3);
v_suppressElabErrors_376_ = lean_ctor_get_uint8(v_a_368_, sizeof(void*)*3 + 2);
v_checkDeprecated_377_ = lean_ctor_get_uint8(v_a_368_, sizeof(void*)*3 + 3);
v_isRecordingDeps_378_ = lean_ctor_get_uint8(v_a_368_, sizeof(void*)*3 + 4);
v___x_379_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v_ref_380_ = l_Lean_replaceRef(v_stx_363_, v_ref_374_);
lean_inc(v_currRecDepth_373_);
lean_inc_ref(v_toCold_372_);
v___x_381_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_381_, 0, v_toCold_372_);
lean_ctor_set(v___x_381_, 1, v_currRecDepth_373_);
lean_ctor_set(v___x_381_, 2, v_ref_380_);
lean_ctor_set_uint16(v___x_381_, sizeof(void*)*3, v_optionFlags_375_);
lean_ctor_set_uint8(v___x_381_, sizeof(void*)*3 + 2, v_suppressElabErrors_376_);
lean_ctor_set_uint8(v___x_381_, sizeof(void*)*3 + 3, v_checkDeprecated_377_);
lean_ctor_set_uint8(v___x_381_, sizeof(void*)*3 + 4, v_isRecordingDeps_378_);
lean_inc(v_a_369_);
lean_inc_ref(v___x_381_);
lean_inc(v_a_367_);
lean_inc_ref(v_a_366_);
lean_inc(v_a_365_);
lean_inc_ref(v_a_364_);
lean_inc(v_stx_363_);
v___x_382_ = lean_apply_8(v_evalTerm_371_, v_stx_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v___x_381_, v_a_369_, lean_box(0));
if (lean_ptr_tag(v___x_382_) == 0)
{
lean_object* v_a_383_; lean_object* v_fst_384_; uint8_t v_tag_385_; 
lean_dec_ref_known(v___x_381_, 3);
lean_dec(v_stx_363_);
lean_dec_ref(v_inst_362_);
v_a_383_ = lean_ctor_get(v___x_382_, 0);
lean_inc(v_a_383_);
lean_dec_ref_known(v___x_382_, 1);
v_fst_384_ = lean_ctor_get(v_a_383_, 0);
lean_inc(v_fst_384_);
lean_dec(v_a_383_);
v_tag_385_ = 0;
struct lean_results_1 _res = {v_fst_384_, v_tag_385_};
return _res;
}
else
{
lean_object* v_a_386_; lean_object* v___x_388_; uint8_t v_isShared_389_; uint8_t v_isSharedCheck_399_; 
v_a_386_ = lean_ctor_get(v___x_382_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v___x_382_);
if (v_isSharedCheck_399_ == 0)
{
v___x_388_ = v___x_382_;
v_isShared_389_ = v_isSharedCheck_399_;
goto v_resetjp_387_;
}
else
{
lean_inc(v_a_386_);
lean_dec(v___x_382_);
v___x_388_ = lean_box(0);
v_isShared_389_ = v_isSharedCheck_399_;
goto v_resetjp_387_;
}
v_resetjp_387_:
{
lean_object* v___x_391_; 
lean_inc(v_a_386_);
if (v_isShared_389_ == 0)
{
v___x_391_ = v___x_388_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_a_386_);
v___x_391_ = v_reuseFailAlloc_398_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
uint8_t v___x_392_; 
v___x_392_ = l_Lean_Exception_isInterrupt(v_a_386_);
if (v___x_392_ == 0)
{
uint8_t v___x_393_; 
lean_inc(v_a_386_);
v___x_393_ = l_Lean_Exception_isRuntime(v_a_386_);
if (v___x_393_ == 0)
{
if (lean_obj_tag(v_a_386_) == 0)
{
lean_dec_ref_known(v_a_386_, 2);
lean_dec_ref_known(v___x_381_, 3);
lean_dec(v_stx_363_);
lean_dec_ref(v_inst_362_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_391_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_391_);
lean_dec_ref(v___x_391_);
return _res;
}
else
{
lean_object* v_id_394_; uint8_t v___x_395_; 
v_id_394_ = lean_ctor_get(v_a_386_, 0);
lean_inc(v_id_394_);
lean_dec_ref_known(v_a_386_, 2);
v___x_395_ = l_Lean_instBEqInternalExceptionId_beq(v___x_379_, v_id_394_);
lean_dec(v_id_394_);
if (v___x_395_ == 0)
{
lean_dec_ref_known(v___x_381_, 3);
lean_dec(v_stx_363_);
lean_dec_ref(v_inst_362_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_391_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_391_);
lean_dec_ref(v___x_391_);
return _res;
}
else
{
lean_object* v___y_396_; uint8_t v___y_397_; 
lean_dec_ref(v___x_391_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___redArg(v_inst_362_, v_stx_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v___x_381_, v_a_369_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
lean_dec_ref_known(v___x_381_, 3);
struct lean_results_1 _res = {v___y_396_, v___y_397_};
return _res;
}
}
}
else
{
lean_dec(v_a_386_);
lean_dec_ref_known(v___x_381_, 3);
lean_dec(v_stx_363_);
lean_dec_ref(v_inst_362_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_391_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_391_);
lean_dec_ref(v___x_391_);
return _res;
}
}
else
{
lean_dec(v_a_386_);
lean_dec_ref_known(v___x_381_, 3);
lean_dec(v_stx_363_);
lean_dec_ref(v_inst_362_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_391_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_391_);
lean_dec_ref(v___x_391_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___redArg___boxed(lean_object* v_inst_400_, lean_object* v_inst_401_, lean_object* v_stx_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___redArg(v_inst_400_, v_inst_401_, v_stx_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_);
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
lean_dec(v_a_408_);
lean_dec_ref(v_a_407_);
lean_dec(v_a_406_);
lean_dec_ref(v_a_405_);
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
return v_res_410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab(lean_object* v_00_u03b1_411_, lean_object* v_inst_412_, lean_object* v_inst_413_, lean_object* v_stx_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
return l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___redArg(v_inst_412_, v_inst_413_, v_stx_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___boxed(lean_object* v_00_u03b1_424_, lean_object* v_inst_425_, lean_object* v_inst_426_, lean_object* v_stx_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab(v_00_u03b1_424_, v_inst_425_, v_inst_426_, v_stx_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
lean_dec(v_a_433_);
lean_dec_ref(v_a_432_);
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_429_);
lean_dec_ref(v_a_428_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(lean_object* v_x_454_){
_start:
{
lean_object* v___x_455_; uint8_t v___x_456_; 
v___x_455_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__4));
lean_inc(v_x_454_);
v___x_456_ = l_Lean_Syntax_isOfKind(v_x_454_, v___x_455_);
if (v___x_456_ == 0)
{
return v_x_454_;
}
else
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_457_ = lean_unsigned_to_nat(0u);
v___x_458_ = l_Lean_Syntax_getArg(v_x_454_, v___x_457_);
v___x_459_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__6));
lean_inc(v___x_458_);
v___x_460_ = l_Lean_Syntax_isOfKind(v___x_458_, v___x_459_);
if (v___x_460_ == 0)
{
lean_dec(v___x_458_);
return v_x_454_;
}
else
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_461_ = lean_unsigned_to_nat(1u);
v___x_462_ = l_Lean_Syntax_getArg(v___x_458_, v___x_461_);
lean_dec(v___x_458_);
v___x_463_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens___closed__8));
lean_inc(v___x_462_);
v___x_464_ = l_Lean_Syntax_isOfKind(v___x_462_, v___x_463_);
if (v___x_464_ == 0)
{
lean_dec(v___x_462_);
return v_x_454_;
}
else
{
lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_465_ = l_Lean_Syntax_getArg(v___x_462_, v___x_457_);
lean_dec(v___x_462_);
v___x_466_ = lean_box(0);
v___x_467_ = l_Lean_Syntax_matchesIdent(v___x_465_, v___x_466_);
lean_dec(v___x_465_);
if (v___x_467_ == 0)
{
return v_x_454_;
}
else
{
lean_object* v_t_468_; 
v_t_468_ = l_Lean_Syntax_getArg(v_x_454_, v___x_461_);
lean_dec(v_x_454_);
v_x_454_ = v_t_468_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo___redArg(lean_object* v_expectedType_x3f_470_, lean_object* v_f_471_, lean_object* v_stx_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
lean_object* v_toCold_480_; lean_object* v_currRecDepth_481_; lean_object* v_ref_482_; uint16_t v_optionFlags_483_; uint8_t v_suppressElabErrors_484_; uint8_t v_checkDeprecated_485_; uint8_t v_isRecordingDeps_486_; lean_object* v___x_487_; lean_object* v_ref_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v_toCold_480_ = lean_ctor_get(v_a_477_, 0);
v_currRecDepth_481_ = lean_ctor_get(v_a_477_, 1);
v_ref_482_ = lean_ctor_get(v_a_477_, 2);
v_optionFlags_483_ = lean_ctor_get_uint16(v_a_477_, sizeof(void*)*3);
v_suppressElabErrors_484_ = lean_ctor_get_uint8(v_a_477_, sizeof(void*)*3 + 2);
v_checkDeprecated_485_ = lean_ctor_get_uint8(v_a_477_, sizeof(void*)*3 + 3);
v_isRecordingDeps_486_ = lean_ctor_get_uint8(v_a_477_, sizeof(void*)*3 + 4);
lean_inc(v_stx_472_);
v___x_487_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_stx_472_);
v_ref_488_ = l_Lean_replaceRef(v_stx_472_, v_ref_482_);
lean_inc(v_currRecDepth_481_);
lean_inc_ref(v_toCold_480_);
v___x_489_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_489_, 0, v_toCold_480_);
lean_ctor_set(v___x_489_, 1, v_currRecDepth_481_);
lean_ctor_set(v___x_489_, 2, v_ref_488_);
lean_ctor_set_uint16(v___x_489_, sizeof(void*)*3, v_optionFlags_483_);
lean_ctor_set_uint8(v___x_489_, sizeof(void*)*3 + 2, v_suppressElabErrors_484_);
lean_ctor_set_uint8(v___x_489_, sizeof(void*)*3 + 3, v_checkDeprecated_485_);
lean_ctor_set_uint8(v___x_489_, sizeof(void*)*3 + 4, v_isRecordingDeps_486_);
lean_inc(v_a_478_);
lean_inc(v_a_476_);
lean_inc_ref(v_a_475_);
lean_inc(v_a_474_);
lean_inc_ref(v_a_473_);
v___x_490_ = lean_apply_8(v_f_471_, v___x_487_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v___x_489_, v_a_478_, lean_box(0));
if (lean_ptr_tag(v___x_490_) == 0)
{
lean_object* v_a_491_; lean_object* v_snd_492_; lean_object* v___x_493_; lean_object* v_infoState_494_; uint8_t v_enabled_495_; 
v_a_491_ = lean_ctor_get(v___x_490_, 0);
lean_inc(v_a_491_);
lean_dec_ref_known(v___x_490_, 1);
v_snd_492_ = lean_ctor_get(v_a_491_, 1);
v___x_493_ = lean_st_ref_get(v_a_478_);
v_infoState_494_ = lean_ctor_get(v___x_493_, 8);
lean_inc_ref(v_infoState_494_);
lean_dec(v___x_493_);
v_enabled_495_ = lean_ctor_get_uint8(v_infoState_494_, sizeof(void*)*3);
lean_dec_ref(v_infoState_494_);
if (v_enabled_495_ == 0)
{
uint8_t v_tag_496_; 
lean_dec(v_stx_472_);
lean_dec(v_expectedType_x3f_470_);
v_tag_496_ = 0;
struct lean_results_1 _res = {v_a_491_, v_tag_496_};
return _res;
}
else
{
lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; lean_object* v___y_500_; uint8_t v___y_501_; 
v___x_497_ = lean_box(0);
v___x_498_ = lean_box(0);
v___x_499_ = 0;
lean_inc(v_snd_492_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_stx_472_, v_snd_492_, v_expectedType_x3f_470_, v___x_497_, v___x_498_, v___x_499_, v___x_499_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
uint8_t v_tag_502_; 
lean_dec(v___y_500_);
v_tag_502_ = 0;
struct lean_results_1 _res = {v_a_491_, v_tag_502_};
return _res;
}
else
{
uint8_t v_tag_503_; 
lean_dec(v_a_491_);
v_tag_503_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_503_};
return _res;
}
}
}
else
{
lean_dec(v_stx_472_);
lean_dec(v_expectedType_x3f_470_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_490_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_490_);
lean_dec_ref(v___x_490_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo___redArg___boxed(lean_object* v_expectedType_x3f_504_, lean_object* v_f_505_, lean_object* v_stx_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_){
_start:
{
lean_object* v_res_514_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo___redArg(v_expectedType_x3f_504_, v_f_505_, v_stx_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_, v_a_512_);
v_res_514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_514_, 0, _res.v0);
}
lean_dec(v_a_512_);
lean_dec_ref(v_a_511_);
lean_dec(v_a_510_);
lean_dec_ref(v_a_509_);
lean_dec(v_a_508_);
lean_dec_ref(v_a_507_);
return v_res_514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo(lean_object* v_00_u03b1_515_, lean_object* v_expectedType_x3f_516_, lean_object* v_f_517_, lean_object* v_stx_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_){
_start:
{
lean_object* v_toCold_526_; lean_object* v_currRecDepth_527_; lean_object* v_ref_528_; uint16_t v_optionFlags_529_; uint8_t v_suppressElabErrors_530_; uint8_t v_checkDeprecated_531_; uint8_t v_isRecordingDeps_532_; lean_object* v___x_533_; lean_object* v_ref_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v_toCold_526_ = lean_ctor_get(v_a_523_, 0);
v_currRecDepth_527_ = lean_ctor_get(v_a_523_, 1);
v_ref_528_ = lean_ctor_get(v_a_523_, 2);
v_optionFlags_529_ = lean_ctor_get_uint16(v_a_523_, sizeof(void*)*3);
v_suppressElabErrors_530_ = lean_ctor_get_uint8(v_a_523_, sizeof(void*)*3 + 2);
v_checkDeprecated_531_ = lean_ctor_get_uint8(v_a_523_, sizeof(void*)*3 + 3);
v_isRecordingDeps_532_ = lean_ctor_get_uint8(v_a_523_, sizeof(void*)*3 + 4);
lean_inc(v_stx_518_);
v___x_533_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_stx_518_);
v_ref_534_ = l_Lean_replaceRef(v_stx_518_, v_ref_528_);
lean_inc(v_currRecDepth_527_);
lean_inc_ref(v_toCold_526_);
v___x_535_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_535_, 0, v_toCold_526_);
lean_ctor_set(v___x_535_, 1, v_currRecDepth_527_);
lean_ctor_set(v___x_535_, 2, v_ref_534_);
lean_ctor_set_uint16(v___x_535_, sizeof(void*)*3, v_optionFlags_529_);
lean_ctor_set_uint8(v___x_535_, sizeof(void*)*3 + 2, v_suppressElabErrors_530_);
lean_ctor_set_uint8(v___x_535_, sizeof(void*)*3 + 3, v_checkDeprecated_531_);
lean_ctor_set_uint8(v___x_535_, sizeof(void*)*3 + 4, v_isRecordingDeps_532_);
lean_inc(v_a_524_);
lean_inc(v_a_522_);
lean_inc_ref(v_a_521_);
lean_inc(v_a_520_);
lean_inc_ref(v_a_519_);
v___x_536_ = lean_apply_8(v_f_517_, v___x_533_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v___x_535_, v_a_524_, lean_box(0));
if (lean_ptr_tag(v___x_536_) == 0)
{
lean_object* v_a_537_; lean_object* v_snd_538_; lean_object* v___x_539_; lean_object* v_infoState_540_; uint8_t v_enabled_541_; 
v_a_537_ = lean_ctor_get(v___x_536_, 0);
lean_inc(v_a_537_);
lean_dec_ref_known(v___x_536_, 1);
v_snd_538_ = lean_ctor_get(v_a_537_, 1);
v___x_539_ = lean_st_ref_get(v_a_524_);
v_infoState_540_ = lean_ctor_get(v___x_539_, 8);
lean_inc_ref(v_infoState_540_);
lean_dec(v___x_539_);
v_enabled_541_ = lean_ctor_get_uint8(v_infoState_540_, sizeof(void*)*3);
lean_dec_ref(v_infoState_540_);
if (v_enabled_541_ == 0)
{
uint8_t v_tag_542_; 
lean_dec(v_stx_518_);
lean_dec(v_expectedType_x3f_516_);
v_tag_542_ = 0;
struct lean_results_1 _res = {v_a_537_, v_tag_542_};
return _res;
}
else
{
lean_object* v___x_543_; lean_object* v___x_544_; uint8_t v___x_545_; lean_object* v___y_546_; uint8_t v___y_547_; 
v___x_543_ = lean_box(0);
v___x_544_ = lean_box(0);
v___x_545_ = 0;
lean_inc(v_snd_538_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_stx_518_, v_snd_538_, v_expectedType_x3f_516_, v___x_543_, v___x_544_, v___x_545_, v___x_545_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_);
v___y_546_ = _res.v0;
v___y_547_ = _res.v1;
}
if (v___y_547_ == 0)
{
uint8_t v_tag_548_; 
lean_dec(v___y_546_);
v_tag_548_ = 0;
struct lean_results_1 _res = {v_a_537_, v_tag_548_};
return _res;
}
else
{
uint8_t v_tag_549_; 
lean_dec(v_a_537_);
v_tag_549_ = 1;
struct lean_results_1 _res = {v___y_546_, v_tag_549_};
return _res;
}
}
}
else
{
lean_dec(v_stx_518_);
lean_dec(v_expectedType_x3f_516_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_536_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_536_);
lean_dec_ref(v___x_536_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo___boxed(lean_object* v_00_u03b1_550_, lean_object* v_expectedType_x3f_551_, lean_object* v_f_552_, lean_object* v_stx_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo(v_00_u03b1_550_, v_expectedType_x3f_551_, v_f_552_, v_stx_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
return v_res_561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27___redArg(lean_object* v_inst_562_, lean_object* v_f_563_, lean_object* v_stx_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_){
_start:
{
lean_object* v_toExpr_572_; lean_object* v_toTypeExpr_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_607_; 
v_toExpr_572_ = lean_ctor_get(v_inst_562_, 0);
v_toTypeExpr_573_ = lean_ctor_get(v_inst_562_, 1);
v_isSharedCheck_607_ = !lean_is_exclusive(v_inst_562_);
if (v_isSharedCheck_607_ == 0)
{
v___x_575_ = v_inst_562_;
v_isShared_576_ = v_isSharedCheck_607_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_toTypeExpr_573_);
lean_inc(v_toExpr_572_);
lean_dec(v_inst_562_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_607_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v_toCold_577_; lean_object* v_currRecDepth_578_; lean_object* v_ref_579_; uint16_t v_optionFlags_580_; uint8_t v_suppressElabErrors_581_; uint8_t v_checkDeprecated_582_; uint8_t v_isRecordingDeps_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v_ref_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v_toCold_577_ = lean_ctor_get(v_a_569_, 0);
v_currRecDepth_578_ = lean_ctor_get(v_a_569_, 1);
v_ref_579_ = lean_ctor_get(v_a_569_, 2);
v_optionFlags_580_ = lean_ctor_get_uint16(v_a_569_, sizeof(void*)*3);
v_suppressElabErrors_581_ = lean_ctor_get_uint8(v_a_569_, sizeof(void*)*3 + 2);
v_checkDeprecated_582_ = lean_ctor_get_uint8(v_a_569_, sizeof(void*)*3 + 3);
v_isRecordingDeps_583_ = lean_ctor_get_uint8(v_a_569_, sizeof(void*)*3 + 4);
v___x_584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_584_, 0, v_toTypeExpr_573_);
lean_inc(v_stx_564_);
v___x_585_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_stx_564_);
v_ref_586_ = l_Lean_replaceRef(v_stx_564_, v_ref_579_);
lean_inc(v_currRecDepth_578_);
lean_inc_ref(v_toCold_577_);
v___x_587_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_587_, 0, v_toCold_577_);
lean_ctor_set(v___x_587_, 1, v_currRecDepth_578_);
lean_ctor_set(v___x_587_, 2, v_ref_586_);
lean_ctor_set_uint16(v___x_587_, sizeof(void*)*3, v_optionFlags_580_);
lean_ctor_set_uint8(v___x_587_, sizeof(void*)*3 + 2, v_suppressElabErrors_581_);
lean_ctor_set_uint8(v___x_587_, sizeof(void*)*3 + 3, v_checkDeprecated_582_);
lean_ctor_set_uint8(v___x_587_, sizeof(void*)*3 + 4, v_isRecordingDeps_583_);
lean_inc(v_a_570_);
lean_inc(v_a_568_);
lean_inc_ref(v_a_567_);
lean_inc(v_a_566_);
lean_inc_ref(v_a_565_);
v___x_588_ = lean_apply_8(v_f_563_, v___x_585_, v_a_565_, v_a_566_, v_a_567_, v_a_568_, v___x_587_, v_a_570_, lean_box(0));
if (lean_ptr_tag(v___x_588_) == 0)
{
lean_object* v_a_589_; lean_object* v___x_590_; lean_object* v___x_592_; 
v_a_589_ = lean_ctor_get(v___x_588_, 0);
lean_inc_n(v_a_589_, 2);
lean_dec_ref_known(v___x_588_, 1);
v___x_590_ = lean_apply_1(v_toExpr_572_, v_a_589_);
lean_inc_ref(v___x_590_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v___x_590_);
lean_ctor_set(v___x_575_, 0, v_a_589_);
v___x_592_ = v___x_575_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_604_; 
v_reuseFailAlloc_604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_604_, 0, v_a_589_);
lean_ctor_set(v_reuseFailAlloc_604_, 1, v___x_590_);
v___x_592_ = v_reuseFailAlloc_604_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
lean_object* v___x_593_; lean_object* v_infoState_594_; uint8_t v_enabled_595_; 
v___x_593_ = lean_st_ref_get(v_a_570_);
v_infoState_594_ = lean_ctor_get(v___x_593_, 8);
lean_inc_ref(v_infoState_594_);
lean_dec(v___x_593_);
v_enabled_595_ = lean_ctor_get_uint8(v_infoState_594_, sizeof(void*)*3);
lean_dec_ref(v_infoState_594_);
if (v_enabled_595_ == 0)
{
uint8_t v_tag_596_; 
lean_dec_ref(v___x_590_);
lean_dec_ref_known(v___x_584_, 1);
lean_dec(v_stx_564_);
v_tag_596_ = 0;
struct lean_results_1 _res = {v___x_592_, v_tag_596_};
return _res;
}
else
{
lean_object* v___x_597_; lean_object* v___x_598_; uint8_t v___x_599_; lean_object* v___y_600_; uint8_t v___y_601_; 
v___x_597_ = lean_box(0);
v___x_598_ = lean_box(0);
v___x_599_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_stx_564_, v___x_590_, v___x_584_, v___x_597_, v___x_598_, v___x_599_, v___x_599_, v_a_565_, v_a_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_);
v___y_600_ = _res.v0;
v___y_601_ = _res.v1;
}
if (v___y_601_ == 0)
{
uint8_t v_tag_602_; 
lean_dec(v___y_600_);
v_tag_602_ = 0;
struct lean_results_1 _res = {v___x_592_, v_tag_602_};
return _res;
}
else
{
uint8_t v_tag_603_; 
lean_dec_ref(v___x_592_);
v_tag_603_ = 1;
struct lean_results_1 _res = {v___y_600_, v_tag_603_};
return _res;
}
}
}
}
else
{
lean_object* v_a_605_; uint8_t v_tag_606_; 
lean_dec_ref_known(v___x_584_, 1);
lean_del_object(v___x_575_);
lean_dec_ref(v_toExpr_572_);
lean_dec(v_stx_564_);
v_a_605_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_a_605_);
lean_dec_ref_known(v___x_588_, 1);
v_tag_606_ = 1;
struct lean_results_1 _res = {v_a_605_, v_tag_606_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27___redArg___boxed(lean_object* v_inst_608_, lean_object* v_f_609_, lean_object* v_stx_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_){
_start:
{
lean_object* v_res_618_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27___redArg(v_inst_608_, v_f_609_, v_stx_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_, v_a_616_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
lean_dec(v_a_616_);
lean_dec_ref(v_a_615_);
lean_dec(v_a_614_);
lean_dec_ref(v_a_613_);
lean_dec(v_a_612_);
lean_dec_ref(v_a_611_);
return v_res_618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27(lean_object* v_00_u03b1_619_, lean_object* v_inst_620_, lean_object* v_f_621_, lean_object* v_stx_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_){
_start:
{
lean_object* v_toExpr_630_; lean_object* v_toTypeExpr_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_665_; 
v_toExpr_630_ = lean_ctor_get(v_inst_620_, 0);
v_toTypeExpr_631_ = lean_ctor_get(v_inst_620_, 1);
v_isSharedCheck_665_ = !lean_is_exclusive(v_inst_620_);
if (v_isSharedCheck_665_ == 0)
{
v___x_633_ = v_inst_620_;
v_isShared_634_ = v_isSharedCheck_665_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_toTypeExpr_631_);
lean_inc(v_toExpr_630_);
lean_dec(v_inst_620_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_665_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v_toCold_635_; lean_object* v_currRecDepth_636_; lean_object* v_ref_637_; uint16_t v_optionFlags_638_; uint8_t v_suppressElabErrors_639_; uint8_t v_checkDeprecated_640_; uint8_t v_isRecordingDeps_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v_ref_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v_toCold_635_ = lean_ctor_get(v_a_627_, 0);
v_currRecDepth_636_ = lean_ctor_get(v_a_627_, 1);
v_ref_637_ = lean_ctor_get(v_a_627_, 2);
v_optionFlags_638_ = lean_ctor_get_uint16(v_a_627_, sizeof(void*)*3);
v_suppressElabErrors_639_ = lean_ctor_get_uint8(v_a_627_, sizeof(void*)*3 + 2);
v_checkDeprecated_640_ = lean_ctor_get_uint8(v_a_627_, sizeof(void*)*3 + 3);
v_isRecordingDeps_641_ = lean_ctor_get_uint8(v_a_627_, sizeof(void*)*3 + 4);
v___x_642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_642_, 0, v_toTypeExpr_631_);
lean_inc(v_stx_622_);
v___x_643_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_stx_622_);
v_ref_644_ = l_Lean_replaceRef(v_stx_622_, v_ref_637_);
lean_inc(v_currRecDepth_636_);
lean_inc_ref(v_toCold_635_);
v___x_645_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_645_, 0, v_toCold_635_);
lean_ctor_set(v___x_645_, 1, v_currRecDepth_636_);
lean_ctor_set(v___x_645_, 2, v_ref_644_);
lean_ctor_set_uint16(v___x_645_, sizeof(void*)*3, v_optionFlags_638_);
lean_ctor_set_uint8(v___x_645_, sizeof(void*)*3 + 2, v_suppressElabErrors_639_);
lean_ctor_set_uint8(v___x_645_, sizeof(void*)*3 + 3, v_checkDeprecated_640_);
lean_ctor_set_uint8(v___x_645_, sizeof(void*)*3 + 4, v_isRecordingDeps_641_);
lean_inc(v_a_628_);
lean_inc(v_a_626_);
lean_inc_ref(v_a_625_);
lean_inc(v_a_624_);
lean_inc_ref(v_a_623_);
v___x_646_ = lean_apply_8(v_f_621_, v___x_643_, v_a_623_, v_a_624_, v_a_625_, v_a_626_, v___x_645_, v_a_628_, lean_box(0));
if (lean_ptr_tag(v___x_646_) == 0)
{
lean_object* v_a_647_; lean_object* v___x_648_; lean_object* v___x_650_; 
v_a_647_ = lean_ctor_get(v___x_646_, 0);
lean_inc_n(v_a_647_, 2);
lean_dec_ref_known(v___x_646_, 1);
v___x_648_ = lean_apply_1(v_toExpr_630_, v_a_647_);
lean_inc_ref(v___x_648_);
if (v_isShared_634_ == 0)
{
lean_ctor_set(v___x_633_, 1, v___x_648_);
lean_ctor_set(v___x_633_, 0, v_a_647_);
v___x_650_ = v___x_633_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_a_647_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v___x_648_);
v___x_650_ = v_reuseFailAlloc_662_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
lean_object* v___x_651_; lean_object* v_infoState_652_; uint8_t v_enabled_653_; 
v___x_651_ = lean_st_ref_get(v_a_628_);
v_infoState_652_ = lean_ctor_get(v___x_651_, 8);
lean_inc_ref(v_infoState_652_);
lean_dec(v___x_651_);
v_enabled_653_ = lean_ctor_get_uint8(v_infoState_652_, sizeof(void*)*3);
lean_dec_ref(v_infoState_652_);
if (v_enabled_653_ == 0)
{
uint8_t v_tag_654_; 
lean_dec_ref(v___x_648_);
lean_dec_ref_known(v___x_642_, 1);
lean_dec(v_stx_622_);
v_tag_654_ = 0;
struct lean_results_1 _res = {v___x_650_, v_tag_654_};
return _res;
}
else
{
lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; lean_object* v___y_658_; uint8_t v___y_659_; 
v___x_655_ = lean_box(0);
v___x_656_ = lean_box(0);
v___x_657_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_stx_622_, v___x_648_, v___x_642_, v___x_655_, v___x_656_, v___x_657_, v___x_657_, v_a_623_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_);
v___y_658_ = _res.v0;
v___y_659_ = _res.v1;
}
if (v___y_659_ == 0)
{
uint8_t v_tag_660_; 
lean_dec(v___y_658_);
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_650_, v_tag_660_};
return _res;
}
else
{
uint8_t v_tag_661_; 
lean_dec_ref(v___x_650_);
v_tag_661_ = 1;
struct lean_results_1 _res = {v___y_658_, v_tag_661_};
return _res;
}
}
}
}
else
{
lean_object* v_a_663_; uint8_t v_tag_664_; 
lean_dec_ref_known(v___x_642_, 1);
lean_del_object(v___x_633_);
lean_dec_ref(v_toExpr_630_);
lean_dec(v_stx_622_);
v_a_663_ = lean_ctor_get(v___x_646_, 0);
lean_inc(v_a_663_);
lean_dec_ref_known(v___x_646_, 1);
v_tag_664_ = 1;
struct lean_results_1 _res = {v_a_663_, v_tag_664_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27___boxed(lean_object* v_00_u03b1_666_, lean_object* v_inst_667_, lean_object* v_f_668_, lean_object* v_stx_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
lean_object* v_res_677_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalTermWithInfo_x27(v_00_u03b1_666_, v_inst_667_, v_f_668_, v_stx_669_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_);
v_res_677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_677_, 0, _res.v0);
}
lean_dec(v_a_675_);
lean_dec_ref(v_a_674_);
lean_dec(v_a_673_);
lean_dec_ref(v_a_672_);
lean_dec(v_a_671_);
lean_dec_ref(v_a_670_);
return v_res_677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0_spec__0(lean_object* v_msgData_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
lean_object* v___x_684_; lean_object* v_env_685_; uint8_t v___x_686_; lean_object* v_env_687_; lean_object* v___x_688_; lean_object* v_toCold_689_; lean_object* v_mctx_690_; lean_object* v_lctx_691_; lean_object* v_options_692_; lean_object* v___x_693_; lean_object* v___x_694_; uint8_t v_tag_695_; 
v___x_684_ = lean_st_ref_get(v___y_682_);
v_env_685_ = lean_ctor_get(v___x_684_, 0);
lean_inc_ref(v_env_685_);
lean_dec(v___x_684_);
v___x_686_ = 0;
v_env_687_ = l_Lean_Environment_setRecordingDeps(v_env_685_, v___x_686_);
v___x_688_ = lean_st_ref_get(v___y_680_);
v_toCold_689_ = lean_ctor_get(v___y_681_, 0);
v_mctx_690_ = lean_ctor_get(v___x_688_, 0);
lean_inc_ref(v_mctx_690_);
lean_dec(v___x_688_);
v_lctx_691_ = lean_ctor_get(v___y_679_, 2);
v_options_692_ = lean_ctor_get(v_toCold_689_, 2);
lean_inc_ref(v_options_692_);
lean_inc_ref(v_lctx_691_);
v___x_693_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_693_, 0, v_env_687_);
lean_ctor_set(v___x_693_, 1, v_mctx_690_);
lean_ctor_set(v___x_693_, 2, v_lctx_691_);
lean_ctor_set(v___x_693_, 3, v_options_692_);
v___x_694_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
lean_ctor_set(v___x_694_, 1, v_msgData_678_);
v_tag_695_ = 0;
struct lean_results_1 _res = {v___x_694_, v_tag_695_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0_spec__0___boxed(lean_object* v_msgData_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
lean_object* v_res_702_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0_spec__0(v_msgData_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_);
v_res_702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_702_, 0, _res.v0);
}
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
return v_res_702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___redArg(lean_object* v_msg_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v_ref_709_; lean_object* v___y_710_; uint8_t v___y_711_; lean_object* v___x_712_; uint8_t v_tag_713_; 
v_ref_709_ = lean_ctor_get(v___y_706_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0_spec__0(v_msg_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
lean_inc(v_ref_709_);
v___x_712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_712_, 0, v_ref_709_);
lean_ctor_set(v___x_712_, 1, v___y_710_);
v_tag_713_ = 1;
struct lean_results_1 _res = {v___x_712_, v_tag_713_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___redArg___boxed(lean_object* v_msg_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
lean_object* v_res_720_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___redArg(v_msg_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_);
v_res_720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_720_, 0, _res.v0);
}
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
return v_res_720_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__1(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__0));
v___x_723_ = l_Lean_stringToMessageData(v___x_722_);
return v___x_723_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(lean_object* v_f_724_, lean_object* v_e_725_, lean_object* v_errMsg_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
lean_object* v___x_732_; lean_object* v___y_734_; lean_object* v_a_735_; lean_object* v___x_753_; 
v___x_732_ = l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
lean_inc_ref(v_f_724_);
lean_inc(v_a_730_);
lean_inc_ref(v_a_729_);
lean_inc(v_a_728_);
lean_inc_ref(v_a_727_);
lean_inc_ref(v_e_725_);
v___x_753_ = lean_apply_6(v_f_724_, v_e_725_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, lean_box(0));
if (lean_ptr_tag(v___x_753_) == 0)
{
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
lean_dec_ref(v_f_724_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_753_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_753_);
lean_dec_ref(v___x_753_);
return _res;
}
else
{
lean_object* v_a_754_; uint8_t v___x_755_; 
v_a_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v_a_754_);
v___x_755_ = l_Lean_Exception_isInterrupt(v_a_754_);
if (v___x_755_ == 0)
{
uint8_t v___x_756_; 
lean_inc(v_a_754_);
v___x_756_ = l_Lean_Exception_isRuntime(v_a_754_);
if (v___x_756_ == 0)
{
if (lean_obj_tag(v_a_754_) == 0)
{
lean_dec_ref_known(v_a_754_, 2);
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
lean_dec_ref(v_f_724_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_753_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_753_);
lean_dec_ref(v___x_753_);
return _res;
}
else
{
lean_object* v_id_757_; uint8_t v___x_758_; 
v_id_757_ = lean_ctor_get(v_a_754_, 0);
lean_inc(v_id_757_);
lean_dec_ref_known(v_a_754_, 2);
v___x_758_ = l_Lean_instBEqInternalExceptionId_beq(v___x_732_, v_id_757_);
lean_dec(v_id_757_);
if (v___x_758_ == 0)
{
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
lean_dec_ref(v_f_724_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_753_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_753_);
lean_dec_ref(v___x_753_);
return _res;
}
else
{
lean_object* v___x_759_; 
lean_dec_ref_known(v___x_753_, 1);
lean_inc_ref(v_e_725_);
v___x_759_ = lean_whnf(v_e_725_, v_a_727_, v_a_728_, v_a_729_, v_a_730_);
if (lean_ptr_tag(v___x_759_) == 0)
{
lean_object* v_a_760_; lean_object* v___x_761_; 
v_a_760_ = lean_ctor_get(v___x_759_, 0);
lean_inc(v_a_760_);
lean_dec_ref_known(v___x_759_, 1);
lean_inc(v_a_730_);
lean_inc_ref(v_a_729_);
lean_inc(v_a_728_);
lean_inc_ref(v_a_727_);
v___x_761_ = lean_apply_6(v_f_724_, v_a_760_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, lean_box(0));
if (lean_ptr_tag(v___x_761_) == 0)
{
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_761_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_761_);
lean_dec_ref(v___x_761_);
return _res;
}
else
{
lean_object* v_a_762_; 
v_a_762_ = lean_ctor_get(v___x_761_, 0);
lean_inc(v_a_762_);
v___y_734_ = v___x_761_;
v_a_735_ = v_a_762_;
goto v___jp_733_;
}
}
else
{
lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_770_; 
lean_dec_ref(v_f_724_);
v_a_763_ = lean_ctor_get(v___x_759_, 0);
v_isSharedCheck_770_ = !lean_is_exclusive(v___x_759_);
if (v_isSharedCheck_770_ == 0)
{
v___x_765_ = v___x_759_;
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_dec(v___x_759_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_768_; 
lean_inc(v_a_763_);
if (v_isShared_766_ == 0)
{
v___x_768_ = v___x_765_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_a_763_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
v___y_734_ = v___x_768_;
v_a_735_ = v_a_763_;
goto v___jp_733_;
}
}
}
}
}
}
else
{
lean_dec(v_a_754_);
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
lean_dec_ref(v_f_724_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_753_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_753_);
lean_dec_ref(v___x_753_);
return _res;
}
}
else
{
lean_dec(v_a_754_);
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
lean_dec_ref(v_f_724_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_753_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_753_);
lean_dec_ref(v___x_753_);
return _res;
}
}
v___jp_733_:
{
uint8_t v___x_736_; 
v___x_736_ = l_Lean_Exception_isInterrupt(v_a_735_);
if (v___x_736_ == 0)
{
uint8_t v___x_737_; 
lean_inc_ref(v_a_735_);
v___x_737_ = l_Lean_Exception_isRuntime(v_a_735_);
if (v___x_737_ == 0)
{
if (lean_ptr_tag(v_a_735_) == 0)
{
lean_dec_ref_known(v_a_735_, 2);
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_734_);
lean_dec_ref(v___y_734_);
return _res;
}
else
{
lean_object* v_id_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_751_; 
v_id_738_ = lean_ctor_get(v_a_735_, 0);
v_isSharedCheck_751_ = !lean_is_exclusive(v_a_735_);
if (v_isSharedCheck_751_ == 0)
{
lean_object* v_unused_752_; 
v_unused_752_ = lean_ctor_get(v_a_735_, 1);
lean_dec(v_unused_752_);
v___x_740_ = v_a_735_;
v_isShared_741_ = v_isSharedCheck_751_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_id_738_);
lean_dec(v_a_735_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_751_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
uint8_t v___x_742_; 
v___x_742_ = l_Lean_instBEqInternalExceptionId_beq(v___x_732_, v_id_738_);
lean_dec(v_id_738_);
if (v___x_742_ == 0)
{
lean_del_object(v___x_740_);
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_734_);
lean_dec_ref(v___y_734_);
return _res;
}
else
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_746_; 
lean_dec_ref(v___y_734_);
v___x_743_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___closed__1);
v___x_744_ = l_Lean_indentExpr(v_e_725_);
if (v_isShared_741_ == 0)
{
lean_ctor_set_tag(v___x_740_, 8);
lean_ctor_set(v___x_740_, 1, v___x_744_);
lean_ctor_set(v___x_740_, 0, v___x_743_);
v___x_746_ = v___x_740_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_743_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v___x_744_);
v___x_746_ = v_reuseFailAlloc_750_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_747_; 
v___x_747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_746_);
lean_ctor_set(v___x_747_, 1, v_errMsg_726_);
return l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___redArg(v___x_747_, v_a_727_, v_a_728_, v_a_729_, v_a_730_);
}
}
}
}
}
else
{
lean_dec_ref(v_a_735_);
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_734_);
lean_dec_ref(v___y_734_);
return _res;
}
}
else
{
lean_dec_ref(v_a_735_);
lean_dec_ref(v_errMsg_726_);
lean_dec_ref(v_e_725_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_734_);
lean_dec_ref(v___y_734_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg___boxed(lean_object* v_f_771_, lean_object* v_e_772_, lean_object* v_errMsg_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v_res_779_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v_f_771_, v_e_772_, v_errMsg_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_);
v_res_779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_779_, 0, _res.v0);
}
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
return v_res_779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withWHNF(lean_object* v_00_u03b1_780_, lean_object* v_f_781_, lean_object* v_e_782_, lean_object* v_errMsg_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v_f_781_, v_e_782_, v_errMsg_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___boxed(lean_object* v_00_u03b1_791_, lean_object* v_f_792_, lean_object* v_e_793_, lean_object* v_errMsg_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v_res_800_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_withWHNF(v_00_u03b1_791_, v_f_792_, v_e_793_, v_errMsg_794_, v_a_795_, v_a_796_, v_a_797_, v_a_798_);
v_res_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_800_, 0, _res.v0);
}
lean_dec(v_a_798_);
lean_dec_ref(v_a_797_);
lean_dec(v_a_796_);
lean_dec_ref(v_a_795_);
return v_res_800_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0(lean_object* v_00_u03b1_801_, lean_object* v_msg_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___redArg(v_msg_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___boxed(lean_object* v_00_u03b1_810_, lean_object* v_msg_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_){
_start:
{
lean_object* v_res_817_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0(v_00_u03b1_810_, v_msg_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
return v_res_817_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(lean_object* v_item_818_){
_start:
{
lean_object* v_optionComps_819_; uint8_t v___x_820_; 
v_optionComps_819_ = lean_ctor_get(v_item_818_, 5);
v___x_820_ = l_List_isEmpty___redArg(v_optionComps_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous___boxed(lean_object* v_item_821_){
_start:
{
uint8_t v_res_822_; lean_object* v_r_823_; 
v_res_822_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v_item_821_);
lean_dec_ref(v_item_821_);
v_r_823_ = lean_box(v_res_822_);
return v_r_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_root(lean_object* v_item_824_){
_start:
{
lean_object* v_optionComps_825_; 
v_optionComps_825_ = lean_ctor_get(v_item_824_, 5);
if (lean_obj_tag(v_optionComps_825_) == 1)
{
lean_object* v_head_826_; 
v_head_826_ = lean_ctor_get(v_optionComps_825_, 0);
lean_inc(v_head_826_);
return v_head_826_;
}
else
{
lean_object* v___x_827_; 
v___x_827_ = lean_box(0);
return v___x_827_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_root___boxed(lean_object* v_item_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l_Lean_Elab_ConfigEval_ConfigItem_root(v_item_828_);
lean_dec_ref(v_item_828_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(lean_object* v_item_830_){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = l_Lean_Elab_ConfigEval_ConfigItem_root(v_item_830_);
v___x_832_ = l_Lean_Syntax_getId(v___x_831_);
lean_dec(v___x_831_);
if (lean_obj_tag(v___x_832_) == 1)
{
lean_object* v_str_833_; 
v_str_833_ = lean_ctor_get(v___x_832_, 1);
lean_inc_ref(v_str_833_);
lean_dec_ref_known(v___x_832_, 2);
return v_str_833_;
}
else
{
lean_object* v___x_834_; 
lean_dec(v___x_832_);
v___x_834_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__29));
return v___x_834_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getRootStr___boxed(lean_object* v_item_835_){
_start:
{
lean_object* v_res_836_; 
v_res_836_ = l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(v_item_835_);
lean_dec_ref(v_item_835_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_prevRoot_x3f(lean_object* v_item_837_){
_start:
{
lean_object* v_prevOptionComps_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v_prevOptionComps_838_ = lean_ctor_get(v_item_837_, 6);
v___x_839_ = lean_unsigned_to_nat(0u);
v___x_840_ = l_List_get_x3fInternal___redArg(v_prevOptionComps_838_, v___x_839_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_prevRoot_x3f___boxed(lean_object* v_item_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l_Lean_Elab_ConfigEval_ConfigItem_prevRoot_x3f(v_item_841_);
lean_dec_ref(v_item_841_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_prevRoot(lean_object* v_item_843_){
_start:
{
lean_object* v_prevOptionComps_844_; 
v_prevOptionComps_844_ = lean_ctor_get(v_item_843_, 6);
if (lean_obj_tag(v_prevOptionComps_844_) == 1)
{
lean_object* v_head_845_; 
v_head_845_ = lean_ctor_get(v_prevOptionComps_844_, 0);
lean_inc(v_head_845_);
return v_head_845_;
}
else
{
lean_object* v___x_846_; 
v___x_846_ = lean_box(0);
return v___x_846_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_prevRoot___boxed(lean_object* v_item_847_){
_start:
{
lean_object* v_res_848_; 
v_res_848_ = l_Lean_Elab_ConfigEval_ConfigItem_prevRoot(v_item_847_);
lean_dec_ref(v_item_847_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_ConfigEval_ConfigItem_getCurrOptionName_spec__1(lean_object* v_x_849_, lean_object* v_x_850_){
_start:
{
if (!lean_is_scalar(v_x_850_))
{
lean_object* v_head_851_; lean_object* v_tail_852_; lean_object* v___x_853_; 
v_head_851_ = lean_ctor_get(v_x_850_, 0);
lean_inc(v_head_851_);
v_tail_852_ = lean_ctor_get(v_x_850_, 1);
lean_inc(v_tail_852_);
lean_dec_ref_known(v_x_850_, 2);
v___x_853_ = l_Lean_Name_appendCore(v_x_849_, v_head_851_);
lean_dec(v_x_849_);
v_x_849_ = v___x_853_;
v_x_850_ = v_tail_852_;
goto _start;
}
else
{
return v_x_849_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_ConfigEval_ConfigItem_getCurrOptionName_spec__0(lean_object* v_a_855_, lean_object* v_a_856_){
_start:
{
if (!lean_is_scalar(v_a_855_))
{
lean_object* v_head_858_; lean_object* v_tail_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_868_; 
v_head_858_ = lean_ctor_get(v_a_855_, 0);
v_tail_859_ = lean_ctor_get(v_a_855_, 1);
v_isSharedCheck_868_ = !lean_is_exclusive(v_a_855_);
if (v_isSharedCheck_868_ == 0)
{
v___x_861_ = v_a_855_;
v_isShared_862_ = v_isSharedCheck_868_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_tail_859_);
lean_inc(v_head_858_);
lean_dec(v_a_855_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_868_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_863_; lean_object* v___x_865_; 
v___x_863_ = l_Lean_Syntax_getId(v_head_858_);
lean_dec(v_head_858_);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 1, v_a_856_);
lean_ctor_set(v___x_861_, 0, v___x_863_);
v___x_865_ = v___x_861_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v___x_863_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v_a_856_);
v___x_865_ = v_reuseFailAlloc_867_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
v_a_855_ = v_tail_859_;
v_a_856_ = v___x_865_;
goto _start;
}
}
}
else
{
lean_object* v___x_857_; 
v___x_857_ = l_List_reverse___redArg(v_a_856_);
return v___x_857_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getCurrOptionName(lean_object* v_item_869_){
_start:
{
lean_object* v_optionComps_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v_optionComps_870_ = lean_ctor_get(v_item_869_, 5);
lean_inc(v_optionComps_870_);
lean_dec_ref(v_item_869_);
v___x_871_ = lean_box(0);
v___x_872_ = lean_box(0);
v___x_873_ = l_List_mapTR_loop___at___00Lean_Elab_ConfigEval_ConfigItem_getCurrOptionName_spec__0(v_optionComps_870_, v___x_872_);
v___x_874_ = l_List_foldl___at___00Lean_Elab_ConfigEval_ConfigItem_getCurrOptionName_spec__1(v___x_871_, v___x_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_shift(lean_object* v_item_875_){
_start:
{
lean_object* v_ref_876_; lean_object* v_option_877_; lean_object* v_value_878_; lean_object* v_bool_x3f_879_; lean_object* v_origOptionName_880_; lean_object* v_optionComps_881_; lean_object* v_prevOptionComps_882_; lean_object* v___y_884_; 
v_ref_876_ = lean_ctor_get(v_item_875_, 0);
lean_inc(v_ref_876_);
v_option_877_ = lean_ctor_get(v_item_875_, 1);
lean_inc(v_option_877_);
v_value_878_ = lean_ctor_get(v_item_875_, 2);
lean_inc(v_value_878_);
v_bool_x3f_879_ = lean_ctor_get(v_item_875_, 3);
lean_inc(v_bool_x3f_879_);
v_origOptionName_880_ = lean_ctor_get(v_item_875_, 4);
lean_inc(v_origOptionName_880_);
v_optionComps_881_ = lean_ctor_get(v_item_875_, 5);
v_prevOptionComps_882_ = lean_ctor_get(v_item_875_, 6);
lean_inc(v_prevOptionComps_882_);
if (!lean_is_scalar(v_optionComps_881_))
{
lean_object* v_tail_901_; 
v_tail_901_ = lean_ctor_get(v_optionComps_881_, 1);
lean_inc(v_tail_901_);
v___y_884_ = v_tail_901_;
goto v___jp_883_;
}
else
{
v___y_884_ = v_optionComps_881_;
goto v___jp_883_;
}
v___jp_883_:
{
lean_object* v___x_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_893_; 
v___x_885_ = l_Lean_Elab_ConfigEval_ConfigItem_root(v_item_875_);
v_isSharedCheck_893_ = !lean_is_exclusive(v_item_875_);
if (v_isSharedCheck_893_ == 0)
{
lean_object* v_unused_894_; lean_object* v_unused_895_; lean_object* v_unused_896_; lean_object* v_unused_897_; lean_object* v_unused_898_; lean_object* v_unused_899_; lean_object* v_unused_900_; 
v_unused_894_ = lean_ctor_get(v_item_875_, 6);
lean_dec(v_unused_894_);
v_unused_895_ = lean_ctor_get(v_item_875_, 5);
lean_dec(v_unused_895_);
v_unused_896_ = lean_ctor_get(v_item_875_, 4);
lean_dec(v_unused_896_);
v_unused_897_ = lean_ctor_get(v_item_875_, 3);
lean_dec(v_unused_897_);
v_unused_898_ = lean_ctor_get(v_item_875_, 2);
lean_dec(v_unused_898_);
v_unused_899_ = lean_ctor_get(v_item_875_, 1);
lean_dec(v_unused_899_);
v_unused_900_ = lean_ctor_get(v_item_875_, 0);
lean_dec(v_unused_900_);
v___x_887_ = v_item_875_;
v_isShared_888_ = v_isSharedCheck_893_;
goto v_resetjp_886_;
}
else
{
lean_dec(v_item_875_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_893_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_889_; lean_object* v___x_891_; 
v___x_889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_885_);
lean_ctor_set(v___x_889_, 1, v_prevOptionComps_882_);
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 6, v___x_889_);
lean_ctor_set(v___x_887_, 5, v___y_884_);
v___x_891_ = v___x_887_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_ref_876_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_option_877_);
lean_ctor_set(v_reuseFailAlloc_892_, 2, v_value_878_);
lean_ctor_set(v_reuseFailAlloc_892_, 3, v_bool_x3f_879_);
lean_ctor_set(v_reuseFailAlloc_892_, 4, v_origOptionName_880_);
lean_ctor_set(v_reuseFailAlloc_892_, 5, v___y_884_);
lean_ctor_set(v_reuseFailAlloc_892_, 6, v___x_889_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
return v___x_891_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_909_, lean_object* v_x_910_){
_start:
{
if (!lean_is_scalar(v_x_910_))
{
lean_object* v_head_911_; lean_object* v_tail_912_; lean_object* v___x_914_; uint8_t v_isShared_915_; uint8_t v_isSharedCheck_934_; 
v_head_911_ = lean_ctor_get(v_x_910_, 0);
v_tail_912_ = lean_ctor_get(v_x_910_, 1);
v_isSharedCheck_934_ = !lean_is_exclusive(v_x_910_);
if (v_isSharedCheck_934_ == 0)
{
v___x_914_ = v_x_910_;
v_isShared_915_ = v_isSharedCheck_934_;
goto v_resetjp_913_;
}
else
{
lean_inc(v_tail_912_);
lean_inc(v_head_911_);
lean_dec(v_x_910_);
v___x_914_ = lean_box(0);
v_isShared_915_ = v_isSharedCheck_934_;
goto v_resetjp_913_;
}
v_resetjp_913_:
{
lean_object* v_before_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_932_; 
v_before_916_ = lean_ctor_get(v_head_911_, 0);
v_isSharedCheck_932_ = !lean_is_exclusive(v_head_911_);
if (v_isSharedCheck_932_ == 0)
{
lean_object* v_unused_933_; 
v_unused_933_ = lean_ctor_get(v_head_911_, 1);
lean_dec(v_unused_933_);
v___x_918_ = v_head_911_;
v_isShared_919_ = v_isSharedCheck_932_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_before_916_);
lean_dec(v_head_911_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_932_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_922_; 
v___x_920_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__0));
if (v_isShared_919_ == 0)
{
lean_ctor_set_tag(v___x_918_, 8);
lean_ctor_set(v___x_918_, 1, v___x_920_);
lean_ctor_set(v___x_918_, 0, v_x_909_);
v___x_922_ = v___x_918_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_x_909_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v___x_920_);
v___x_922_ = v_reuseFailAlloc_931_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
lean_object* v___x_923_; lean_object* v___x_925_; 
v___x_923_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__3));
if (v_isShared_915_ == 0)
{
lean_ctor_set_tag(v___x_914_, 8);
lean_ctor_set(v___x_914_, 1, v___x_923_);
lean_ctor_set(v___x_914_, 0, v___x_922_);
v___x_925_ = v___x_914_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_922_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v___x_923_);
v___x_925_ = v_reuseFailAlloc_930_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_926_ = l_Lean_MessageData_ofSyntax(v_before_916_);
v___x_927_ = l_Lean_indentD(v___x_926_);
v___x_928_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_925_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
v_x_909_ = v___x_928_;
v_x_910_ = v_tail_912_;
goto _start;
}
}
}
}
}
else
{
return v_x_909_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__2(lean_object* v_opts_935_, lean_object* v_opt_936_){
_start:
{
lean_object* v_name_937_; lean_object* v_defValue_938_; lean_object* v_map_939_; lean_object* v___x_940_; 
v_name_937_ = lean_ctor_get(v_opt_936_, 0);
v_defValue_938_ = lean_ctor_get(v_opt_936_, 1);
v_map_939_ = lean_ctor_get(v_opts_935_, 0);
v___x_940_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_939_, v_name_937_);
if (!lean_is_scalar(v___x_940_))
{
lean_object* v_val_942_; 
v_val_942_ = lean_ctor_get(v___x_940_, 0);
lean_inc(v_val_942_);
lean_dec_ref_known(v___x_940_, 1);
if (lean_obj_tag(v_val_942_) == 1)
{
uint8_t v_v_943_; 
v_v_943_ = lean_ctor_get_uint8(v_val_942_, 0);
lean_dec_ref_known(v_val_942_, 0);
return v_v_943_;
}
else
{
uint8_t v___x_944_; 
lean_dec(v_val_942_);
v___x_944_ = lean_unbox(v_defValue_938_);
return v___x_944_;
}
}
else
{
uint8_t v___x_941_; 
v___x_941_ = lean_unbox(v_defValue_938_);
return v___x_941_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_opts_945_, lean_object* v_opt_946_){
_start:
{
uint8_t v_res_947_; lean_object* v_r_948_; 
v_res_947_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__2(v_opts_945_, v_opt_946_);
lean_dec_ref(v_opt_946_);
lean_dec_ref(v_opts_945_);
v_r_948_ = lean_box(v_res_947_);
return v_r_948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg(lean_object* v_msgData_954_, lean_object* v_macroStack_955_, lean_object* v___y_956_){
_start:
{
lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_958_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_956_);
v___x_959_ = l_Lean_Elab_pp_macroStack;
v___x_960_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__2(v___x_958_, v___x_959_);
lean_dec_ref(v___x_958_);
if (v___x_960_ == 0)
{
uint8_t v_tag_961_; 
lean_dec(v_macroStack_955_);
v_tag_961_ = 0;
struct lean_results_1 _res = {v_msgData_954_, v_tag_961_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_955_))
{
lean_object* v_head_963_; lean_object* v_after_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_979_; 
v_head_963_ = lean_ctor_get(v_macroStack_955_, 0);
lean_inc(v_head_963_);
v_after_964_ = lean_ctor_get(v_head_963_, 1);
v_isSharedCheck_979_ = !lean_is_exclusive(v_head_963_);
if (v_isSharedCheck_979_ == 0)
{
lean_object* v_unused_980_; 
v_unused_980_ = lean_ctor_get(v_head_963_, 0);
lean_dec(v_unused_980_);
v___x_966_ = v_head_963_;
v_isShared_967_ = v_isSharedCheck_979_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_after_964_);
lean_dec(v_head_963_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_979_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
lean_object* v___x_968_; lean_object* v___x_970_; 
v___x_968_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3___closed__0));
if (v_isShared_967_ == 0)
{
lean_ctor_set_tag(v___x_966_, 8);
lean_ctor_set(v___x_966_, 1, v___x_968_);
lean_ctor_set(v___x_966_, 0, v_msgData_954_);
v___x_970_ = v___x_966_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_msgData_954_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v___x_968_);
v___x_970_ = v_reuseFailAlloc_978_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v_msgData_975_; lean_object* v___x_976_; uint8_t v_tag_977_; 
v___x_971_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___closed__2));
v___x_972_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_972_, 0, v___x_970_);
lean_ctor_set(v___x_972_, 1, v___x_971_);
v___x_973_ = l_Lean_MessageData_ofSyntax(v_after_964_);
v___x_974_ = l_Lean_indentD(v___x_973_);
v_msgData_975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_975_, 0, v___x_972_);
lean_ctor_set(v_msgData_975_, 1, v___x_974_);
v___x_976_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__3(v_msgData_975_, v_macroStack_955_);
v_tag_977_ = 0;
struct lean_results_1 _res = {v___x_976_, v_tag_977_};
return _res;
}
}
}
else
{
uint8_t v_tag_962_; 
v_tag_962_ = 0;
struct lean_results_1 _res = {v_msgData_954_, v_tag_962_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msgData_981_, lean_object* v_macroStack_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v_res_985_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg(v_msgData_981_, v_macroStack_982_, v___y_983_);
v_res_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_985_, 0, _res.v0);
}
lean_dec_ref(v___y_983_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___redArg(lean_object* v_msg_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v_ref_994_; lean_object* v_macroStack_995_; lean_object* v___x_996_; lean_object* v___y_997_; uint8_t v___y_998_; lean_object* v___y_999_; uint8_t v___y_1000_; lean_object* v___x_1001_; uint8_t v_tag_1002_; 
v_ref_994_ = lean_ctor_get(v___y_991_, 2);
v_macroStack_995_ = lean_ctor_get(v___y_987_, 1);
v___x_996_ = l_Lean_Elab_getBetterRef(v_ref_994_, v_macroStack_995_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0_spec__0(v_msg_986_, v___y_989_, v___y_990_, v___y_991_, v___y_992_);
v___y_997_ = _res.v0;
v___y_998_ = _res.v1;
}
lean_inc(v_macroStack_995_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg(v___y_997_, v_macroStack_995_, v___y_991_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
v___x_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1001_, 0, v___x_996_);
lean_ctor_set(v___x_1001_, 1, v___y_999_);
v_tag_1002_ = 1;
struct lean_results_1 _res = {v___x_1001_, v_tag_1002_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___redArg___boxed(lean_object* v_msg_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_res_1011_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___redArg(v_msg_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
v_res_1011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1011_, 0, _res.v0);
}
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec_ref(v___y_1006_);
lean_dec(v___y_1005_);
lean_dec_ref(v___y_1004_);
return v_res_1011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg(lean_object* v_ref_1012_, lean_object* v_msg_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v_toCold_1021_; lean_object* v_currRecDepth_1022_; lean_object* v_ref_1023_; uint16_t v_optionFlags_1024_; uint8_t v_suppressElabErrors_1025_; uint8_t v_checkDeprecated_1026_; uint8_t v_isRecordingDeps_1027_; lean_object* v_ref_1028_; lean_object* v___x_1029_; lean_object* v___y_1030_; uint8_t v___y_1031_; 
v_toCold_1021_ = lean_ctor_get(v___y_1018_, 0);
v_currRecDepth_1022_ = lean_ctor_get(v___y_1018_, 1);
v_ref_1023_ = lean_ctor_get(v___y_1018_, 2);
v_optionFlags_1024_ = lean_ctor_get_uint16(v___y_1018_, sizeof(void*)*3);
v_suppressElabErrors_1025_ = lean_ctor_get_uint8(v___y_1018_, sizeof(void*)*3 + 2);
v_checkDeprecated_1026_ = lean_ctor_get_uint8(v___y_1018_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1027_ = lean_ctor_get_uint8(v___y_1018_, sizeof(void*)*3 + 4);
v_ref_1028_ = l_Lean_replaceRef(v_ref_1012_, v_ref_1023_);
lean_inc(v_currRecDepth_1022_);
lean_inc_ref(v_toCold_1021_);
v___x_1029_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1029_, 0, v_toCold_1021_);
lean_ctor_set(v___x_1029_, 1, v_currRecDepth_1022_);
lean_ctor_set(v___x_1029_, 2, v_ref_1028_);
lean_ctor_set_uint16(v___x_1029_, sizeof(void*)*3, v_optionFlags_1024_);
lean_ctor_set_uint8(v___x_1029_, sizeof(void*)*3 + 2, v_suppressElabErrors_1025_);
lean_ctor_set_uint8(v___x_1029_, sizeof(void*)*3 + 3, v_checkDeprecated_1026_);
lean_ctor_set_uint8(v___x_1029_, sizeof(void*)*3 + 4, v_isRecordingDeps_1027_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___redArg(v_msg_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___x_1029_, v___y_1019_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
lean_dec_ref_known(v___x_1029_, 3);
struct lean_results_1 _res = {v___y_1030_, v___y_1031_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg___boxed(lean_object* v_ref_1032_, lean_object* v_msg_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg(v_ref_1032_, v_msg_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v_ref_1032_);
return v_res_1041_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__1(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = ((lean_object*)(l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__0));
v___x_1044_ = l_Lean_stringToMessageData(v___x_1043_);
return v___x_1044_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__3(void){
_start:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1046_ = ((lean_object*)(l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__2));
v___x_1047_ = l_Lean_stringToMessageData(v___x_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(lean_object* v_item_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_){
_start:
{
lean_object* v_bool_x3f_1056_; 
v_bool_x3f_1056_ = lean_ctor_get(v_item_1048_, 3);
if (!lean_is_scalar(v_bool_x3f_1056_))
{
lean_object* v_option_1059_; lean_object* v_origOptionName_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___y_1066_; uint8_t v___y_1067_; 
v_option_1059_ = lean_ctor_get(v_item_1048_, 1);
lean_inc(v_option_1059_);
v_origOptionName_1060_ = lean_ctor_get(v_item_1048_, 4);
lean_inc(v_origOptionName_1060_);
lean_dec_ref(v_item_1048_);
v___x_1061_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__1, &l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__1_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__1);
v___x_1062_ = l_Lean_MessageData_ofName(v_origOptionName_1060_);
v___x_1063_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1061_);
lean_ctor_set(v___x_1063_, 1, v___x_1062_);
v___x_1064_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__3, &l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__3_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___closed__3);
v___x_1065_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1063_);
lean_ctor_set(v___x_1065_, 1, v___x_1064_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg(v_option_1059_, v___x_1065_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_);
v___y_1066_ = _res.v0;
v___y_1067_ = _res.v1;
}
lean_dec(v_option_1059_);
struct lean_results_1 _res = {v___y_1066_, v___y_1067_};
return _res;
}
else
{
lean_object* v___x_1057_; uint8_t v_tag_1058_; 
lean_dec_ref(v_item_1048_);
v___x_1057_ = lean_box(0);
v_tag_1058_ = 0;
struct lean_results_1 _res = {v___x_1057_, v_tag_1058_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool___boxed(lean_object* v_item_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_){
_start:
{
lean_object* v_res_1076_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_);
v_res_1076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1076_, 0, _res.v0);
}
lean_dec(v_a_1074_);
lean_dec_ref(v_a_1073_);
lean_dec(v_a_1072_);
lean_dec_ref(v_a_1071_);
lean_dec(v_a_1070_);
lean_dec_ref(v_a_1069_);
return v_res_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0(lean_object* v_00_u03b1_1077_, lean_object* v_ref_1078_, lean_object* v_msg_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg(v_ref_1078_, v_msg_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___boxed(lean_object* v_00_u03b1_1089_, lean_object* v_ref_1090_, lean_object* v_msg_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v_res_1099_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0(v_00_u03b1_1089_, v_ref_1090_, v_msg_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
v_res_1099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1099_, 0, _res.v0);
}
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v_ref_1090_);
return v_res_1099_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0(lean_object* v_00_u03b1_1100_, lean_object* v_msg_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___redArg(v_msg_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1111_, lean_object* v_msg_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_){
_start:
{
lean_object* v_res_1120_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0(v_00_u03b1_1111_, v_msg_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
lean_dec(v___y_1118_);
lean_dec_ref(v___y_1117_);
lean_dec(v___y_1116_);
lean_dec_ref(v___y_1115_);
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
return v_res_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1(lean_object* v_msgData_1121_, lean_object* v_macroStack_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___redArg(v_msgData_1121_, v_macroStack_1122_, v___y_1127_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_1132_, lean_object* v_macroStack_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v_res_1141_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1(v_msgData_1132_, v_macroStack_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v_res_1141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1141_, 0, _res.v0);
}
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
return v_res_1141_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__1(void){
_start:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1143_ = ((lean_object*)(l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__0));
v___x_1144_ = l_Lean_stringToMessageData(v___x_1143_);
return v___x_1144_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3(void){
_start:
{
lean_object* v___x_1146_; lean_object* v___x_1147_; 
v___x_1146_ = ((lean_object*)(l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__2));
v___x_1147_ = l_Lean_stringToMessageData(v___x_1146_);
return v___x_1147_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5(void){
_start:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1149_ = ((lean_object*)(l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__4));
v___x_1150_ = l_Lean_stringToMessageData(v___x_1149_);
return v___x_1150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(lean_object* v_item_1151_, lean_object* v_structName_x3f_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_option_1160_; lean_object* v_origOptionName_1161_; lean_object* v___y_1163_; lean_object* v___y_1164_; lean_object* v___y_1171_; uint8_t v___x_1180_; 
v_option_1160_ = lean_ctor_get(v_item_1151_, 1);
lean_inc(v_option_1160_);
v_origOptionName_1161_ = lean_ctor_get(v_item_1151_, 4);
lean_inc(v_origOptionName_1161_);
lean_dec_ref(v_item_1151_);
v___x_1180_ = l_Lean_Name_isAnonymous(v_origOptionName_1161_);
if (v___x_1180_ == 0)
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1181_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5, &l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5);
v___x_1182_ = l_Lean_MessageData_ofName(v_origOptionName_1161_);
v___x_1183_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1181_);
lean_ctor_set(v___x_1183_, 1, v___x_1182_);
v___x_1184_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28);
v___x_1185_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1183_);
lean_ctor_set(v___x_1185_, 1, v___x_1184_);
v___y_1171_ = v___x_1185_;
goto v___jp_1170_;
}
else
{
lean_object* v___x_1186_; 
lean_dec(v_origOptionName_1161_);
v___x_1186_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30);
v___y_1171_ = v___x_1186_;
goto v___jp_1170_;
}
v___jp_1162_:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___y_1168_; uint8_t v___y_1169_; 
v___x_1165_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__1, &l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__1);
v___x_1166_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1165_);
lean_ctor_set(v___x_1166_, 1, v___y_1163_);
v___x_1167_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
lean_ctor_set(v___x_1167_, 1, v___y_1164_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg(v_option_1160_, v___x_1167_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_, v_a_1158_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
lean_dec(v_option_1160_);
struct lean_results_1 _res = {v___y_1168_, v___y_1169_};
return _res;
}
v___jp_1170_:
{
if (lean_obj_tag(v_structName_x3f_1152_) == 1)
{
lean_object* v_val_1172_; lean_object* v___x_1173_; uint8_t v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v_val_1172_ = lean_ctor_get(v_structName_x3f_1152_, 0);
lean_inc(v_val_1172_);
lean_dec_ref_known(v_structName_x3f_1152_, 1);
v___x_1173_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3, &l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3);
v___x_1174_ = 0;
v___x_1175_ = l_Lean_MessageData_ofConstName(v_val_1172_, v___x_1174_);
v___x_1176_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1173_);
lean_ctor_set(v___x_1176_, 1, v___x_1175_);
v___x_1177_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28);
v___x_1178_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1176_);
lean_ctor_set(v___x_1178_, 1, v___x_1177_);
v___y_1163_ = v___y_1171_;
v___y_1164_ = v___x_1178_;
goto v___jp_1162_;
}
else
{
lean_object* v___x_1179_; 
lean_dec(v_structName_x3f_1152_);
v___x_1179_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30);
v___y_1163_ = v___y_1171_;
v___y_1164_ = v___x_1179_;
goto v___jp_1162_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___boxed(lean_object* v_item_1187_, lean_object* v_structName_x3f_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_){
_start:
{
lean_object* v_res_1196_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(v_item_1187_, v_structName_x3f_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
v_res_1196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1196_, 0, _res.v0);
}
lean_dec(v_a_1194_);
lean_dec_ref(v_a_1193_);
lean_dec(v_a_1192_);
lean_dec_ref(v_a_1191_);
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
return v_res_1196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption(lean_object* v_00_u03b1_1197_, lean_object* v_item_1198_, lean_object* v_structName_x3f_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
return l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(v_item_1198_, v_structName_x3f_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___boxed(lean_object* v_00_u03b1_1209_, lean_object* v_item_1210_, lean_object* v_structName_x3f_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
lean_object* v_res_1219_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption(v_00_u03b1_1209_, v_item_1210_, v_structName_x3f_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_);
v_res_1219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1219_, 0, _res.v0);
}
lean_dec(v_a_1217_);
lean_dec_ref(v_a_1216_);
lean_dec(v_a_1215_);
lean_dec_ref(v_a_1214_);
lean_dec(v_a_1213_);
lean_dec_ref(v_a_1212_);
return v_res_1219_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__1(void){
_start:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = ((lean_object*)(l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__0));
v___x_1222_ = l_Lean_stringToMessageData(v___x_1221_);
return v___x_1222_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__3(void){
_start:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1224_ = ((lean_object*)(l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__2));
v___x_1225_ = l_Lean_stringToMessageData(v___x_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg(lean_object* v_item_1226_, lean_object* v_structName_x3f_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_){
_start:
{
lean_object* v_option_1235_; lean_object* v_origOptionName_1236_; lean_object* v___y_1238_; lean_object* v___y_1239_; lean_object* v___y_1248_; uint8_t v___x_1257_; 
v_option_1235_ = lean_ctor_get(v_item_1226_, 1);
lean_inc(v_option_1235_);
v_origOptionName_1236_ = lean_ctor_get(v_item_1226_, 4);
lean_inc(v_origOptionName_1236_);
lean_dec_ref(v_item_1226_);
v___x_1257_ = l_Lean_Name_isAnonymous(v_origOptionName_1236_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1258_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5, &l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__5);
v___x_1259_ = l_Lean_MessageData_ofName(v_origOptionName_1236_);
v___x_1260_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1258_);
lean_ctor_set(v___x_1260_, 1, v___x_1259_);
v___x_1261_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28);
v___x_1262_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1260_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
v___y_1248_ = v___x_1262_;
goto v___jp_1247_;
}
else
{
lean_object* v___x_1263_; 
lean_dec(v_origOptionName_1236_);
v___x_1263_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30);
v___y_1248_ = v___x_1263_;
goto v___jp_1247_;
}
v___jp_1237_:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___y_1245_; uint8_t v___y_1246_; 
v___x_1240_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__1, &l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__1);
v___x_1241_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1240_);
lean_ctor_set(v___x_1241_, 1, v___y_1238_);
v___x_1242_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1242_, 0, v___x_1241_);
lean_ctor_set(v___x_1242_, 1, v___y_1239_);
v___x_1243_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__3, &l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__3_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___closed__3);
v___x_1244_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1244_, 0, v___x_1242_);
lean_ctor_set(v___x_1244_, 1, v___x_1243_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg(v_option_1235_, v___x_1244_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_);
v___y_1245_ = _res.v0;
v___y_1246_ = _res.v1;
}
lean_dec(v_option_1235_);
struct lean_results_1 _res = {v___y_1245_, v___y_1246_};
return _res;
}
v___jp_1247_:
{
if (lean_obj_tag(v_structName_x3f_1227_) == 1)
{
lean_object* v_val_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v_val_1249_ = lean_ctor_get(v_structName_x3f_1227_, 0);
lean_inc(v_val_1249_);
lean_dec_ref_known(v_structName_x3f_1227_, 1);
v___x_1250_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3, &l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg___closed__3);
v___x_1251_ = 0;
v___x_1252_ = l_Lean_MessageData_ofConstName(v_val_1249_, v___x_1251_);
v___x_1253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1250_);
lean_ctor_set(v___x_1253_, 1, v___x_1252_);
v___x_1254_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28);
v___x_1255_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1255_, 0, v___x_1253_);
lean_ctor_set(v___x_1255_, 1, v___x_1254_);
v___y_1238_ = v___y_1248_;
v___y_1239_ = v___x_1255_;
goto v___jp_1237_;
}
else
{
lean_object* v___x_1256_; 
lean_dec(v_structName_x3f_1227_);
v___x_1256_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__30);
v___y_1238_ = v___y_1248_;
v___y_1239_ = v___x_1256_;
goto v___jp_1237_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg___boxed(lean_object* v_item_1264_, lean_object* v_structName_x3f_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_){
_start:
{
lean_object* v_res_1273_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg(v_item_1264_, v_structName_x3f_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_);
v_res_1273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1273_, 0, _res.v0);
}
lean_dec(v_a_1271_);
lean_dec_ref(v_a_1270_);
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
lean_dec(v_a_1267_);
lean_dec_ref(v_a_1266_);
return v_res_1273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption(lean_object* v_00_u03b1_1274_, lean_object* v_item_1275_, lean_object* v_structName_x3f_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_){
_start:
{
return l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___redArg(v_item_1275_, v_structName_x3f_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption___boxed(lean_object* v_00_u03b1_1286_, lean_object* v_item_1287_, lean_object* v_structName_x3f_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_){
_start:
{
lean_object* v_res_1296_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_throwCannotSetOption(v_00_u03b1_1286_, v_item_1287_, v_structName_x3f_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_);
v_res_1296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1296_, 0, _res.v0);
}
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec(v_a_1292_);
lean_dec_ref(v_a_1291_);
lean_dec(v_a_1290_);
lean_dec_ref(v_a_1289_);
return v_res_1296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo___lam__0(lean_object* v_projFn_1297_, lean_object* v___x_1298_, lean_object* v_newName_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; 
v___x_1305_ = l_Lean_Name_getPrefix(v_newName_1299_);
v___x_1306_ = l_Lean_Name_getPrefix(v_projFn_1297_);
v___x_1307_ = lean_name_eq(v___x_1305_, v___x_1306_);
lean_dec(v___x_1306_);
lean_dec(v___x_1305_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; uint8_t v_tag_1309_; 
lean_dec(v___x_1298_);
v___x_1308_ = l_Lean_MessageData_nil;
v_tag_1309_ = 0;
struct lean_results_1 _res = {v___x_1308_, v_tag_1309_};
return _res;
}
else
{
lean_object* v___x_1310_; 
v___x_1310_ = l_Lean_Name_getString_x21(v_newName_1299_);
return l_Lean_Linter_mkReplacementHint___redArg(v___x_1298_, v___x_1310_, v___y_1302_, v___y_1303_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo___lam__0___boxed(lean_object* v_projFn_1313_, lean_object* v___x_1314_, lean_object* v_newName_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
lean_object* v_res_1321_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo___lam__0(v_projFn_1313_, v___x_1314_, v_newName_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
v_res_1321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1321_, 0, _res.v0);
}
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec(v_newName_1315_);
lean_dec(v_projFn_1313_);
return v_res_1321_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_1322_; 
v___x_1322_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1322_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_1324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1324_, 0, v___x_1323_);
return v___x_1324_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1325_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_1326_ = lean_unsigned_to_nat(0u);
v___x_1327_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
lean_ctor_set(v___x_1327_, 1, v___x_1326_);
lean_ctor_set(v___x_1327_, 2, v___x_1326_);
lean_ctor_set(v___x_1327_, 3, v___x_1326_);
lean_ctor_set(v___x_1327_, 4, v___x_1325_);
lean_ctor_set(v___x_1327_, 5, v___x_1325_);
lean_ctor_set(v___x_1327_, 6, v___x_1325_);
lean_ctor_set(v___x_1327_, 7, v___x_1325_);
lean_ctor_set(v___x_1327_, 8, v___x_1325_);
lean_ctor_set(v___x_1327_, 9, v___x_1325_);
lean_ctor_set(v___x_1327_, 10, v___x_1325_);
return v___x_1327_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1328_ = lean_unsigned_to_nat(32u);
v___x_1329_ = lean_mk_empty_array_with_capacity(v___x_1328_);
v___x_1330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1329_);
return v___x_1330_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4(void){
_start:
{
size_t v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1331_ = ((size_t)5ULL);
v___x_1332_ = lean_unsigned_to_nat(0u);
v___x_1333_ = lean_unsigned_to_nat(32u);
v___x_1334_ = lean_mk_empty_array_with_capacity(v___x_1333_);
v___x_1335_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3);
v___x_1336_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1336_, 0, v___x_1335_);
lean_ctor_set(v___x_1336_, 1, v___x_1334_);
lean_ctor_set(v___x_1336_, 2, v___x_1332_);
lean_ctor_set(v___x_1336_, 3, v___x_1332_);
lean_ctor_set_usize(v___x_1336_, 4, v___x_1331_);
return v___x_1336_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5(void){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1337_ = lean_box(1);
v___x_1338_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4);
v___x_1339_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_1340_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1339_);
lean_ctor_set(v___x_1340_, 1, v___x_1338_);
lean_ctor_set(v___x_1340_, 2, v___x_1337_);
return v___x_1340_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7(void){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6));
v___x_1343_ = l_Lean_stringToMessageData(v___x_1342_);
return v___x_1343_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9(void){
_start:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1345_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8));
v___x_1346_ = l_Lean_stringToMessageData(v___x_1345_);
return v___x_1346_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; 
v___x_1348_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10));
v___x_1349_ = l_Lean_stringToMessageData(v___x_1348_);
return v___x_1349_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13(void){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1351_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12));
v___x_1352_ = l_Lean_stringToMessageData(v___x_1351_);
return v___x_1352_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15(void){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; 
v___x_1354_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14));
v___x_1355_ = l_Lean_stringToMessageData(v___x_1354_);
return v___x_1355_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17(void){
_start:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1357_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16));
v___x_1358_ = l_Lean_stringToMessageData(v___x_1357_);
return v___x_1358_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19(void){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1360_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18));
v___x_1361_ = l_Lean_stringToMessageData(v___x_1360_);
return v___x_1361_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21(void){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1363_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20));
v___x_1364_ = l_Lean_stringToMessageData(v___x_1363_);
return v___x_1364_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23(void){
_start:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1366_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22));
v___x_1367_ = l_Lean_stringToMessageData(v___x_1366_);
return v___x_1367_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__25(void){
_start:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1369_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24));
v___x_1370_ = l_Lean_stringToMessageData(v___x_1369_);
return v___x_1370_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__27(void){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__26));
v___x_1373_ = l_Lean_stringToMessageData(v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(lean_object* v_msg_1374_, lean_object* v_declHint_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v_env_1380_; uint8_t v___x_1381_; 
v___x_1378_ = lean_box(0);
v___x_1379_ = lean_st_ref_get(v___y_1376_);
v_env_1380_ = lean_ctor_get(v___x_1379_, 0);
lean_inc_ref(v_env_1380_);
lean_dec(v___x_1379_);
v___x_1381_ = l_Lean_Name_isAnonymous(v_declHint_1375_);
if (v___x_1381_ == 0)
{
uint8_t v_isExporting_1382_; 
v_isExporting_1382_ = lean_ctor_get_uint8(v_env_1380_, sizeof(void*)*13);
if (v_isExporting_1382_ == 0)
{
uint8_t v_tag_1383_; 
lean_dec_ref(v_env_1380_);
lean_dec(v_declHint_1375_);
v_tag_1383_ = 0;
struct lean_results_1 _res = {v_msg_1374_, v_tag_1383_};
return _res;
}
else
{
lean_object* v___x_1384_; uint8_t v___x_1385_; 
lean_inc_ref(v_env_1380_);
v___x_1384_ = l_Lean_Environment_setExporting(v_env_1380_, v___x_1381_);
v___x_1385_ = l_Lean_Environment_contains(v___x_1384_, v_declHint_1375_, v_isExporting_1382_);
if (v___x_1385_ == 0)
{
uint8_t v_tag_1386_; 
lean_dec_ref(v___x_1384_);
lean_dec_ref(v_env_1380_);
lean_dec(v_declHint_1375_);
v_tag_1386_ = 0;
struct lean_results_1 _res = {v_msg_1374_, v_tag_1386_};
return _res;
}
else
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v_c_1392_; lean_object* v___x_1393_; 
v___x_1387_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2);
v___x_1388_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5);
v___x_1389_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1384_);
v___x_1390_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1384_);
lean_ctor_set(v___x_1390_, 1, v___x_1387_);
lean_ctor_set(v___x_1390_, 2, v___x_1388_);
lean_ctor_set(v___x_1390_, 3, v___x_1389_);
lean_inc(v_declHint_1375_);
v___x_1391_ = l_Lean_MessageData_ofConstName(v_declHint_1375_, v___x_1381_);
v_c_1392_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1392_, 0, v___x_1390_);
lean_ctor_set(v_c_1392_, 1, v___x_1391_);
v___x_1393_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1384_, v_declHint_1375_);
lean_dec_ref(v___x_1384_);
if (!lean_is_scalar(v___x_1393_))
{
lean_object* v_val_1401_; lean_object* v___x_1402_; lean_object* v_modules_1403_; lean_object* v_moduleNames_1404_; lean_object* v_mod_1405_; uint8_t v___x_1418_; 
v_val_1401_ = lean_ctor_get(v___x_1393_, 0);
lean_inc(v_val_1401_);
lean_dec_ref_known(v___x_1393_, 1);
v___x_1402_ = l_Lean_Environment_header(v_env_1380_);
lean_dec_ref(v_env_1380_);
v_modules_1403_ = lean_ctor_get(v___x_1402_, 3);
lean_inc_ref(v_modules_1403_);
v_moduleNames_1404_ = lean_ctor_get(v___x_1402_, 4);
lean_inc_ref(v_moduleNames_1404_);
lean_dec_ref(v___x_1402_);
v_mod_1405_ = lean_array_get(v___x_1378_, v_moduleNames_1404_, v_val_1401_);
lean_dec_ref(v_moduleNames_1404_);
v___x_1418_ = l_Lean_isPrivateName(v_declHint_1375_);
lean_dec(v_declHint_1375_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; uint8_t v___x_1420_; 
v___x_1419_ = lean_array_get_size(v_modules_1403_);
v___x_1420_ = lean_nat_dec_lt(v_val_1401_, v___x_1419_);
if (v___x_1420_ == 0)
{
lean_dec_ref(v_modules_1403_);
lean_dec(v_val_1401_);
goto v___jp_1406_;
}
else
{
lean_object* v___x_1421_; lean_object* v_toImport_1422_; uint8_t v_isExported_1423_; 
v___x_1421_ = lean_array_fget(v_modules_1403_, v_val_1401_);
lean_dec(v_val_1401_);
lean_dec_ref(v_modules_1403_);
v_toImport_1422_ = lean_ctor_get(v___x_1421_, 0);
lean_inc_ref(v_toImport_1422_);
lean_dec(v___x_1421_);
v_isExported_1423_ = lean_ctor_get_uint8(v_toImport_1422_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1422_);
if (v_isExported_1423_ == 0)
{
goto v___jp_1406_;
}
else
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; uint8_t v_tag_1437_; 
v___x_1424_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17);
v___x_1425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
lean_ctor_set(v___x_1425_, 1, v_c_1392_);
v___x_1426_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19);
v___x_1427_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1427_, 0, v___x_1425_);
lean_ctor_set(v___x_1427_, 1, v___x_1426_);
v___x_1428_ = l_Lean_MessageData_ofName(v_mod_1405_);
lean_inc_ref(v___x_1428_);
v___x_1429_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1429_, 0, v___x_1427_);
lean_ctor_set(v___x_1429_, 1, v___x_1428_);
v___x_1430_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21);
v___x_1431_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1429_);
lean_ctor_set(v___x_1431_, 1, v___x_1430_);
v___x_1432_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1432_, 0, v___x_1431_);
lean_ctor_set(v___x_1432_, 1, v___x_1428_);
v___x_1433_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23);
v___x_1434_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1434_, 0, v___x_1432_);
lean_ctor_set(v___x_1434_, 1, v___x_1433_);
v___x_1435_ = l_Lean_MessageData_note(v___x_1434_);
v___x_1436_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1436_, 0, v_msg_1374_);
lean_ctor_set(v___x_1436_, 1, v___x_1435_);
v_tag_1437_ = 0;
struct lean_results_1 _res = {v___x_1436_, v_tag_1437_};
return _res;
}
}
}
else
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v_tag_1448_; 
lean_dec_ref(v_modules_1403_);
lean_dec(v_val_1401_);
v___x_1438_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7);
v___x_1439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1438_);
lean_ctor_set(v___x_1439_, 1, v_c_1392_);
v___x_1440_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__25);
v___x_1441_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1441_, 0, v___x_1439_);
lean_ctor_set(v___x_1441_, 1, v___x_1440_);
v___x_1442_ = l_Lean_MessageData_ofName(v_mod_1405_);
v___x_1443_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1443_, 0, v___x_1441_);
lean_ctor_set(v___x_1443_, 1, v___x_1442_);
v___x_1444_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__27);
v___x_1445_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1443_);
lean_ctor_set(v___x_1445_, 1, v___x_1444_);
v___x_1446_ = l_Lean_MessageData_note(v___x_1445_);
v___x_1447_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1447_, 0, v_msg_1374_);
lean_ctor_set(v___x_1447_, 1, v___x_1446_);
v_tag_1448_ = 0;
struct lean_results_1 _res = {v___x_1447_, v_tag_1448_};
return _res;
}
v___jp_1406_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; uint8_t v_tag_1417_; 
v___x_1407_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11);
v___x_1408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1408_, 0, v___x_1407_);
lean_ctor_set(v___x_1408_, 1, v_c_1392_);
v___x_1409_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13);
v___x_1410_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1408_);
lean_ctor_set(v___x_1410_, 1, v___x_1409_);
v___x_1411_ = l_Lean_MessageData_ofName(v_mod_1405_);
v___x_1412_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1410_);
lean_ctor_set(v___x_1412_, 1, v___x_1411_);
v___x_1413_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15);
v___x_1414_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1412_);
lean_ctor_set(v___x_1414_, 1, v___x_1413_);
v___x_1415_ = l_Lean_MessageData_note(v___x_1414_);
v___x_1416_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1416_, 0, v_msg_1374_);
lean_ctor_set(v___x_1416_, 1, v___x_1415_);
v_tag_1417_ = 0;
struct lean_results_1 _res = {v___x_1416_, v_tag_1417_};
return _res;
}
}
else
{
lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; uint8_t v_tag_1400_; 
lean_dec_ref(v_env_1380_);
lean_dec(v_declHint_1375_);
v___x_1394_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7);
v___x_1395_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1394_);
lean_ctor_set(v___x_1395_, 1, v_c_1392_);
v___x_1396_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9);
v___x_1397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1397_, 0, v___x_1395_);
lean_ctor_set(v___x_1397_, 1, v___x_1396_);
v___x_1398_ = l_Lean_MessageData_note(v___x_1397_);
v___x_1399_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1399_, 0, v_msg_1374_);
lean_ctor_set(v___x_1399_, 1, v___x_1398_);
v_tag_1400_ = 0;
struct lean_results_1 _res = {v___x_1399_, v_tag_1400_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1449_; 
lean_dec_ref(v_env_1380_);
lean_dec(v_declHint_1375_);
v_tag_1449_ = 0;
struct lean_results_1 _res = {v_msg_1374_, v_tag_1449_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_msg_1450_, lean_object* v_declHint_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
lean_object* v_res_1454_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(v_msg_1450_, v_declHint_1451_, v___y_1452_);
v_res_1454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1454_, 0, _res.v0);
}
lean_dec(v___y_1452_);
return v_res_1454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8(lean_object* v_msg_1455_, lean_object* v_declHint_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_){
_start:
{
lean_object* v___y_1464_; uint8_t v___y_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v_tag_1468_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(v_msg_1455_, v_declHint_1456_, v___y_1462_);
v___y_1464_ = _res.v0;
v___y_1465_ = _res.v1;
}
v___x_1466_ = l_Lean_unknownIdentifierMessageTag;
v___x_1467_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set(v___x_1467_, 1, v___y_1464_);
v_tag_1468_ = 0;
struct lean_results_1 _res = {v___x_1467_, v_tag_1468_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8___boxed(lean_object* v_msg_1469_, lean_object* v_declHint_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v_res_1478_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8(v_msg_1469_, v_declHint_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
v_res_1478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1478_, 0, _res.v0);
}
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1475_);
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1473_);
lean_dec(v___y_1472_);
lean_dec_ref(v___y_1471_);
return v_res_1478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(lean_object* v_ref_1479_, lean_object* v_msg_1480_, lean_object* v_declHint_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
lean_object* v___y_1489_; uint8_t v___y_1490_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8(v_msg_1480_, v_declHint_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_);
v___y_1489_ = _res.v0;
v___y_1490_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg(v_ref_1479_, v___y_1489_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object* v_ref_1493_, lean_object* v_msg_1494_, lean_object* v_declHint_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
lean_object* v_res_1503_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(v_ref_1493_, v_msg_1494_, v_declHint_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_);
v_res_1503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1503_, 0, _res.v0);
}
lean_dec(v___y_1501_);
lean_dec_ref(v___y_1500_);
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
lean_dec(v_ref_1493_);
return v_res_1503_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; 
v___x_1505_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__0));
v___x_1506_ = l_Lean_stringToMessageData(v___x_1505_);
return v___x_1506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_ref_1507_, lean_object* v_constName_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_){
_start:
{
lean_object* v___x_1516_; uint8_t v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1516_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1);
v___x_1517_ = 0;
lean_inc(v_constName_1508_);
v___x_1518_ = l_Lean_MessageData_ofConstName(v_constName_1508_, v___x_1517_);
v___x_1519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1516_);
lean_ctor_set(v___x_1519_, 1, v___x_1518_);
v___x_1520_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28, &l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__28);
v___x_1521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1519_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(v_ref_1507_, v___x_1521_, v_constName_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_ref_1524_, lean_object* v_constName_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_){
_start:
{
lean_object* v_res_1533_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(v_ref_1524_, v_constName_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
v_res_1533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1533_, 0, _res.v0);
}
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
lean_dec(v___y_1529_);
lean_dec_ref(v___y_1528_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec(v_ref_1524_);
return v_res_1533_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_constName_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_){
_start:
{
lean_object* v_ref_1542_; 
v_ref_1542_ = lean_ctor_get(v___y_1539_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(v_ref_1542_, v_constName_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_constName_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_){
_start:
{
lean_object* v_res_1553_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___redArg(v_constName_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_);
v_res_1553_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1553_, 0, _res.v0);
}
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1548_);
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
return v_res_1553_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1(lean_object* v_constName_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
lean_object* v___x_1562_; lean_object* v_env_1563_; uint8_t v___x_1564_; lean_object* v___x_1565_; 
v___x_1562_ = lean_st_ref_get(v___y_1560_);
v_env_1563_ = lean_ctor_get(v___x_1562_, 0);
lean_inc_ref(v_env_1563_);
lean_dec(v___x_1562_);
v___x_1564_ = 0;
v___x_1565_ = l_Lean_Environment_findConstVal_x3f(v_env_1563_, v_constName_1554_, v___x_1564_);
lean_dec_ref(v_env_1563_);
if (!lean_is_scalar(v___x_1565_))
{
lean_object* v_val_1568_; uint8_t v_tag_1569_; 
lean_dec(v_constName_1554_);
v_val_1568_ = lean_ctor_get(v___x_1565_, 0);
lean_inc(v_val_1568_);
lean_dec_ref_known(v___x_1565_, 1);
v_tag_1569_ = 0;
struct lean_results_1 _res = {v_val_1568_, v_tag_1569_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___redArg(v_constName_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1___boxed(lean_object* v_constName_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
lean_object* v_res_1578_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1(v_constName_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec_ref(v___y_1573_);
lean_dec(v___y_1572_);
lean_dec_ref(v___y_1571_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__2(lean_object* v_a_1579_, lean_object* v_a_1580_){
_start:
{
if (!lean_is_scalar(v_a_1579_))
{
lean_object* v_head_1582_; lean_object* v_tail_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1592_; 
v_head_1582_ = lean_ctor_get(v_a_1579_, 0);
v_tail_1583_ = lean_ctor_get(v_a_1579_, 1);
v_isSharedCheck_1592_ = !lean_is_exclusive(v_a_1579_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1585_ = v_a_1579_;
v_isShared_1586_ = v_isSharedCheck_1592_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_tail_1583_);
lean_inc(v_head_1582_);
lean_dec(v_a_1579_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1592_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v___x_1587_; lean_object* v___x_1589_; 
v___x_1587_ = l_Lean_mkLevelParam(v_head_1582_);
if (v_isShared_1586_ == 0)
{
lean_ctor_set(v___x_1585_, 1, v_a_1580_);
lean_ctor_set(v___x_1585_, 0, v___x_1587_);
v___x_1589_ = v___x_1585_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v___x_1587_);
lean_ctor_set(v_reuseFailAlloc_1591_, 1, v_a_1580_);
v___x_1589_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
v_a_1579_ = v_tail_1583_;
v_a_1580_ = v___x_1589_;
goto _start;
}
}
}
else
{
lean_object* v___x_1581_; 
v___x_1581_ = l_List_reverse___redArg(v_a_1580_);
return v___x_1581_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0(lean_object* v_constName_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_){
_start:
{
lean_object* v___y_1601_; uint8_t v___y_1602_; 
lean_inc(v_constName_1593_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1(v_constName_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_);
v___y_1601_ = _res.v0;
v___y_1602_ = _res.v1;
}
if (v___y_1602_ == 0)
{
lean_object* v_levelParams_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; uint8_t v_tag_1607_; 
v_levelParams_1603_ = lean_ctor_get(v___y_1601_, 1);
lean_inc(v_levelParams_1603_);
lean_dec(v___y_1601_);
v___x_1604_ = lean_box(0);
v___x_1605_ = l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__2(v_levelParams_1603_, v___x_1604_);
v___x_1606_ = l_Lean_mkConst(v_constName_1593_, v___x_1605_);
v_tag_1607_ = 0;
struct lean_results_1 _res = {v___x_1606_, v_tag_1607_};
return _res;
}
else
{
uint8_t v_tag_1608_; 
lean_dec(v_constName_1593_);
v_tag_1608_ = 1;
struct lean_results_1 _res = {v___y_1601_, v_tag_1608_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0___boxed(lean_object* v_constName_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_){
_start:
{
lean_object* v_res_1617_; 
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0(v_constName_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
v_res_1617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1617_, 0, _res.v0);
}
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
return v_res_1617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___redArg(lean_object* v_t_1618_, lean_object* v___y_1619_){
_start:
{
lean_object* v___x_1621_; lean_object* v_infoState_1622_; uint8_t v_enabled_1623_; 
v___x_1621_ = lean_st_ref_get(v___y_1619_);
v_infoState_1622_ = lean_ctor_get(v___x_1621_, 8);
lean_inc_ref(v_infoState_1622_);
lean_dec(v___x_1621_);
v_enabled_1623_ = lean_ctor_get_uint8(v_infoState_1622_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1622_);
if (v_enabled_1623_ == 0)
{
lean_object* v___x_1624_; uint8_t v_tag_1625_; 
lean_dec_ref(v_t_1618_);
v___x_1624_ = lean_box(0);
v_tag_1625_ = 0;
struct lean_results_1 _res = {v___x_1624_, v_tag_1625_};
return _res;
}
else
{
lean_object* v___x_1626_; lean_object* v_infoState_1627_; lean_object* v_env_1628_; lean_object* v_nextMacroScope_1629_; lean_object* v_ngen_1630_; lean_object* v_auxDeclNGen_1631_; lean_object* v_traceState_1632_; lean_object* v_cache_1633_; lean_object* v_recordedDeps_1634_; lean_object* v_messages_1635_; lean_object* v_snapshotTasks_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1658_; 
v___x_1626_ = lean_st_ref_take(v___y_1619_);
v_infoState_1627_ = lean_ctor_get(v___x_1626_, 8);
v_env_1628_ = lean_ctor_get(v___x_1626_, 0);
v_nextMacroScope_1629_ = lean_ctor_get(v___x_1626_, 1);
v_ngen_1630_ = lean_ctor_get(v___x_1626_, 2);
v_auxDeclNGen_1631_ = lean_ctor_get(v___x_1626_, 3);
v_traceState_1632_ = lean_ctor_get(v___x_1626_, 4);
v_cache_1633_ = lean_ctor_get(v___x_1626_, 5);
v_recordedDeps_1634_ = lean_ctor_get(v___x_1626_, 6);
v_messages_1635_ = lean_ctor_get(v___x_1626_, 7);
v_snapshotTasks_1636_ = lean_ctor_get(v___x_1626_, 9);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1626_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1638_ = v___x_1626_;
v_isShared_1639_ = v_isSharedCheck_1658_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_snapshotTasks_1636_);
lean_inc(v_infoState_1627_);
lean_inc(v_messages_1635_);
lean_inc(v_recordedDeps_1634_);
lean_inc(v_cache_1633_);
lean_inc(v_traceState_1632_);
lean_inc(v_auxDeclNGen_1631_);
lean_inc(v_ngen_1630_);
lean_inc(v_nextMacroScope_1629_);
lean_inc(v_env_1628_);
lean_dec(v___x_1626_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1658_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
uint8_t v_enabled_1640_; lean_object* v_assignment_1641_; lean_object* v_lazyAssignment_1642_; lean_object* v_trees_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1657_; 
v_enabled_1640_ = lean_ctor_get_uint8(v_infoState_1627_, sizeof(void*)*3);
v_assignment_1641_ = lean_ctor_get(v_infoState_1627_, 0);
v_lazyAssignment_1642_ = lean_ctor_get(v_infoState_1627_, 1);
v_trees_1643_ = lean_ctor_get(v_infoState_1627_, 2);
v_isSharedCheck_1657_ = !lean_is_exclusive(v_infoState_1627_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1645_ = v_infoState_1627_;
v_isShared_1646_ = v_isSharedCheck_1657_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_trees_1643_);
lean_inc(v_lazyAssignment_1642_);
lean_inc(v_assignment_1641_);
lean_dec(v_infoState_1627_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1657_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1650_; 
v___x_1647_ = lean_box(0);
v___x_1648_ = l_Lean_PersistentArray_push___redArg(v_trees_1643_, v_t_1618_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 2, v___x_1648_);
v___x_1650_ = v___x_1645_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_assignment_1641_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_lazyAssignment_1642_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v___x_1648_);
lean_ctor_set_uint8(v_reuseFailAlloc_1656_, sizeof(void*)*3, v_enabled_1640_);
v___x_1650_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1652_; 
if (v_isShared_1639_ == 0)
{
lean_ctor_set(v___x_1638_, 8, v___x_1650_);
v___x_1652_ = v___x_1638_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_env_1628_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v_nextMacroScope_1629_);
lean_ctor_set(v_reuseFailAlloc_1655_, 2, v_ngen_1630_);
lean_ctor_set(v_reuseFailAlloc_1655_, 3, v_auxDeclNGen_1631_);
lean_ctor_set(v_reuseFailAlloc_1655_, 4, v_traceState_1632_);
lean_ctor_set(v_reuseFailAlloc_1655_, 5, v_cache_1633_);
lean_ctor_set(v_reuseFailAlloc_1655_, 6, v_recordedDeps_1634_);
lean_ctor_set(v_reuseFailAlloc_1655_, 7, v_messages_1635_);
lean_ctor_set(v_reuseFailAlloc_1655_, 8, v___x_1650_);
lean_ctor_set(v_reuseFailAlloc_1655_, 9, v_snapshotTasks_1636_);
v___x_1652_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1653_; uint8_t v_tag_1654_; 
v___x_1653_ = lean_st_ref_put(v___y_1619_, v___x_1652_);
v_tag_1654_ = 0;
struct lean_results_1 _res = {v___x_1647_, v_tag_1654_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_t_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_res_1662_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___redArg(v_t_1659_, v___y_1660_);
v_res_1662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1662_, 0, _res.v0);
}
lean_dec(v___y_1660_);
return v_res_1662_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; 
v___x_1663_ = lean_unsigned_to_nat(32u);
v___x_1664_ = lean_mk_empty_array_with_capacity(v___x_1663_);
v___x_1665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1664_);
return v___x_1665_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1(void){
_start:
{
size_t v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1666_ = ((size_t)5ULL);
v___x_1667_ = lean_unsigned_to_nat(0u);
v___x_1668_ = lean_unsigned_to_nat(32u);
v___x_1669_ = lean_mk_empty_array_with_capacity(v___x_1668_);
v___x_1670_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__0, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__0_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__0);
v___x_1671_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1671_, 0, v___x_1670_);
lean_ctor_set(v___x_1671_, 1, v___x_1669_);
lean_ctor_set(v___x_1671_, 2, v___x_1667_);
lean_ctor_set(v___x_1671_, 3, v___x_1667_);
lean_ctor_set_usize(v___x_1671_, 4, v___x_1666_);
return v___x_1671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1(lean_object* v_t_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_){
_start:
{
lean_object* v___x_1680_; lean_object* v_infoState_1681_; uint8_t v_enabled_1682_; 
v___x_1680_ = lean_st_ref_get(v___y_1678_);
v_infoState_1681_ = lean_ctor_get(v___x_1680_, 8);
lean_inc_ref(v_infoState_1681_);
lean_dec(v___x_1680_);
v_enabled_1682_ = lean_ctor_get_uint8(v_infoState_1681_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1681_);
if (v_enabled_1682_ == 0)
{
lean_object* v___x_1683_; uint8_t v_tag_1684_; 
lean_dec_ref(v_t_1672_);
v___x_1683_ = lean_box(0);
v_tag_1684_ = 0;
struct lean_results_1 _res = {v___x_1683_, v_tag_1684_};
return _res;
}
else
{
lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1685_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1);
v___x_1686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1686_, 0, v_t_1672_);
lean_ctor_set(v___x_1686_, 1, v___x_1685_);
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___redArg(v___x_1686_, v___y_1678_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___boxed(lean_object* v_t_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v_res_1697_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1(v_t_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_);
v_res_1697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1697_, 0, _res.v0);
}
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
return v_res_1697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0(lean_object* v_stx_1698_, lean_object* v_n_1699_, lean_object* v_expectedType_x3f_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v___y_1708_; uint8_t v___y_1709_; 
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0(v_n_1699_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_);
v___y_1708_ = _res.v0;
v___y_1709_ = _res.v1;
}
if (v___y_1709_ == 0)
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; uint8_t v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1710_ = lean_box(0);
v___x_1711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1710_);
lean_ctor_set(v___x_1711_, 1, v_stx_1698_);
v___x_1712_ = l_Lean_LocalContext_empty;
v___x_1713_ = 0;
v___x_1714_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1714_, 0, v___x_1711_);
lean_ctor_set(v___x_1714_, 1, v___x_1712_);
lean_ctor_set(v___x_1714_, 2, v_expectedType_x3f_1700_);
lean_ctor_set(v___x_1714_, 3, v___y_1708_);
lean_ctor_set_uint8(v___x_1714_, sizeof(void*)*4, v___x_1713_);
lean_ctor_set_uint8(v___x_1714_, sizeof(void*)*4 + 1, v___x_1713_);
v___x_1715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
return l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1(v___x_1715_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_);
}
else
{
uint8_t v_tag_1718_; 
lean_dec(v_expectedType_x3f_1700_);
lean_dec(v_stx_1698_);
v_tag_1718_ = 1;
struct lean_results_1 _res = {v___y_1708_, v_tag_1718_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0___boxed(lean_object* v_stx_1719_, lean_object* v_n_1720_, lean_object* v_expectedType_x3f_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
lean_object* v_res_1729_; 
{
struct lean_results_1 _res = l_Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0(v_stx_1719_, v_n_1720_, v_expectedType_x3f_1721_, v___y_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_);
v_res_1729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1729_, 0, _res.v0);
}
lean_dec(v___y_1727_);
lean_dec_ref(v___y_1726_);
lean_dec(v___y_1725_);
lean_dec_ref(v___y_1724_);
lean_dec(v___y_1723_);
lean_dec_ref(v___y_1722_);
return v_res_1729_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(lean_object* v_item_1730_, lean_object* v_projFn_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_){
_start:
{
lean_object* v___y_1740_; lean_object* v___y_1741_; lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v___x_1749_; lean_object* v_env_1750_; uint8_t v___x_1751_; uint8_t v___x_1752_; 
v___x_1749_ = lean_st_ref_get(v_a_1737_);
v_env_1750_ = lean_ctor_get(v___x_1749_, 0);
lean_inc_ref(v_env_1750_);
lean_dec(v___x_1749_);
v___x_1751_ = 1;
v___x_1752_ = l_Lean_Environment_contains(v_env_1750_, v_projFn_1731_, v___x_1751_);
lean_dec_ref(v_env_1750_);
if (v___x_1752_ == 0)
{
lean_object* v___x_1753_; uint8_t v_tag_1754_; 
lean_dec(v_projFn_1731_);
v___x_1753_ = lean_box(0);
v_tag_1754_ = 0;
struct lean_results_1 _res = {v___x_1753_, v_tag_1754_};
return _res;
}
else
{
lean_object* v___x_1755_; lean_object* v_infoState_1756_; uint8_t v_enabled_1757_; 
v___x_1755_ = lean_st_ref_get(v_a_1737_);
v_infoState_1756_ = lean_ctor_get(v___x_1755_, 8);
lean_inc_ref(v_infoState_1756_);
lean_dec(v___x_1755_);
v_enabled_1757_ = lean_ctor_get_uint8(v_infoState_1756_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1756_);
if (v_enabled_1757_ == 0)
{
v___y_1740_ = v_a_1734_;
v___y_1741_ = v_a_1735_;
v___y_1742_ = v_a_1736_;
v___y_1743_ = v_a_1737_;
goto v___jp_1739_;
}
else
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___y_1760_; uint8_t v___y_1761_; 
v___x_1758_ = l_Lean_Elab_ConfigEval_ConfigItem_root(v_item_1730_);
v___x_1759_ = lean_box(0);
lean_inc(v_projFn_1731_);
{
struct lean_results_1 _res = l_Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0(v___x_1758_, v_projFn_1731_, v___x_1759_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_);
v___y_1760_ = _res.v0;
v___y_1761_ = _res.v1;
}
if (v___y_1761_ == 0)
{
lean_dec(v___y_1760_);
v___y_1740_ = v_a_1734_;
v___y_1741_ = v_a_1735_;
v___y_1742_ = v_a_1736_;
v___y_1743_ = v_a_1737_;
goto v___jp_1739_;
}
else
{
lean_dec(v_projFn_1731_);
struct lean_results_1 _res = {v___y_1760_, v___y_1761_};
return _res;
}
}
}
v___jp_1739_:
{
lean_object* v___x_1744_; lean_object* v___f_1745_; lean_object* v___x_1746_; lean_object* v___y_1747_; uint8_t v___y_1748_; 
v___x_1744_ = l_Lean_Elab_ConfigEval_ConfigItem_root(v_item_1730_);
lean_inc(v___x_1744_);
lean_inc(v_projFn_1731_);
v___f_1745_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1745_, 0, v_projFn_1731_);
lean_closure_set(v___f_1745_, 1, v___x_1744_);
v___x_1746_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1746_, 0, v___f_1745_);
{
struct lean_results_1 _res = l_Lean_Linter_checkDeprecatedAt(v___x_1744_, v_projFn_1731_, v___x_1746_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_);
v___y_1747_ = _res.v0;
v___y_1748_ = _res.v1;
}
lean_dec(v___x_1744_);
struct lean_results_1 _res = {v___y_1747_, v___y_1748_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo___boxed(lean_object* v_item_1762_, lean_object* v_projFn_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1762_, v_projFn_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
lean_dec(v_a_1769_);
lean_dec_ref(v_a_1768_);
lean_dec(v_a_1767_);
lean_dec_ref(v_a_1766_);
lean_dec(v_a_1765_);
lean_dec_ref(v_a_1764_);
lean_dec_ref(v_item_1762_);
return v_res_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4(lean_object* v_t_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___redArg(v_t_1772_, v___y_1778_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4___boxed(lean_object* v_t_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_){
_start:
{
lean_object* v_res_1790_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1_spec__4(v_t_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_);
v_res_1790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1790_, 0, _res.v0);
}
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
lean_dec(v___y_1786_);
lean_dec_ref(v___y_1785_);
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
return v_res_1790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1791_, lean_object* v_constName_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___redArg(v_constName_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1802_, lean_object* v_constName_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_){
_start:
{
lean_object* v_res_1811_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1802_, v_constName_1803_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_);
v_res_1811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1811_, 0, _res.v0);
}
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
return v_res_1811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b1_1812_, lean_object* v_ref_1813_, lean_object* v_constName_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(v_ref_1813_, v_constName_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b1_1824_, lean_object* v_ref_1825_, lean_object* v_constName_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
lean_object* v_res_1834_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5(v_00_u03b1_1824_, v_ref_1825_, v_constName_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_);
v_res_1834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1834_, 0, _res.v0);
}
lean_dec(v___y_1832_);
lean_dec_ref(v___y_1831_);
lean_dec(v___y_1830_);
lean_dec_ref(v___y_1829_);
lean_dec(v___y_1828_);
lean_dec_ref(v___y_1827_);
lean_dec(v_ref_1825_);
return v_res_1834_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7(lean_object* v_00_u03b1_1835_, lean_object* v_ref_1836_, lean_object* v_msg_1837_, lean_object* v_declHint_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(v_ref_1836_, v_msg_1837_, v_declHint_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1848_, lean_object* v_ref_1849_, lean_object* v_msg_1850_, lean_object* v_declHint_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v_res_1859_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7(v_00_u03b1_1848_, v_ref_1849_, v_msg_1850_, v_declHint_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
v_res_1859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1859_, 0, _res.v0);
}
lean_dec(v___y_1857_);
lean_dec_ref(v___y_1856_);
lean_dec(v___y_1855_);
lean_dec_ref(v___y_1854_);
lean_dec(v___y_1853_);
lean_dec_ref(v___y_1852_);
lean_dec(v_ref_1849_);
return v_res_1859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9(lean_object* v_msg_1860_, lean_object* v_declHint_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(v_msg_1860_, v_declHint_1861_, v___y_1867_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___boxed(lean_object* v_msg_1871_, lean_object* v_declHint_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v_res_1880_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9(v_msg_1871_, v_declHint_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_);
v_res_1880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1880_, 0, _res.v0);
}
lean_dec(v___y_1878_);
lean_dec_ref(v___y_1877_);
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec_ref(v___y_1873_);
return v_res_1880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addCompletionInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo_spec__0(lean_object* v_info_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
lean_object* v___x_1889_; 
v___x_1889_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v___x_1889_, 0, v_info_1881_);
return l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1(v___x_1889_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addCompletionInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo_spec__0___boxed(lean_object* v_info_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_){
_start:
{
lean_object* v_res_1900_; 
{
struct lean_results_1 _res = l_Lean_Elab_addCompletionInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo_spec__0(v_info_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
v_res_1900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1900_, 0, _res.v0);
}
lean_dec(v___y_1898_);
lean_dec_ref(v___y_1897_);
lean_dec(v___y_1896_);
lean_dec_ref(v___y_1895_);
lean_dec(v___y_1894_);
lean_dec_ref(v___y_1893_);
return v_res_1900_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0(void){
_start:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1901_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_1902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1901_);
return v___x_1902_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1(void){
_start:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1903_ = lean_box(1);
v___x_1904_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4);
v___x_1905_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0);
v___x_1906_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1905_);
lean_ctor_set(v___x_1906_, 1, v___x_1904_);
lean_ctor_set(v___x_1906_, 2, v___x_1903_);
return v___x_1906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(lean_object* v_item_1907_, lean_object* v_structName_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_){
_start:
{
lean_object* v___x_1916_; lean_object* v_infoState_1917_; uint8_t v_enabled_1918_; 
v___x_1916_ = lean_st_ref_get(v_a_1914_);
v_infoState_1917_ = lean_ctor_get(v___x_1916_, 8);
lean_inc_ref(v_infoState_1917_);
lean_dec(v___x_1916_);
v_enabled_1918_ = lean_ctor_get_uint8(v_infoState_1917_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1917_);
if (v_enabled_1918_ == 0)
{
lean_object* v___x_1919_; uint8_t v_tag_1920_; 
lean_dec(v_structName_1908_);
v___x_1919_ = lean_box(0);
v_tag_1920_ = 0;
struct lean_results_1 _res = {v___x_1919_, v_tag_1920_};
return _res;
}
else
{
lean_object* v___x_1921_; lean_object* v_env_1922_; uint8_t v___x_1923_; 
v___x_1921_ = lean_st_ref_get(v_a_1914_);
v_env_1922_ = lean_ctor_get(v___x_1921_, 0);
lean_inc_ref(v_env_1922_);
lean_dec(v___x_1921_);
v___x_1923_ = l_Lean_Environment_contains(v_env_1922_, v_structName_1908_, v_enabled_1918_);
lean_dec_ref(v_env_1922_);
if (v___x_1923_ == 0)
{
lean_object* v___x_1924_; uint8_t v_tag_1925_; 
lean_dec(v_structName_1908_);
v___x_1924_ = lean_box(0);
v_tag_1925_ = 0;
struct lean_results_1 _res = {v___x_1924_, v_tag_1925_};
return _res;
}
else
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___x_1926_ = l_Lean_Elab_ConfigEval_ConfigItem_root(v_item_1907_);
v___x_1927_ = l_Lean_Syntax_getId(v___x_1926_);
v___x_1928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1928_, 0, v___x_1927_);
v___x_1929_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1);
v___x_1930_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1930_, 0, v___x_1926_);
lean_ctor_set(v___x_1930_, 1, v___x_1928_);
lean_ctor_set(v___x_1930_, 2, v___x_1929_);
lean_ctor_set(v___x_1930_, 3, v_structName_1908_);
return l_Lean_Elab_addCompletionInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo_spec__0(v___x_1930_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_, v_a_1914_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___boxed(lean_object* v_item_1933_, lean_object* v_structName_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_){
_start:
{
lean_object* v_res_1942_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(v_item_1933_, v_structName_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_);
v_res_1942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1942_, 0, _res.v0);
}
lean_dec(v_a_1940_);
lean_dec_ref(v_a_1939_);
lean_dec(v_a_1938_);
lean_dec_ref(v_a_1937_);
lean_dec(v_a_1936_);
lean_dec_ref(v_a_1935_);
lean_dec_ref(v_item_1933_);
return v_res_1942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__0(lean_object* v_cfg_1943_, lean_object* v_withRef_1944_, lean_object* v___x_1945_, lean_object* v_oldRef_1946_){
_start:
{
lean_object* v_ref_1947_; lean_object* v___x_1948_; 
v_ref_1947_ = l_Lean_replaceRef(v_cfg_1943_, v_oldRef_1946_);
v___x_1948_ = lean_apply_3(v_withRef_1944_, lean_box(0), v_ref_1947_, v___x_1945_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__0___boxed(lean_object* v_cfg_1949_, lean_object* v_withRef_1950_, lean_object* v___x_1951_, lean_object* v_oldRef_1952_){
_start:
{
lean_object* v_res_1953_; 
v_res_1953_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__0(v_cfg_1949_, v_withRef_1950_, v___x_1951_, v_oldRef_1952_);
lean_dec(v_oldRef_1952_);
lean_dec(v_cfg_1949_);
return v_res_1953_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__1(uint32_t v_x_1954_){
_start:
{
uint32_t v___x_1955_; uint8_t v___x_1956_; 
v___x_1955_ = 46;
v___x_1956_ = lean_uint32_dec_eq(v_x_1954_, v___x_1955_);
return v___x_1956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__1___boxed(lean_object* v_x_1957_){
_start:
{
uint32_t v_x_891__boxed_1958_; uint8_t v_res_1959_; lean_object* v_r_1960_; 
v_x_891__boxed_1958_ = lean_unbox_uint32(v_x_1957_);
lean_dec(v_x_1957_);
v_res_1959_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__1(v_x_891__boxed_1958_);
v_r_1960_ = lean_box(v_res_1959_);
return v_r_1960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__2(lean_object* v___f_1961_, lean_object* v_s_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_){
_start:
{
lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1969_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___f_1961_);
v___x_1970_ = l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_instIteratorLoopIdSearchStep___redArg___lam__2(v_s_1962_, v___x_1969_, v___y_1963_, lean_box(0), lean_box(0), v___y_1966_, v___y_1967_, v___y_1968_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__3(lean_object* v___f_1972_, lean_object* v_si_1973_, lean_object* v_val_1974_){
_start:
{
lean_object* v___y_1976_; lean_object* v___f_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; uint8_t v___x_1986_; 
v___f_1982_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__3___closed__0));
v___x_1983_ = lean_unsigned_to_nat(0u);
v___x_1984_ = lean_string_utf8_byte_size(v_val_1974_);
lean_inc_ref(v_val_1974_);
v___x_1985_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1985_, 0, v_val_1974_);
lean_ctor_set(v___x_1985_, 1, v___x_1983_);
lean_ctor_set(v___x_1985_, 2, v___x_1984_);
v___x_1986_ = l_String_Slice_contains___redArg(v___f_1972_, v___x_1985_, v___f_1982_);
if (v___x_1986_ == 0)
{
lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1987_ = lean_box(0);
lean_inc_ref(v_val_1974_);
v___x_1988_ = l_Lean_Name_str___override(v___x_1987_, v_val_1974_);
v___y_1976_ = v___x_1988_;
goto v___jp_1975_;
}
else
{
lean_object* v___x_1989_; 
lean_inc_ref(v_val_1974_);
v___x_1989_ = l_String_toName(v_val_1974_);
v___y_1976_ = v___x_1989_;
goto v___jp_1975_;
}
v___jp_1975_:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1977_ = lean_unsigned_to_nat(0u);
v___x_1978_ = lean_string_utf8_byte_size(v_val_1974_);
v___x_1979_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1979_, 0, v_val_1974_);
lean_ctor_set(v___x_1979_, 1, v___x_1977_);
lean_ctor_set(v___x_1979_, 2, v___x_1978_);
v___x_1980_ = lean_box(0);
v___x_1981_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1981_, 0, v_si_1973_);
lean_ctor_set(v___x_1981_, 1, v___x_1979_);
lean_ctor_set(v___x_1981_, 2, v___y_1976_);
lean_ctor_set(v___x_1981_, 3, v___x_1980_);
return v___x_1981_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__4(lean_object* v_atomAsIdent_1990_, lean_object* v_stx_1991_){
_start:
{
switch(lean_obj_tag(v_stx_1991_))
{
case 3:
{
lean_object* v___x_1992_; 
lean_dec_ref(v_atomAsIdent_1990_);
v___x_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1992_, 0, v_stx_1991_);
return v___x_1992_;
}
case 2:
{
lean_object* v_info_1993_; lean_object* v_val_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; 
v_info_1993_ = lean_ctor_get(v_stx_1991_, 0);
lean_inc(v_info_1993_);
v_val_1994_ = lean_ctor_get(v_stx_1991_, 1);
lean_inc_ref(v_val_1994_);
lean_dec_ref_known(v_stx_1991_, 2);
v___x_1995_ = lean_apply_2(v_atomAsIdent_1990_, v_info_1993_, v_val_1994_);
v___x_1996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1996_, 0, v___x_1995_);
return v___x_1996_;
}
default: 
{
lean_object* v___x_1997_; 
lean_dec(v_stx_1991_);
lean_dec_ref(v_atomAsIdent_1990_);
v___x_1997_ = lean_box(0);
return v___x_1997_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM___redArg(lean_object* v_inst_2021_, lean_object* v_inst_2022_, lean_object* v_init_2023_, lean_object* v_cfgs_2024_, lean_object* v_k_2025_, lean_object* v_onErr_2026_){
_start:
{
lean_object* v_toApplicative_2027_; lean_object* v_toPure_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; uint8_t v___x_2031_; 
v_toApplicative_2027_ = lean_ctor_get(v_inst_2021_, 0);
v_toPure_2028_ = lean_ctor_get(v_toApplicative_2027_, 1);
v___x_2029_ = lean_unsigned_to_nat(0u);
v___x_2030_ = lean_array_get_size(v_cfgs_2024_);
v___x_2031_ = lean_nat_dec_lt(v___x_2029_, v___x_2030_);
if (v___x_2031_ == 0)
{
lean_object* v___x_2032_; 
lean_inc(v_toPure_2028_);
lean_dec(v_onErr_2026_);
lean_dec(v_k_2025_);
lean_dec_ref(v_cfgs_2024_);
lean_dec_ref(v_inst_2022_);
lean_dec_ref(v_inst_2021_);
v___x_2032_ = lean_apply_2(v_toPure_2028_, lean_box(0), v_init_2023_);
return v___x_2032_;
}
else
{
lean_object* v___f_2033_; size_t v___x_2034_; size_t v___x_2035_; lean_object* v___x_2036_; 
lean_inc_ref(v_inst_2021_);
v___f_2033_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_foldConfigsM___redArg___lam__0), 6, 4);
lean_closure_set(v___f_2033_, 0, v_inst_2021_);
lean_closure_set(v___f_2033_, 1, v_inst_2022_);
lean_closure_set(v___f_2033_, 2, v_k_2025_);
lean_closure_set(v___f_2033_, 3, v_onErr_2026_);
v___x_2034_ = ((size_t)0ULL);
v___x_2035_ = lean_usize_of_nat(v___x_2030_);
v___x_2036_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2021_, v___f_2033_, v_cfgs_2024_, v___x_2034_, v___x_2035_, v_init_2023_);
return v___x_2036_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___redArg(lean_object* v_inst_2037_, lean_object* v_inst_2038_, lean_object* v_init_2039_, lean_object* v_cfg_2040_, lean_object* v_k_2041_, lean_object* v_onErr_2042_){
_start:
{
lean_object* v___y_2044_; lean_object* v___y_2045_; lean_object* v___y_2046_; lean_object* v___x_2061_; uint8_t v___x_2062_; 
v___x_2061_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__1));
lean_inc(v_cfg_2040_);
v___x_2062_ = l_Lean_Syntax_isOfKind(v_cfg_2040_, v___x_2061_);
if (v___x_2062_ == 0)
{
lean_object* v___x_2063_; lean_object* v___x_2064_; uint8_t v___x_2065_; 
v___x_2063_ = l_Lean_Syntax_getNumArgs(v_cfg_2040_);
v___x_2064_ = lean_unsigned_to_nat(1u);
v___x_2065_ = lean_nat_dec_eq(v___x_2063_, v___x_2064_);
if (v___x_2065_ == 0)
{
lean_object* v___f_2066_; lean_object* v_atomAsIdent_2067_; uint8_t v___x_2068_; 
v___f_2066_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__3));
v_atomAsIdent_2067_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__4));
v___x_2068_ = lean_nat_dec_le(v___x_2064_, v___x_2063_);
if (v___x_2068_ == 0)
{
lean_dec(v___x_2063_);
if (lean_obj_tag(v_cfg_2040_) == 2)
{
lean_object* v_info_2069_; lean_object* v_val_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; 
lean_dec(v_onErr_2042_);
lean_dec_ref(v_inst_2038_);
lean_dec_ref(v_inst_2037_);
v_info_2069_ = lean_ctor_get(v_cfg_2040_, 0);
v_val_2070_ = lean_ctor_get(v_cfg_2040_, 1);
lean_inc_ref(v_val_2070_);
lean_inc(v_info_2069_);
v___x_2071_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__3(v___f_2066_, v_info_2069_, v_val_2070_);
v___x_2072_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7));
v___x_2073_ = l_Lean_mkCIdentFrom(v_cfg_2040_, v___x_2072_, v___x_2068_);
v___x_2074_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__8));
v___x_2075_ = l_Lean_TSyntax_getId(v___x_2071_);
v___x_2076_ = l_Lean_Name_eraseMacroScopes(v___x_2075_);
lean_dec(v___x_2075_);
v___x_2077_ = lean_box(0);
lean_inc(v___x_2071_);
v___x_2078_ = l_Lean_Syntax_identComponents(v___x_2071_, v___x_2077_);
v___x_2079_ = lean_box(0);
v___x_2080_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2080_, 0, v_cfg_2040_);
lean_ctor_set(v___x_2080_, 1, v___x_2071_);
lean_ctor_set(v___x_2080_, 2, v___x_2073_);
lean_ctor_set(v___x_2080_, 3, v___x_2074_);
lean_ctor_set(v___x_2080_, 4, v___x_2076_);
lean_ctor_set(v___x_2080_, 5, v___x_2078_);
lean_ctor_set(v___x_2080_, 6, v___x_2079_);
v___x_2081_ = lean_apply_2(v_k_2041_, v_init_2039_, v___x_2080_);
return v___x_2081_;
}
else
{
lean_dec(v_k_2041_);
goto v___jp_2054_;
}
}
else
{
lean_object* v___x_2082_; lean_object* v___x_2083_; 
v___x_2082_ = lean_unsigned_to_nat(0u);
v___x_2083_ = l_Lean_Syntax_getArg(v_cfg_2040_, v___x_2082_);
if (lean_obj_tag(v___x_2083_) == 2)
{
lean_object* v_val_2084_; lean_object* v___y_2086_; uint8_t v_val_2087_; lean_object* v___x_2098_; uint8_t v___x_2099_; 
v_val_2084_ = lean_ctor_get(v___x_2083_, 1);
v___x_2098_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__11));
v___x_2099_ = lean_string_dec_eq(v_val_2084_, v___x_2098_);
if (v___x_2099_ == 0)
{
lean_object* v___x_2100_; uint8_t v___x_2101_; 
v___x_2100_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__12));
v___x_2101_ = lean_string_dec_eq(v_val_2084_, v___x_2100_);
if (v___x_2101_ == 0)
{
lean_object* v___x_2102_; uint8_t v___x_2103_; 
lean_inc_ref(v_val_2084_);
lean_dec_ref_known(v___x_2083_, 2);
v___x_2102_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__13));
v___x_2103_ = lean_string_dec_eq(v_val_2084_, v___x_2102_);
lean_dec_ref(v_val_2084_);
if (v___x_2103_ == 0)
{
lean_dec(v___x_2063_);
lean_dec(v_k_2041_);
goto v___jp_2054_;
}
else
{
lean_object* v___x_2104_; uint8_t v___x_2105_; 
v___x_2104_ = lean_unsigned_to_nat(5u);
v___x_2105_ = lean_nat_dec_le(v___x_2063_, v___x_2104_);
lean_dec(v___x_2063_);
if (v___x_2105_ == 0)
{
lean_dec(v_k_2041_);
goto v___jp_2054_;
}
else
{
lean_object* v___x_2106_; lean_object* v___x_2107_; 
v___x_2106_ = l_Lean_Syntax_getArg(v_cfg_2040_, v___x_2064_);
v___x_2107_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__4(v_atomAsIdent_2067_, v___x_2106_);
if (lean_obj_tag(v___x_2107_) == 1)
{
lean_object* v_val_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; 
lean_dec(v_onErr_2042_);
lean_dec_ref(v_inst_2038_);
lean_dec_ref(v_inst_2037_);
v_val_2108_ = lean_ctor_get(v___x_2107_, 0);
lean_inc_n(v_val_2108_, 2);
lean_dec_ref_known(v___x_2107_, 1);
v___x_2109_ = lean_unsigned_to_nat(3u);
v___x_2110_ = l_Lean_Syntax_getArg(v_cfg_2040_, v___x_2109_);
v___x_2111_ = lean_box(0);
v___x_2112_ = l_Lean_TSyntax_getId(v_val_2108_);
v___x_2113_ = l_Lean_Name_eraseMacroScopes(v___x_2112_);
lean_dec(v___x_2112_);
v___x_2114_ = l_Lean_Syntax_identComponents(v_val_2108_, v___x_2111_);
v___x_2115_ = lean_box(0);
v___x_2116_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2116_, 0, v_cfg_2040_);
lean_ctor_set(v___x_2116_, 1, v_val_2108_);
lean_ctor_set(v___x_2116_, 2, v___x_2110_);
lean_ctor_set(v___x_2116_, 3, v___x_2111_);
lean_ctor_set(v___x_2116_, 4, v___x_2113_);
lean_ctor_set(v___x_2116_, 5, v___x_2114_);
lean_ctor_set(v___x_2116_, 6, v___x_2115_);
v___x_2117_ = lean_apply_2(v_k_2041_, v_init_2039_, v___x_2116_);
return v___x_2117_;
}
else
{
lean_dec(v___x_2107_);
lean_dec(v_k_2041_);
goto v___jp_2054_;
}
}
}
}
else
{
lean_object* v___x_2118_; lean_object* v___x_2119_; 
v___x_2118_ = lean_box(v___x_2099_);
v___x_2119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2118_);
v___y_2086_ = v___x_2119_;
v_val_2087_ = v___x_2099_;
goto v___jp_2085_;
}
}
else
{
lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2120_ = lean_box(v___x_2068_);
v___x_2121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2120_);
v___y_2086_ = v___x_2121_;
v_val_2087_ = v___x_2068_;
goto v___jp_2085_;
}
v___jp_2085_:
{
lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_2088_ = lean_unsigned_to_nat(2u);
v___x_2089_ = lean_nat_dec_eq(v___x_2063_, v___x_2088_);
lean_dec(v___x_2063_);
if (v___x_2089_ == 0)
{
lean_dec(v___y_2086_);
lean_dec_ref_known(v___x_2083_, 2);
lean_dec(v_k_2041_);
goto v___jp_2054_;
}
else
{
lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2090_ = l_Lean_Syntax_getArg(v_cfg_2040_, v___x_2064_);
v___x_2091_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__4(v_atomAsIdent_2067_, v___x_2090_);
if (lean_obj_tag(v___x_2091_) == 1)
{
lean_dec(v_onErr_2042_);
lean_dec_ref(v_inst_2038_);
lean_dec_ref(v_inst_2037_);
if (v_val_2087_ == 0)
{
lean_object* v_val_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v_val_2092_ = lean_ctor_get(v___x_2091_, 0);
lean_inc(v_val_2092_);
lean_dec_ref_known(v___x_2091_, 1);
v___x_2093_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__10));
v___x_2094_ = l_Lean_mkCIdentFrom(v___x_2083_, v___x_2093_, v_val_2087_);
lean_dec_ref_known(v___x_2083_, 2);
v___y_2044_ = v_val_2092_;
v___y_2045_ = v___y_2086_;
v___y_2046_ = v___x_2094_;
goto v___jp_2043_;
}
else
{
lean_object* v_val_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
v_val_2095_ = lean_ctor_get(v___x_2091_, 0);
lean_inc(v_val_2095_);
lean_dec_ref_known(v___x_2091_, 1);
v___x_2096_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7));
v___x_2097_ = l_Lean_mkCIdentFrom(v___x_2083_, v___x_2096_, v___x_2065_);
lean_dec_ref_known(v___x_2083_, 2);
v___y_2044_ = v_val_2095_;
v___y_2045_ = v___y_2086_;
v___y_2046_ = v___x_2097_;
goto v___jp_2043_;
}
}
else
{
lean_dec(v___x_2091_);
lean_dec(v___y_2086_);
lean_dec_ref_known(v___x_2083_, 2);
lean_dec(v_k_2041_);
goto v___jp_2054_;
}
}
}
}
else
{
lean_dec(v___x_2083_);
lean_dec(v___x_2063_);
lean_dec(v_k_2041_);
goto v___jp_2054_;
}
}
}
else
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
lean_dec(v___x_2063_);
v___x_2122_ = lean_unsigned_to_nat(0u);
v___x_2123_ = l_Lean_Syntax_getArg(v_cfg_2040_, v___x_2122_);
lean_dec(v_cfg_2040_);
v_cfg_2040_ = v___x_2123_;
goto _start;
}
}
else
{
lean_object* v___x_2125_; lean_object* v___x_2126_; 
v___x_2125_ = l_Lean_Syntax_getArgs(v_cfg_2040_);
lean_dec(v_cfg_2040_);
v___x_2126_ = l_Lean_Elab_ConfigEval_foldConfigsM___redArg(v_inst_2037_, v_inst_2038_, v_init_2039_, v___x_2125_, v_k_2041_, v_onErr_2042_);
return v___x_2126_;
}
v___jp_2043_:
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2047_ = l_Lean_TSyntax_getId(v___y_2044_);
v___x_2048_ = l_Lean_Name_eraseMacroScopes(v___x_2047_);
lean_dec(v___x_2047_);
v___x_2049_ = lean_box(0);
lean_inc(v___y_2044_);
v___x_2050_ = l_Lean_Syntax_identComponents(v___y_2044_, v___x_2049_);
v___x_2051_ = lean_box(0);
v___x_2052_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2052_, 0, v_cfg_2040_);
lean_ctor_set(v___x_2052_, 1, v___y_2044_);
lean_ctor_set(v___x_2052_, 2, v___y_2046_);
lean_ctor_set(v___x_2052_, 3, v___y_2045_);
lean_ctor_set(v___x_2052_, 4, v___x_2048_);
lean_ctor_set(v___x_2052_, 5, v___x_2050_);
lean_ctor_set(v___x_2052_, 6, v___x_2051_);
v___x_2053_ = lean_apply_2(v_k_2041_, v_init_2039_, v___x_2052_);
return v___x_2053_;
}
v___jp_2054_:
{
lean_object* v_toBind_2055_; lean_object* v_getRef_2056_; lean_object* v_withRef_2057_; lean_object* v___x_2058_; lean_object* v___f_2059_; lean_object* v___x_2060_; 
v_toBind_2055_ = lean_ctor_get(v_inst_2037_, 1);
lean_inc(v_toBind_2055_);
lean_dec_ref(v_inst_2037_);
v_getRef_2056_ = lean_ctor_get(v_inst_2038_, 0);
lean_inc(v_getRef_2056_);
v_withRef_2057_ = lean_ctor_get(v_inst_2038_, 1);
lean_inc(v_withRef_2057_);
lean_dec_ref(v_inst_2038_);
lean_inc(v_cfg_2040_);
v___x_2058_ = lean_apply_2(v_onErr_2042_, v_init_2039_, v_cfg_2040_);
v___f_2059_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2059_, 0, v_cfg_2040_);
lean_closure_set(v___f_2059_, 1, v_withRef_2057_);
lean_closure_set(v___f_2059_, 2, v___x_2058_);
v___x_2060_ = lean_apply_4(v_toBind_2055_, lean_box(0), lean_box(0), v_getRef_2056_, v___f_2059_);
return v___x_2060_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM___redArg___lam__0(lean_object* v_inst_2127_, lean_object* v_inst_2128_, lean_object* v_k_2129_, lean_object* v_onErr_2130_, lean_object* v_x_2131_, lean_object* v_cfg_x27_2132_){
_start:
{
lean_object* v___x_2133_; 
v___x_2133_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg(v_inst_2127_, v_inst_2128_, v_x_2131_, v_cfg_x27_2132_, v_k_2129_, v_onErr_2130_);
return v___x_2133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM(lean_object* v_00_u03b1_2134_, lean_object* v_m_2135_, lean_object* v_inst_2136_, lean_object* v_inst_2137_, lean_object* v_init_2138_, lean_object* v_cfg_2139_, lean_object* v_k_2140_, lean_object* v_onErr_2141_){
_start:
{
lean_object* v___x_2142_; 
v___x_2142_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg(v_inst_2136_, v_inst_2137_, v_init_2138_, v_cfg_2139_, v_k_2140_, v_onErr_2141_);
return v___x_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM(lean_object* v_00_u03b1_2143_, lean_object* v_m_2144_, lean_object* v_inst_2145_, lean_object* v_inst_2146_, lean_object* v_init_2147_, lean_object* v_cfgs_2148_, lean_object* v_k_2149_, lean_object* v_onErr_2150_){
_start:
{
lean_object* v___x_2151_; 
v___x_2151_ = l_Lean_Elab_ConfigEval_foldConfigsM___redArg(v_inst_2145_, v_inst_2146_, v_init_2147_, v_cfgs_2148_, v_k_2149_, v_onErr_2150_);
return v___x_2151_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0(uint8_t v_suppressElabErrors_2160_, lean_object* v_x_2161_){
_start:
{
if (lean_obj_tag(v_x_2161_) == 1)
{
lean_object* v_pre_2162_; 
v_pre_2162_ = lean_ctor_get(v_x_2161_, 0);
switch(lean_obj_tag(v_pre_2162_))
{
case 1:
{
lean_object* v_pre_2163_; 
v_pre_2163_ = lean_ctor_get(v_pre_2162_, 0);
switch(lean_obj_tag(v_pre_2163_))
{
case 0:
{
lean_object* v_str_2164_; lean_object* v_str_2165_; lean_object* v___x_2166_; uint8_t v___x_2167_; 
v_str_2164_ = lean_ctor_get(v_x_2161_, 1);
v_str_2165_ = lean_ctor_get(v_pre_2162_, 1);
v___x_2166_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__0));
v___x_2167_ = lean_string_dec_eq(v_str_2165_, v___x_2166_);
if (v___x_2167_ == 0)
{
lean_object* v___x_2168_; uint8_t v___x_2169_; 
v___x_2168_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__1));
v___x_2169_ = lean_string_dec_eq(v_str_2165_, v___x_2168_);
if (v___x_2169_ == 0)
{
return v___x_2169_;
}
else
{
lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2170_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__2));
v___x_2171_ = lean_string_dec_eq(v_str_2164_, v___x_2170_);
if (v___x_2171_ == 0)
{
return v___x_2171_;
}
else
{
return v_suppressElabErrors_2160_;
}
}
}
else
{
lean_object* v___x_2172_; uint8_t v___x_2173_; 
v___x_2172_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__3));
v___x_2173_ = lean_string_dec_eq(v_str_2164_, v___x_2172_);
if (v___x_2173_ == 0)
{
return v___x_2173_;
}
else
{
return v_suppressElabErrors_2160_;
}
}
}
case 1:
{
lean_object* v_pre_2174_; 
v_pre_2174_ = lean_ctor_get(v_pre_2163_, 0);
if (lean_obj_tag(v_pre_2174_) == 0)
{
lean_object* v_str_2175_; lean_object* v_str_2176_; lean_object* v_str_2177_; lean_object* v___x_2178_; uint8_t v___x_2179_; 
v_str_2175_ = lean_ctor_get(v_x_2161_, 1);
v_str_2176_ = lean_ctor_get(v_pre_2162_, 1);
v_str_2177_ = lean_ctor_get(v_pre_2163_, 1);
v___x_2178_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__4));
v___x_2179_ = lean_string_dec_eq(v_str_2177_, v___x_2178_);
if (v___x_2179_ == 0)
{
return v___x_2179_;
}
else
{
lean_object* v___x_2180_; uint8_t v___x_2181_; 
v___x_2180_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__5));
v___x_2181_ = lean_string_dec_eq(v_str_2176_, v___x_2180_);
if (v___x_2181_ == 0)
{
return v___x_2181_;
}
else
{
lean_object* v___x_2182_; uint8_t v___x_2183_; 
v___x_2182_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__6));
v___x_2183_ = lean_string_dec_eq(v_str_2175_, v___x_2182_);
if (v___x_2183_ == 0)
{
return v___x_2183_;
}
else
{
return v_suppressElabErrors_2160_;
}
}
}
}
else
{
uint8_t v___x_2184_; 
v___x_2184_ = 0;
return v___x_2184_;
}
}
default: 
{
uint8_t v___x_2185_; 
v___x_2185_ = 0;
return v___x_2185_;
}
}
}
case 0:
{
lean_object* v_str_2186_; lean_object* v___x_2187_; uint8_t v___x_2188_; 
v_str_2186_ = lean_ctor_get(v_x_2161_, 1);
v___x_2187_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___closed__7));
v___x_2188_ = lean_string_dec_eq(v_str_2186_, v___x_2187_);
if (v___x_2188_ == 0)
{
return v___x_2188_;
}
else
{
return v_suppressElabErrors_2160_;
}
}
default: 
{
uint8_t v___x_2189_; 
v___x_2189_ = 0;
return v___x_2189_;
}
}
}
else
{
uint8_t v___x_2190_; 
v___x_2190_ = 0;
return v___x_2190_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_2191_, lean_object* v_x_2192_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2193_; uint8_t v_res_2194_; lean_object* v_r_2195_; 
v_suppressElabErrors_boxed_2193_ = lean_unbox(v_suppressElabErrors_2191_);
v_res_2194_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0(v_suppressElabErrors_boxed_2193_, v_x_2192_);
lean_dec(v_x_2192_);
v_r_2195_ = lean_box(v_res_2194_);
return v_r_2195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_2196_, lean_object* v_msgData_2197_, uint8_t v_severity_2198_, uint8_t v_isSilent_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
lean_object* v___y_2206_; uint8_t v___y_2207_; uint8_t v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v_toCold_2213_; lean_object* v___y_2214_; lean_object* v___y_2243_; lean_object* v___y_2244_; uint8_t v___y_2245_; lean_object* v___y_2246_; uint8_t v___y_2247_; uint8_t v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; uint8_t v___y_2264_; lean_object* v___y_2265_; lean_object* v___y_2266_; lean_object* v___y_2267_; uint8_t v___y_2268_; uint8_t v___y_2269_; lean_object* v___y_2270_; uint8_t v___y_2274_; uint8_t v___y_2275_; uint8_t v___x_2285_; uint8_t v___y_2287_; uint8_t v___x_2293_; 
v___x_2285_ = 2;
v___x_2293_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2198_, v___x_2285_);
if (v___x_2293_ == 0)
{
v___y_2287_ = v___x_2293_;
goto v___jp_2286_;
}
else
{
uint8_t v___x_2294_; 
lean_inc_ref(v_msgData_2197_);
v___x_2294_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2197_);
if (v___x_2294_ == 0)
{
v___y_2287_ = v___x_2294_;
goto v___jp_2286_;
}
else
{
lean_object* v___x_2295_; uint8_t v_tag_2296_; 
lean_dec_ref(v_msgData_2197_);
v___x_2295_ = lean_box(0);
v_tag_2296_ = 0;
struct lean_results_1 _res = {v___x_2295_, v_tag_2296_};
return _res;
}
}
v___jp_2205_:
{
lean_object* v_currNamespace_2215_; lean_object* v_openDecls_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v_env_2221_; lean_object* v_nextMacroScope_2222_; lean_object* v_ngen_2223_; lean_object* v_auxDeclNGen_2224_; lean_object* v_traceState_2225_; lean_object* v_cache_2226_; lean_object* v_recordedDeps_2227_; lean_object* v_messages_2228_; lean_object* v_infoState_2229_; lean_object* v_snapshotTasks_2230_; lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2241_; 
v_currNamespace_2215_ = lean_ctor_get(v_toCold_2213_, 4);
v_openDecls_2216_ = lean_ctor_get(v_toCold_2213_, 5);
lean_inc(v_openDecls_2216_);
lean_inc(v_currNamespace_2215_);
v___x_2217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2217_, 0, v_currNamespace_2215_);
lean_ctor_set(v___x_2217_, 1, v_openDecls_2216_);
v___x_2218_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2218_, 0, v___x_2217_);
lean_ctor_set(v___x_2218_, 1, v___y_2210_);
lean_inc_ref(v___y_2206_);
lean_inc_ref(v___y_2212_);
v___x_2219_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2219_, 0, v___y_2212_);
lean_ctor_set(v___x_2219_, 1, v___y_2211_);
lean_ctor_set(v___x_2219_, 2, v___y_2209_);
lean_ctor_set(v___x_2219_, 3, v___y_2206_);
lean_ctor_set(v___x_2219_, 4, v___x_2218_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*5, v___y_2208_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*5 + 1, v___y_2207_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*5 + 2, v_isSilent_2199_);
v___x_2220_ = lean_st_ref_take(v___y_2214_);
v_env_2221_ = lean_ctor_get(v___x_2220_, 0);
v_nextMacroScope_2222_ = lean_ctor_get(v___x_2220_, 1);
v_ngen_2223_ = lean_ctor_get(v___x_2220_, 2);
v_auxDeclNGen_2224_ = lean_ctor_get(v___x_2220_, 3);
v_traceState_2225_ = lean_ctor_get(v___x_2220_, 4);
v_cache_2226_ = lean_ctor_get(v___x_2220_, 5);
v_recordedDeps_2227_ = lean_ctor_get(v___x_2220_, 6);
v_messages_2228_ = lean_ctor_get(v___x_2220_, 7);
v_infoState_2229_ = lean_ctor_get(v___x_2220_, 8);
v_snapshotTasks_2230_ = lean_ctor_get(v___x_2220_, 9);
v_isSharedCheck_2241_ = !lean_is_exclusive(v___x_2220_);
if (v_isSharedCheck_2241_ == 0)
{
v___x_2232_ = v___x_2220_;
v_isShared_2233_ = v_isSharedCheck_2241_;
goto v_resetjp_2231_;
}
else
{
lean_inc(v_snapshotTasks_2230_);
lean_inc(v_infoState_2229_);
lean_inc(v_messages_2228_);
lean_inc(v_recordedDeps_2227_);
lean_inc(v_cache_2226_);
lean_inc(v_traceState_2225_);
lean_inc(v_auxDeclNGen_2224_);
lean_inc(v_ngen_2223_);
lean_inc(v_nextMacroScope_2222_);
lean_inc(v_env_2221_);
lean_dec(v___x_2220_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2241_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2237_; 
v___x_2234_ = lean_box(0);
v___x_2235_ = l_Lean_MessageLog_add(v___x_2219_, v_messages_2228_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set(v___x_2232_, 7, v___x_2235_);
v___x_2237_ = v___x_2232_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v_env_2221_);
lean_ctor_set(v_reuseFailAlloc_2240_, 1, v_nextMacroScope_2222_);
lean_ctor_set(v_reuseFailAlloc_2240_, 2, v_ngen_2223_);
lean_ctor_set(v_reuseFailAlloc_2240_, 3, v_auxDeclNGen_2224_);
lean_ctor_set(v_reuseFailAlloc_2240_, 4, v_traceState_2225_);
lean_ctor_set(v_reuseFailAlloc_2240_, 5, v_cache_2226_);
lean_ctor_set(v_reuseFailAlloc_2240_, 6, v_recordedDeps_2227_);
lean_ctor_set(v_reuseFailAlloc_2240_, 7, v___x_2235_);
lean_ctor_set(v_reuseFailAlloc_2240_, 8, v_infoState_2229_);
lean_ctor_set(v_reuseFailAlloc_2240_, 9, v_snapshotTasks_2230_);
v___x_2237_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
lean_object* v___x_2238_; uint8_t v_tag_2239_; 
v___x_2238_ = lean_st_ref_put(v___y_2214_, v___x_2237_);
v_tag_2239_ = 0;
struct lean_results_1 _res = {v___x_2234_, v_tag_2239_};
return _res;
}
}
}
v___jp_2242_:
{
lean_object* v_fileName_2251_; lean_object* v_fileMap_2252_; lean_object* v___x_2253_; lean_object* v___y_2254_; uint8_t v___y_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v_fileName_2251_ = lean_ctor_get(v___y_2249_, 0);
v_fileMap_2252_ = lean_ctor_get(v___y_2249_, 1);
v___x_2253_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2197_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0_spec__0(v___x_2253_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
v___y_2254_ = _res.v0;
v___y_2255_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_2252_, 2);
v___x_2256_ = l_Lean_FileMap_toPosition(v_fileMap_2252_, v___y_2246_);
lean_dec(v___y_2246_);
v___x_2257_ = l_Lean_FileMap_toPosition(v_fileMap_2252_, v___y_2250_);
lean_dec(v___y_2250_);
v___x_2258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2257_);
v___x_2259_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___redArg___closed__29));
if (v___y_2248_ == 0)
{
lean_dec_ref(v___y_2243_);
v___y_2206_ = v___x_2259_;
v___y_2207_ = v___y_2245_;
v___y_2208_ = v___y_2247_;
v___y_2209_ = v___x_2258_;
v___y_2210_ = v___y_2254_;
v___y_2211_ = v___x_2256_;
v___y_2212_ = v_fileName_2251_;
v_toCold_2213_ = v___y_2244_;
v___y_2214_ = v___y_2203_;
goto v___jp_2205_;
}
else
{
uint8_t v___x_2260_; 
lean_inc(v___y_2254_);
v___x_2260_ = l_Lean_MessageData_hasTag(v___y_2243_, v___y_2254_);
if (v___x_2260_ == 0)
{
lean_object* v___x_2261_; uint8_t v_tag_2262_; 
lean_dec_ref_known(v___x_2258_, 1);
lean_dec_ref(v___x_2256_);
lean_dec(v___y_2254_);
v___x_2261_ = lean_box(0);
v_tag_2262_ = 0;
struct lean_results_1 _res = {v___x_2261_, v_tag_2262_};
return _res;
}
else
{
v___y_2206_ = v___x_2259_;
v___y_2207_ = v___y_2245_;
v___y_2208_ = v___y_2247_;
v___y_2209_ = v___x_2258_;
v___y_2210_ = v___y_2254_;
v___y_2211_ = v___x_2256_;
v___y_2212_ = v_fileName_2251_;
v_toCold_2213_ = v___y_2244_;
v___y_2214_ = v___y_2203_;
goto v___jp_2205_;
}
}
}
v___jp_2263_:
{
lean_object* v___x_2271_; 
v___x_2271_ = l_Lean_Syntax_getTailPos_x3f(v___y_2267_, v___y_2269_);
lean_dec(v___y_2267_);
if (!lean_is_scalar(v___x_2271_))
{
lean_object* v_val_2272_; 
v_val_2272_ = lean_ctor_get(v___x_2271_, 0);
lean_inc(v_val_2272_);
lean_dec_ref_known(v___x_2271_, 1);
v___y_2243_ = v___y_2265_;
v___y_2244_ = v___y_2266_;
v___y_2245_ = v___y_2268_;
v___y_2246_ = v___y_2270_;
v___y_2247_ = v___y_2269_;
v___y_2248_ = v___y_2264_;
v___y_2249_ = v___y_2266_;
v___y_2250_ = v_val_2272_;
goto v___jp_2242_;
}
else
{
lean_inc(v___y_2270_);
v___y_2243_ = v___y_2265_;
v___y_2244_ = v___y_2266_;
v___y_2245_ = v___y_2268_;
v___y_2246_ = v___y_2270_;
v___y_2247_ = v___y_2269_;
v___y_2248_ = v___y_2264_;
v___y_2249_ = v___y_2266_;
v___y_2250_ = v___y_2270_;
goto v___jp_2242_;
}
}
v___jp_2273_:
{
lean_object* v_toCold_2276_; lean_object* v_ref_2277_; uint8_t v_suppressElabErrors_2278_; lean_object* v___x_2279_; lean_object* v___f_2280_; lean_object* v_ref_2281_; lean_object* v___x_2282_; 
v_toCold_2276_ = lean_ctor_get(v___y_2202_, 0);
v_ref_2277_ = lean_ctor_get(v___y_2202_, 2);
v_suppressElabErrors_2278_ = lean_ctor_get_uint8(v___y_2202_, sizeof(void*)*3 + 2);
v___x_2279_ = lean_box(v_suppressElabErrors_2278_);
v___f_2280_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2280_, 0, v___x_2279_);
v_ref_2281_ = l_Lean_replaceRef(v_ref_2196_, v_ref_2277_);
v___x_2282_ = l_Lean_Syntax_getPos_x3f(v_ref_2281_, v___y_2274_);
if (!lean_is_scalar(v___x_2282_))
{
lean_object* v_val_2284_; 
v_val_2284_ = lean_ctor_get(v___x_2282_, 0);
lean_inc(v_val_2284_);
lean_dec_ref_known(v___x_2282_, 1);
v___y_2264_ = v_suppressElabErrors_2278_;
v___y_2265_ = v___f_2280_;
v___y_2266_ = v_toCold_2276_;
v___y_2267_ = v_ref_2281_;
v___y_2268_ = v___y_2275_;
v___y_2269_ = v___y_2274_;
v___y_2270_ = v_val_2284_;
goto v___jp_2263_;
}
else
{
lean_object* v___x_2283_; 
v___x_2283_ = lean_unsigned_to_nat(0u);
v___y_2264_ = v_suppressElabErrors_2278_;
v___y_2265_ = v___f_2280_;
v___y_2266_ = v_toCold_2276_;
v___y_2267_ = v_ref_2281_;
v___y_2268_ = v___y_2275_;
v___y_2269_ = v___y_2274_;
v___y_2270_ = v___x_2283_;
goto v___jp_2263_;
}
}
v___jp_2286_:
{
uint8_t v___x_2288_; uint8_t v___x_2289_; 
v___x_2288_ = 1;
v___x_2289_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2198_, v___x_2288_);
if (v___x_2289_ == 0)
{
v___y_2274_ = v___y_2287_;
v___y_2275_ = v_severity_2198_;
goto v___jp_2273_;
}
else
{
lean_object* v___x_2290_; lean_object* v___x_2291_; uint8_t v___x_2292_; 
v___x_2290_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2202_);
v___x_2291_ = l_Lean_warningAsError;
v___x_2292_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0_spec__0_spec__1_spec__2(v___x_2290_, v___x_2291_);
lean_dec_ref(v___x_2290_);
if (v___x_2292_ == 0)
{
v___y_2274_ = v___y_2287_;
v___y_2275_ = v_severity_2198_;
goto v___jp_2273_;
}
else
{
v___y_2274_ = v___y_2287_;
v___y_2275_ = v___x_2285_;
goto v___jp_2273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_2297_, lean_object* v_msgData_2298_, lean_object* v_severity_2299_, lean_object* v_isSilent_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
uint8_t v_severity_boxed_2306_; uint8_t v_isSilent_boxed_2307_; lean_object* v_res_2308_; 
v_severity_boxed_2306_ = lean_unbox(v_severity_2299_);
v_isSilent_boxed_2307_ = lean_unbox(v_isSilent_2300_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg(v_ref_2297_, v_msgData_2298_, v_severity_boxed_2306_, v_isSilent_boxed_2307_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v_res_2308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2308_, 0, _res.v0);
}
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
lean_dec(v_ref_2297_);
return v_res_2308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1_spec__3(lean_object* v_msgData_2309_, uint8_t v_severity_2310_, uint8_t v_isSilent_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_){
_start:
{
lean_object* v_ref_2319_; 
v_ref_2319_ = lean_ctor_get(v___y_2316_, 2);
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg(v_ref_2319_, v_msgData_2309_, v_severity_2310_, v_isSilent_2311_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1_spec__3___boxed(lean_object* v_msgData_2322_, lean_object* v_severity_2323_, lean_object* v_isSilent_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_){
_start:
{
uint8_t v_severity_boxed_2332_; uint8_t v_isSilent_boxed_2333_; lean_object* v_res_2334_; 
v_severity_boxed_2332_ = lean_unbox(v_severity_2323_);
v_isSilent_boxed_2333_ = lean_unbox(v_isSilent_2324_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1_spec__3(v_msgData_2322_, v_severity_boxed_2332_, v_isSilent_boxed_2333_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_);
v_res_2334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2334_, 0, _res.v0);
}
lean_dec(v___y_2330_);
lean_dec_ref(v___y_2329_);
lean_dec(v___y_2328_);
lean_dec_ref(v___y_2327_);
lean_dec(v___y_2326_);
lean_dec_ref(v___y_2325_);
return v_res_2334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1(lean_object* v_msgData_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_){
_start:
{
uint8_t v___x_2343_; uint8_t v___x_2344_; 
v___x_2343_ = 2;
v___x_2344_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1_spec__3(v_msgData_2335_, v___x_2343_, v___x_2344_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1___boxed(lean_object* v_msgData_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_){
_start:
{
lean_object* v_res_2355_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1(v_msgData_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_);
v_res_2355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2355_, 0, _res.v0);
}
lean_dec(v___y_2353_);
lean_dec_ref(v___y_2352_);
lean_dec(v___y_2351_);
lean_dec_ref(v___y_2350_);
lean_dec(v___y_2349_);
lean_dec_ref(v___y_2348_);
return v_res_2355_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0(lean_object* v_ref_2356_, lean_object* v_msgData_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_){
_start:
{
uint8_t v___x_2365_; uint8_t v___x_2366_; 
v___x_2365_ = 2;
v___x_2366_ = 0;
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg(v_ref_2356_, v_msgData_2357_, v___x_2365_, v___x_2366_, v___y_2360_, v___y_2361_, v___y_2362_, v___y_2363_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0___boxed(lean_object* v_ref_2369_, lean_object* v_msgData_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_){
_start:
{
lean_object* v_res_2378_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0(v_ref_2369_, v_msgData_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_);
v_res_2378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2378_, 0, _res.v0);
}
lean_dec(v___y_2376_);
lean_dec_ref(v___y_2375_);
lean_dec(v___y_2374_);
lean_dec_ref(v___y_2373_);
lean_dec(v___y_2372_);
lean_dec_ref(v___y_2371_);
lean_dec(v_ref_2369_);
return v_res_2378_;
}
}
static lean_object* _init_l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2380_ = ((lean_object*)(l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__0));
v___x_2381_ = l_Lean_stringToMessageData(v___x_2380_);
return v___x_2381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0(lean_object* v_ex_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_){
_start:
{
if (lean_ptr_tag(v_ex_2382_) == 0)
{
lean_object* v_ref_2393_; lean_object* v_msg_2394_; lean_object* v___y_2395_; uint8_t v___y_2396_; 
v_ref_2393_ = lean_ctor_get(v_ex_2382_, 0);
lean_inc(v_ref_2393_);
v_msg_2394_ = lean_ctor_get(v_ex_2382_, 1);
lean_inc_ref(v_msg_2394_);
lean_dec_ref_known(v_ex_2382_, 2);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0(v_ref_2393_, v_msg_2394_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_);
v___y_2395_ = _res.v0;
v___y_2396_ = _res.v1;
}
lean_dec(v_ref_2393_);
struct lean_results_1 _res = {v___y_2395_, v___y_2396_};
return _res;
}
else
{
lean_object* v_id_2397_; uint8_t v___x_2398_; 
v_id_2397_ = lean_ctor_get(v_ex_2382_, 0);
lean_inc(v_id_2397_);
v___x_2398_ = l_Lean_Elab_isAbortExceptionId(v_id_2397_);
if (v___x_2398_ == 0)
{
uint8_t v___x_2399_; lean_object* v___x_2401_; uint8_t v_isShared_2402_; uint8_t v_isSharedCheck_2418_; 
v___x_2399_ = l_Lean_Exception_isInterrupt(v_ex_2382_);
v_isSharedCheck_2418_ = !lean_is_exclusive(v_ex_2382_);
if (v_isSharedCheck_2418_ == 0)
{
lean_object* v_unused_2419_; lean_object* v_unused_2420_; 
v_unused_2419_ = lean_ctor_get(v_ex_2382_, 1);
lean_dec(v_unused_2419_);
v_unused_2420_ = lean_ctor_get(v_ex_2382_, 0);
lean_dec(v_unused_2420_);
v___x_2401_ = v_ex_2382_;
v_isShared_2402_ = v_isSharedCheck_2418_;
goto v_resetjp_2400_;
}
else
{
lean_dec(v_ex_2382_);
v___x_2401_ = lean_box(0);
v_isShared_2402_ = v_isSharedCheck_2418_;
goto v_resetjp_2400_;
}
v_resetjp_2400_:
{
if (v___x_2399_ == 0)
{
lean_object* v_ref_2403_; lean_object* v___y_2404_; uint8_t v___y_2405_; 
v_ref_2403_ = lean_ctor_get(v___y_2387_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_2397_);
v___y_2404_ = _res.v0;
v___y_2405_ = _res.v1;
}
lean_dec(v_id_2397_);
if (v___y_2405_ == 0)
{
lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; 
lean_del_object(v___x_2401_);
v___x_2406_ = lean_obj_once(&l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__1, &l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__1_once, _init_l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___closed__1);
v___x_2407_ = l_Lean_MessageData_ofName(v___y_2404_);
v___x_2408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2406_);
lean_ctor_set(v___x_2408_, 1, v___x_2407_);
return l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__1(v___x_2408_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_);
}
else
{
lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2415_; 
v___x_2411_ = lean_io_error_to_string(v___y_2404_);
v___x_2412_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2411_);
v___x_2413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2412_);
lean_inc(v_ref_2403_);
if (v_isShared_2402_ == 0)
{
lean_ctor_set_tag(v___x_2401_, 0);
lean_ctor_set(v___x_2401_, 1, v___x_2413_);
lean_ctor_set(v___x_2401_, 0, v_ref_2403_);
v___x_2415_ = v___x_2401_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v_ref_2403_);
lean_ctor_set(v_reuseFailAlloc_2417_, 1, v___x_2413_);
v___x_2415_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
uint8_t v_tag_2416_; 
v_tag_2416_ = 1;
struct lean_results_1 _res = {v___x_2415_, v_tag_2416_};
return _res;
}
}
}
else
{
lean_del_object(v___x_2401_);
lean_dec(v_id_2397_);
goto v___jp_2390_;
}
}
}
else
{
lean_dec_ref_known(v_ex_2382_, 2);
lean_dec(v_id_2397_);
goto v___jp_2390_;
}
}
v___jp_2390_:
{
lean_object* v___x_2391_; uint8_t v_tag_2392_; 
v___x_2391_ = lean_box(0);
v_tag_2392_ = 0;
struct lean_results_1 _res = {v___x_2391_, v_tag_2392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0___boxed(lean_object* v_ex_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_){
_start:
{
lean_object* v_res_2429_; 
{
struct lean_results_1 _res = l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0(v_ex_2421_, v___y_2422_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_);
v_res_2429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2429_, 0, _res.v0);
}
lean_dec(v___y_2427_);
lean_dec_ref(v___y_2426_);
lean_dec(v___y_2425_);
lean_dec_ref(v___y_2424_);
lean_dec(v___y_2423_);
lean_dec_ref(v___y_2422_);
return v_res_2429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__0(lean_object* v_a_2430_, lean_object* v_config_2431_, lean_object* v_____r_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
lean_object* v___y_2440_; uint8_t v___y_2441_; 
{
struct lean_results_1 _res = l_Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0(v_a_2430_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_, v___y_2438_);
v___y_2440_ = _res.v0;
v___y_2441_ = _res.v1;
}
if (v___y_2441_ == 0)
{
lean_object* v___x_2442_; uint8_t v_tag_2443_; 
lean_dec(v___y_2440_);
v___x_2442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2442_, 0, v_config_2431_);
v_tag_2443_ = 0;
struct lean_results_1 _res = {v___x_2442_, v_tag_2443_};
return _res;
}
else
{
uint8_t v_tag_2444_; 
lean_dec(v_config_2431_);
v_tag_2444_ = 1;
struct lean_results_1 _res = {v___y_2440_, v_tag_2444_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__0___boxed(lean_object* v_a_2445_, lean_object* v_config_2446_, lean_object* v_____r_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_){
_start:
{
lean_object* v_res_2455_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__0(v_a_2445_, v_config_2446_, v_____r_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_);
v_res_2455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2455_, 0, _res.v0);
}
lean_dec(v___y_2453_);
lean_dec_ref(v___y_2452_);
lean_dec(v___y_2451_);
lean_dec_ref(v___y_2450_);
lean_dec(v___y_2449_);
lean_dec_ref(v___y_2448_);
return v_res_2455_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__1(lean_object* v___f_2456_, lean_object* v_x_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_){
_start:
{
lean_object* v___x_2465_; lean_object* v___x_2466_; 
v___x_2465_ = lean_box(0);
lean_inc(v___y_2463_);
lean_inc_ref(v___y_2462_);
lean_inc(v___y_2461_);
lean_inc_ref(v___y_2460_);
lean_inc(v___y_2459_);
lean_inc_ref(v___y_2458_);
v___x_2466_ = lean_apply_8(v___f_2456_, v___x_2465_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2466_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2466_);
lean_dec_ref(v___x_2466_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__1___boxed(lean_object* v___f_2467_, lean_object* v_x_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_){
_start:
{
lean_object* v_res_2476_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__1(v___f_2467_, v_x_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_);
v_res_2476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2476_, 0, _res.v0);
}
lean_dec(v___y_2474_);
lean_dec_ref(v___y_2473_);
lean_dec(v___y_2472_);
lean_dec_ref(v___y_2471_);
lean_dec(v___y_2470_);
lean_dec_ref(v___y_2469_);
lean_dec_ref(v_x_2468_);
return v_res_2476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg(lean_object* v_eval_2477_, lean_object* v_config_2478_, lean_object* v_item_2479_, uint8_t v_logExceptions_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_){
_start:
{
lean_object* v___y_2489_; lean_object* v___x_2495_; 
lean_inc(v_a_2486_);
lean_inc_ref(v_a_2485_);
lean_inc(v_a_2484_);
lean_inc_ref(v_a_2483_);
lean_inc(v_a_2482_);
lean_inc_ref(v_a_2481_);
lean_inc(v_config_2478_);
v___x_2495_ = lean_apply_9(v_eval_2477_, v_config_2478_, v_item_2479_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_, lean_box(0));
if (lean_ptr_tag(v___x_2495_) == 0)
{
lean_dec(v_config_2478_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2495_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2495_);
lean_dec_ref(v___x_2495_);
return _res;
}
else
{
lean_object* v_a_2496_; uint8_t v___x_2497_; 
v_a_2496_ = lean_ctor_get(v___x_2495_, 0);
lean_inc(v_a_2496_);
v___x_2497_ = l_Lean_Exception_isInterrupt(v_a_2496_);
if (v___x_2497_ == 0)
{
uint8_t v___x_2498_; 
lean_inc(v_a_2496_);
v___x_2498_ = l_Lean_Exception_isRuntime(v_a_2496_);
if (v___x_2498_ == 0)
{
if (v_logExceptions_2480_ == 0)
{
lean_dec(v_a_2496_);
lean_dec(v_config_2478_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2495_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2495_);
lean_dec_ref(v___x_2495_);
return _res;
}
else
{
lean_object* v___f_2499_; 
lean_dec_ref_known(v___x_2495_, 1);
lean_inc(v_config_2478_);
lean_inc(v_a_2496_);
v___f_2499_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_2499_, 0, v_a_2496_);
lean_closure_set(v___f_2499_, 1, v_config_2478_);
if (lean_obj_tag(v_a_2496_) == 1)
{
lean_object* v_extra_2500_; 
v_extra_2500_ = lean_ctor_get(v_a_2496_, 1);
if (lean_obj_tag(v_extra_2500_) == 0)
{
lean_object* v_id_2501_; lean_object* v___x_2502_; uint8_t v___x_2503_; 
lean_dec_ref(v___f_2499_);
v_id_2501_ = lean_ctor_get(v_a_2496_, 0);
v___x_2502_ = l_Lean_Elab_abortTermExceptionId;
v___x_2503_ = l_Lean_instBEqInternalExceptionId_beq(v_id_2501_, v___x_2502_);
if (v___x_2503_ == 0)
{
lean_object* v___x_2504_; lean_object* v___x_2505_; 
v___x_2504_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__0(v_a_2496_, v_config_2478_, v___x_2504_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_);
v___x_2505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2505_, 0, _res.v0);
}
v___y_2489_ = v___x_2505_;
goto v___jp_2488_;
}
else
{
uint8_t v_tag_2506_; 
lean_dec_ref_known(v_a_2496_, 2);
v_tag_2506_ = 0;
struct lean_results_1 _res = {v_config_2478_, v_tag_2506_};
return _res;
}
}
else
{
lean_object* v___x_2507_; 
lean_dec(v_config_2478_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__1(v___f_2499_, v_a_2496_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_);
v___x_2507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2507_, 0, _res.v0);
}
lean_dec_ref_known(v_a_2496_, 2);
v___y_2489_ = v___x_2507_;
goto v___jp_2488_;
}
}
else
{
lean_object* v___x_2508_; 
lean_dec(v_config_2478_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___lam__1(v___f_2499_, v_a_2496_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_);
v___x_2508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2508_, 0, _res.v0);
}
lean_dec(v_a_2496_);
v___y_2489_ = v___x_2508_;
goto v___jp_2488_;
}
}
}
else
{
lean_dec(v_a_2496_);
lean_dec(v_config_2478_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2495_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2495_);
lean_dec_ref(v___x_2495_);
return _res;
}
}
else
{
lean_dec(v_a_2496_);
lean_dec(v_config_2478_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2495_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2495_);
lean_dec_ref(v___x_2495_);
return _res;
}
}
v___jp_2488_:
{
if (lean_ptr_tag(v___y_2489_) == 0)
{
lean_object* v_a_2490_; lean_object* v_a_2491_; uint8_t v_tag_2492_; 
v_a_2490_ = lean_ctor_get(v___y_2489_, 0);
lean_inc(v_a_2490_);
lean_dec_ref_known(v___y_2489_, 1);
v_a_2491_ = lean_ctor_get(v_a_2490_, 0);
lean_inc(v_a_2491_);
lean_dec(v_a_2490_);
v_tag_2492_ = 0;
struct lean_results_1 _res = {v_a_2491_, v_tag_2492_};
return _res;
}
else
{
lean_object* v_a_2493_; uint8_t v_tag_2494_; 
v_a_2493_ = lean_ctor_get(v___y_2489_, 0);
lean_inc(v_a_2493_);
lean_dec_ref_known(v___y_2489_, 1);
v_tag_2494_ = 1;
struct lean_results_1 _res = {v_a_2493_, v_tag_2494_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg___boxed(lean_object* v_eval_2509_, lean_object* v_config_2510_, lean_object* v_item_2511_, lean_object* v_logExceptions_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_){
_start:
{
uint8_t v_logExceptions_boxed_2520_; lean_object* v_res_2521_; 
v_logExceptions_boxed_2520_ = lean_unbox(v_logExceptions_2512_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg(v_eval_2509_, v_config_2510_, v_item_2511_, v_logExceptions_boxed_2520_, v_a_2513_, v_a_2514_, v_a_2515_, v_a_2516_, v_a_2517_, v_a_2518_);
v_res_2521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2521_, 0, _res.v0);
}
lean_dec(v_a_2518_);
lean_dec_ref(v_a_2517_);
lean_dec(v_a_2516_);
lean_dec_ref(v_a_2515_);
lean_dec(v_a_2514_);
lean_dec_ref(v_a_2513_);
return v_res_2521_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_trySet(lean_object* v_00_u03b1_2522_, lean_object* v_eval_2523_, lean_object* v_config_2524_, lean_object* v_item_2525_, uint8_t v_logExceptions_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg(v_eval_2523_, v_config_2524_, v_item_2525_, v_logExceptions_2526_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___boxed(lean_object* v_00_u03b1_2536_, lean_object* v_eval_2537_, lean_object* v_config_2538_, lean_object* v_item_2539_, lean_object* v_logExceptions_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_){
_start:
{
uint8_t v_logExceptions_boxed_2548_; lean_object* v_res_2549_; 
v_logExceptions_boxed_2548_ = lean_unbox(v_logExceptions_2540_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_trySet(v_00_u03b1_2536_, v_eval_2537_, v_config_2538_, v_item_2539_, v_logExceptions_boxed_2548_, v_a_2541_, v_a_2542_, v_a_2543_, v_a_2544_, v_a_2545_, v_a_2546_);
v_res_2549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2549_, 0, _res.v0);
}
lean_dec(v_a_2546_);
lean_dec_ref(v_a_2545_);
lean_dec(v_a_2544_);
lean_dec_ref(v_a_2543_);
lean_dec(v_a_2542_);
lean_dec_ref(v_a_2541_);
return v_res_2549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1(lean_object* v_ref_2550_, lean_object* v_msgData_2551_, uint8_t v_severity_2552_, uint8_t v_isSilent_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_){
_start:
{
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___redArg(v_ref_2550_, v_msgData_2551_, v_severity_2552_, v_isSilent_2553_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_2563_, lean_object* v_msgData_2564_, lean_object* v_severity_2565_, lean_object* v_isSilent_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_){
_start:
{
uint8_t v_severity_boxed_2574_; uint8_t v_isSilent_boxed_2575_; lean_object* v_res_2576_; 
v_severity_boxed_2574_ = lean_unbox(v_severity_2565_);
v_isSilent_boxed_2575_ = lean_unbox(v_isSilent_2566_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_ConfigEval_EvalConfigItem_trySet_spec__0_spec__0_spec__1(v_ref_2563_, v_msgData_2564_, v_severity_boxed_2574_, v_isSilent_boxed_2575_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_);
v_res_2576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2576_, 0, _res.v0);
}
lean_dec(v___y_2572_);
lean_dec_ref(v___y_2571_);
lean_dec(v___y_2570_);
lean_dec_ref(v___y_2569_);
lean_dec(v___y_2568_);
lean_dec_ref(v___y_2567_);
lean_dec(v_ref_2563_);
return v_res_2576_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; 
v___x_2577_ = lean_box(0);
v___x_2578_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_2579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2579_, 0, v___x_2578_);
lean_ctor_set(v___x_2579_, 1, v___x_2577_);
return v___x_2579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg(){
_start:
{
lean_object* v___x_2581_; uint8_t v_tag_2582_; 
v___x_2581_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg___closed__0);
v_tag_2582_ = 1;
struct lean_results_1 _res = {v___x_2581_, v_tag_2582_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg___boxed(lean_object* v___y_2583_){
_start:
{
lean_object* v_res_2584_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg();
v_res_2584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2584_, 0, _res.v0);
}
return v_res_2584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0(lean_object* v_00_u03b1_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___boxed(lean_object* v_00_u03b1_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_){
_start:
{
lean_object* v_res_2603_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0(v_00_u03b1_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
v_res_2603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2603_, 0, _res.v0);
}
lean_dec(v___y_2601_);
lean_dec_ref(v___y_2600_);
lean_dec(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec(v___y_2597_);
lean_dec_ref(v___y_2596_);
return v_res_2603_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__2(void){
_start:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; 
v___x_2607_ = lean_unsigned_to_nat(1u);
v___x_2608_ = l_Lean_Level_ofNat(v___x_2607_);
return v___x_2608_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__3(void){
_start:
{
lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; 
v___x_2609_ = lean_box(0);
v___x_2610_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__2);
v___x_2611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2611_, 0, v___x_2610_);
lean_ctor_set(v___x_2611_, 1, v___x_2609_);
return v___x_2611_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__4(void){
_start:
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2612_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__3, &l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__3);
v___x_2613_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__1));
v___x_2614_ = l_Lean_Expr_const___override(v___x_2613_, v___x_2612_);
return v___x_2614_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__7(void){
_start:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2618_ = lean_box(0);
v___x_2619_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__6));
v___x_2620_ = l_Lean_Expr_const___override(v___x_2619_, v___x_2618_);
return v___x_2620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(lean_object* v_cfg_2624_, lean_object* v_cfgItem_2625_, lean_object* v_cfgType_x3f_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_){
_start:
{
lean_object* v___y_2635_; lean_object* v___y_2636_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; 
if (lean_obj_tag(v_cfgType_x3f_2626_) == 1)
{
lean_object* v_val_2645_; lean_object* v___x_2646_; lean_object* v_infoState_2647_; uint8_t v_enabled_2648_; 
v_val_2645_ = lean_ctor_get(v_cfgType_x3f_2626_, 0);
lean_inc(v_val_2645_);
lean_dec_ref_known(v_cfgType_x3f_2626_, 1);
v___x_2646_ = lean_st_ref_get(v_a_2632_);
v_infoState_2647_ = lean_ctor_get(v___x_2646_, 8);
lean_inc_ref(v_infoState_2647_);
lean_dec(v___x_2646_);
v_enabled_2648_ = lean_ctor_get_uint8(v_infoState_2647_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2647_);
if (v_enabled_2648_ == 0)
{
lean_dec(v_val_2645_);
v___y_2635_ = v_a_2627_;
v___y_2636_ = v_a_2628_;
v___y_2637_ = v_a_2629_;
v___y_2638_ = v_a_2630_;
v___y_2639_ = v_a_2631_;
v___y_2640_ = v_a_2632_;
goto v___jp_2634_;
}
else
{
lean_object* v___x_2649_; lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2649_ = lean_unsigned_to_nat(0u);
v___x_2650_ = l_Lean_Syntax_getArg(v_cfgItem_2625_, v___x_2649_);
v___x_2651_ = l_Lean_Syntax_isAtom(v___x_2650_);
if (v___x_2651_ == 0)
{
lean_dec(v___x_2650_);
lean_dec(v_val_2645_);
v___y_2635_ = v_a_2627_;
v___y_2636_ = v_a_2628_;
v___y_2637_ = v_a_2629_;
v___y_2638_ = v_a_2630_;
v___y_2639_ = v_a_2631_;
v___y_2640_ = v_a_2632_;
goto v___jp_2634_;
}
else
{
lean_object* v___x_2652_; lean_object* v___x_2653_; uint8_t v___x_2654_; 
v___x_2652_ = lean_unsigned_to_nat(1u);
v___x_2653_ = l_Lean_Syntax_getArg(v_cfgItem_2625_, v___x_2652_);
v___x_2654_ = l_Lean_Syntax_isMissing(v___x_2653_);
lean_dec(v___x_2653_);
if (v___x_2654_ == 0)
{
lean_dec(v___x_2650_);
lean_dec(v_val_2645_);
v___y_2635_ = v_a_2627_;
v___y_2636_ = v_a_2628_;
v___y_2637_ = v_a_2629_;
v___y_2638_ = v_a_2630_;
v___y_2639_ = v_a_2631_;
v___y_2640_ = v_a_2632_;
goto v___jp_2634_;
}
else
{
lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; uint8_t v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___y_2665_; uint8_t v___y_2666_; 
v___x_2655_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__4, &l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__4_once, _init_l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__4);
v___x_2656_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__7, &l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__7_once, _init_l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__7);
v___x_2657_ = l_Lean_mkAppB(v___x_2655_, v_val_2645_, v___x_2656_);
v___x_2658_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___closed__9));
v___x_2659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2659_, 0, v___x_2658_);
lean_ctor_set(v___x_2659_, 1, v___x_2650_);
v___x_2660_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1);
v___x_2661_ = lean_box(0);
v___x_2662_ = 0;
v___x_2663_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2663_, 0, v___x_2659_);
lean_ctor_set(v___x_2663_, 1, v___x_2660_);
lean_ctor_set(v___x_2663_, 2, v___x_2661_);
lean_ctor_set(v___x_2663_, 3, v___x_2657_);
lean_ctor_set_uint8(v___x_2663_, sizeof(void*)*4, v___x_2662_);
lean_ctor_set_uint8(v___x_2663_, sizeof(void*)*4 + 1, v___x_2662_);
v___x_2664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2663_);
lean_ctor_set(v___x_2664_, 1, v___x_2661_);
{
struct lean_results_1 _res = l_Lean_Elab_addCompletionInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo_spec__0(v___x_2664_, v_a_2627_, v_a_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_);
v___y_2665_ = _res.v0;
v___y_2666_ = _res.v1;
}
lean_dec(v___y_2665_);
v___y_2635_ = v_a_2627_;
v___y_2636_ = v_a_2628_;
v___y_2637_ = v_a_2629_;
v___y_2638_ = v_a_2630_;
v___y_2639_ = v_a_2631_;
v___y_2640_ = v_a_2632_;
goto v___jp_2634_;
}
}
}
}
else
{
lean_dec(v_cfgType_x3f_2626_);
v___y_2635_ = v_a_2627_;
v___y_2636_ = v_a_2628_;
v___y_2637_ = v_a_2629_;
v___y_2638_ = v_a_2630_;
v___y_2639_ = v_a_2631_;
v___y_2640_ = v_a_2632_;
goto v___jp_2634_;
}
v___jp_2634_:
{
uint8_t v___x_2641_; 
v___x_2641_ = l_Lean_Syntax_hasMissing(v_cfgItem_2625_);
if (v___x_2641_ == 0)
{
lean_dec(v_cfg_2624_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr_spec__0___redArg();
}
else
{
uint8_t v_tag_2644_; 
v_tag_2644_ = 0;
struct lean_results_1 _res = {v_cfg_2624_, v_tag_2644_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg___boxed(lean_object* v_cfg_2667_, lean_object* v_cfgItem_2668_, lean_object* v_cfgType_x3f_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_){
_start:
{
lean_object* v_res_2677_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(v_cfg_2667_, v_cfgItem_2668_, v_cfgType_x3f_2669_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_);
v_res_2677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2677_, 0, _res.v0);
}
lean_dec(v_a_2675_);
lean_dec_ref(v_a_2674_);
lean_dec(v_a_2673_);
lean_dec_ref(v_a_2672_);
lean_dec(v_a_2671_);
lean_dec_ref(v_a_2670_);
lean_dec(v_cfgItem_2668_);
return v_res_2677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr(lean_object* v_00_u03b1_2678_, lean_object* v_cfg_2679_, lean_object* v_cfgItem_2680_, lean_object* v_cfgType_x3f_2681_, lean_object* v_a_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_, lean_object* v_a_2687_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(v_cfg_2679_, v_cfgItem_2680_, v_cfgType_x3f_2681_, v_a_2682_, v_a_2683_, v_a_2684_, v_a_2685_, v_a_2686_, v_a_2687_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___boxed(lean_object* v_00_u03b1_2691_, lean_object* v_cfg_2692_, lean_object* v_cfgItem_2693_, lean_object* v_cfgType_x3f_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_){
_start:
{
lean_object* v_res_2702_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr(v_00_u03b1_2691_, v_cfg_2692_, v_cfgItem_2693_, v_cfgType_x3f_2694_, v_a_2695_, v_a_2696_, v_a_2697_, v_a_2698_, v_a_2699_, v_a_2700_);
v_res_2702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2702_, 0, _res.v0);
}
lean_dec(v_a_2700_);
lean_dec_ref(v_a_2699_);
lean_dec(v_a_2698_);
lean_dec_ref(v_a_2697_);
lean_dec(v_a_2696_);
lean_dec_ref(v_a_2695_);
lean_dec(v_cfgItem_2693_);
return v_res_2702_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___redArg(lean_object* v_s_2703_, lean_object* v_a_2704_, uint8_t v_b_2705_){
_start:
{
lean_object* v_str_2706_; lean_object* v_startInclusive_2707_; lean_object* v_endExclusive_2708_; lean_object* v___x_2709_; uint8_t v_decide_2710_; 
v_str_2706_ = lean_ctor_get(v_s_2703_, 0);
v_startInclusive_2707_ = lean_ctor_get(v_s_2703_, 1);
v_endExclusive_2708_ = lean_ctor_get(v_s_2703_, 2);
v___x_2709_ = lean_nat_sub(v_endExclusive_2708_, v_startInclusive_2707_);
v_decide_2710_ = lean_nat_dec_eq(v_a_2704_, v___x_2709_);
lean_dec(v___x_2709_);
if (v_decide_2710_ == 0)
{
lean_object* v___x_2711_; uint32_t v___x_2712_; uint32_t v___x_2713_; uint8_t v___x_2714_; 
v___x_2711_ = lean_nat_add(v_startInclusive_2707_, v_a_2704_);
lean_dec(v_a_2704_);
v___x_2712_ = lean_string_utf8_get_fast(v_str_2706_, v___x_2711_);
v___x_2713_ = 46;
v___x_2714_ = lean_uint32_dec_eq(v___x_2712_, v___x_2713_);
if (v___x_2714_ == 0)
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2715_ = lean_string_utf8_next_fast(v_str_2706_, v___x_2711_);
lean_dec(v___x_2711_);
v___x_2716_ = lean_nat_sub(v___x_2715_, v_startInclusive_2707_);
v_a_2704_ = v___x_2716_;
v_b_2705_ = v___x_2714_;
goto _start;
}
else
{
lean_dec(v___x_2711_);
return v___x_2714_;
}
}
else
{
lean_dec(v_a_2704_);
return v_b_2705_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_s_2718_, lean_object* v_a_2719_, lean_object* v_b_2720_){
_start:
{
uint8_t v_b_boxed_2721_; uint8_t v_res_2722_; lean_object* v_r_2723_; 
v_b_boxed_2721_ = lean_unbox(v_b_2720_);
v_res_2722_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___redArg(v_s_2718_, v_a_2719_, v_b_boxed_2721_);
lean_dec_ref(v_s_2718_);
v_r_2723_ = lean_box(v_res_2722_);
return v_r_2723_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0(lean_object* v_s_2724_){
_start:
{
lean_object* v_searcher_2725_; uint8_t v___x_2726_; uint8_t v___x_2727_; 
v_searcher_2725_ = lean_unsigned_to_nat(0u);
v___x_2726_ = 0;
v___x_2727_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___redArg(v_s_2724_, v_searcher_2725_, v___x_2726_);
return v___x_2727_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0___boxed(lean_object* v_s_2728_){
_start:
{
uint8_t v_res_2729_; lean_object* v_r_2730_; 
v_res_2729_ = l_String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0(v_s_2728_);
lean_dec_ref(v_s_2728_);
v_r_2730_ = lean_box(v_res_2729_);
return v_r_2730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___lam__0(lean_object* v_si_2731_, lean_object* v_val_2732_){
_start:
{
lean_object* v___y_2734_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; uint8_t v___x_2743_; 
v___x_2740_ = lean_unsigned_to_nat(0u);
v___x_2741_ = lean_string_utf8_byte_size(v_val_2732_);
lean_inc_ref(v_val_2732_);
v___x_2742_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2742_, 0, v_val_2732_);
lean_ctor_set(v___x_2742_, 1, v___x_2740_);
lean_ctor_set(v___x_2742_, 2, v___x_2741_);
v___x_2743_ = l_String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0(v___x_2742_);
lean_dec_ref_known(v___x_2742_, 3);
if (v___x_2743_ == 0)
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
v___x_2744_ = lean_box(0);
lean_inc_ref(v_val_2732_);
v___x_2745_ = l_Lean_Name_str___override(v___x_2744_, v_val_2732_);
v___y_2734_ = v___x_2745_;
goto v___jp_2733_;
}
else
{
lean_object* v___x_2746_; 
lean_inc_ref(v_val_2732_);
v___x_2746_ = l_String_toName(v_val_2732_);
v___y_2734_ = v___x_2746_;
goto v___jp_2733_;
}
v___jp_2733_:
{
lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
v___x_2735_ = lean_unsigned_to_nat(0u);
v___x_2736_ = lean_string_utf8_byte_size(v_val_2732_);
v___x_2737_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2737_, 0, v_val_2732_);
lean_ctor_set(v___x_2737_, 1, v___x_2735_);
lean_ctor_set(v___x_2737_, 2, v___x_2736_);
v___x_2738_ = lean_box(0);
v___x_2739_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2739_, 0, v_si_2731_);
lean_ctor_set(v___x_2739_, 1, v___x_2737_);
lean_ctor_set(v___x_2739_, 2, v___y_2734_);
lean_ctor_set(v___x_2739_, 3, v___x_2738_);
return v___x_2739_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg(lean_object* v_eval_2748_, uint8_t v_logExceptions_2749_, lean_object* v_onErr_2750_, lean_object* v_init_2751_, lean_object* v_cfg_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_){
_start:
{
lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v___x_2783_; uint8_t v___x_2784_; 
v___x_2783_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__1));
lean_inc(v_cfg_2752_);
v___x_2784_ = l_Lean_Syntax_isOfKind(v_cfg_2752_, v___x_2783_);
if (v___x_2784_ == 0)
{
lean_object* v___x_2785_; lean_object* v___x_2786_; uint8_t v___x_2787_; 
v___x_2785_ = l_Lean_Syntax_getNumArgs(v_cfg_2752_);
v___x_2786_ = lean_unsigned_to_nat(1u);
v___x_2787_ = lean_nat_dec_eq(v___x_2785_, v___x_2786_);
if (v___x_2787_ == 0)
{
lean_object* v_atomAsIdent_2788_; uint8_t v___x_2789_; 
v_atomAsIdent_2788_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___closed__0));
v___x_2789_ = lean_nat_dec_le(v___x_2786_, v___x_2785_);
if (v___x_2789_ == 0)
{
lean_dec(v___x_2785_);
if (lean_obj_tag(v_cfg_2752_) == 2)
{
lean_object* v_info_2790_; lean_object* v_val_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; 
lean_dec_ref(v_onErr_2750_);
v_info_2790_ = lean_ctor_get(v_cfg_2752_, 0);
v_val_2791_ = lean_ctor_get(v_cfg_2752_, 1);
lean_inc_ref(v_val_2791_);
lean_inc(v_info_2790_);
v___x_2792_ = l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___lam__0(v_info_2790_, v_val_2791_);
v___x_2793_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7));
v___x_2794_ = l_Lean_mkCIdentFrom(v_cfg_2752_, v___x_2793_, v___x_2789_);
v___x_2795_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__8));
v___x_2796_ = l_Lean_TSyntax_getId(v___x_2792_);
v___x_2797_ = l_Lean_Name_eraseMacroScopes(v___x_2796_);
lean_dec(v___x_2796_);
v___x_2798_ = lean_box(0);
lean_inc(v___x_2792_);
v___x_2799_ = l_Lean_Syntax_identComponents(v___x_2792_, v___x_2798_);
v___x_2800_ = lean_box(0);
v___x_2801_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2801_, 0, v_cfg_2752_);
lean_ctor_set(v___x_2801_, 1, v___x_2792_);
lean_ctor_set(v___x_2801_, 2, v___x_2794_);
lean_ctor_set(v___x_2801_, 3, v___x_2795_);
lean_ctor_set(v___x_2801_, 4, v___x_2797_);
lean_ctor_set(v___x_2801_, 5, v___x_2799_);
lean_ctor_set(v___x_2801_, 6, v___x_2800_);
return l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg(v_eval_2748_, v_init_2751_, v___x_2801_, v_logExceptions_2749_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_);
}
else
{
lean_dec_ref(v_eval_2748_);
goto v___jp_2772_;
}
}
else
{
lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2804_ = lean_unsigned_to_nat(0u);
v___x_2805_ = l_Lean_Syntax_getArg(v_cfg_2752_, v___x_2804_);
if (lean_obj_tag(v___x_2805_) == 2)
{
lean_object* v_val_2806_; lean_object* v___y_2808_; uint8_t v_val_2809_; lean_object* v___x_2820_; uint8_t v___x_2821_; 
v_val_2806_ = lean_ctor_get(v___x_2805_, 1);
v___x_2820_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__11));
v___x_2821_ = lean_string_dec_eq(v_val_2806_, v___x_2820_);
if (v___x_2821_ == 0)
{
lean_object* v___x_2822_; uint8_t v___x_2823_; 
v___x_2822_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__12));
v___x_2823_ = lean_string_dec_eq(v_val_2806_, v___x_2822_);
if (v___x_2823_ == 0)
{
lean_object* v___x_2824_; uint8_t v___x_2825_; 
lean_inc_ref(v_val_2806_);
lean_dec_ref_known(v___x_2805_, 2);
v___x_2824_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__13));
v___x_2825_ = lean_string_dec_eq(v_val_2806_, v___x_2824_);
lean_dec_ref(v_val_2806_);
if (v___x_2825_ == 0)
{
lean_dec(v___x_2785_);
lean_dec_ref(v_eval_2748_);
goto v___jp_2772_;
}
else
{
lean_object* v___x_2826_; uint8_t v___x_2827_; 
v___x_2826_ = lean_unsigned_to_nat(5u);
v___x_2827_ = lean_nat_dec_le(v___x_2785_, v___x_2826_);
lean_dec(v___x_2785_);
if (v___x_2827_ == 0)
{
lean_dec_ref(v_eval_2748_);
goto v___jp_2772_;
}
else
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2828_ = l_Lean_Syntax_getArg(v_cfg_2752_, v___x_2786_);
v___x_2829_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__4(v_atomAsIdent_2788_, v___x_2828_);
if (lean_obj_tag(v___x_2829_) == 1)
{
lean_object* v_val_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; 
lean_dec_ref(v_onErr_2750_);
v_val_2830_ = lean_ctor_get(v___x_2829_, 0);
lean_inc_n(v_val_2830_, 2);
lean_dec_ref_known(v___x_2829_, 1);
v___x_2831_ = lean_unsigned_to_nat(3u);
v___x_2832_ = l_Lean_Syntax_getArg(v_cfg_2752_, v___x_2831_);
v___x_2833_ = lean_box(0);
v___x_2834_ = l_Lean_TSyntax_getId(v_val_2830_);
v___x_2835_ = l_Lean_Name_eraseMacroScopes(v___x_2834_);
lean_dec(v___x_2834_);
v___x_2836_ = l_Lean_Syntax_identComponents(v_val_2830_, v___x_2833_);
v___x_2837_ = lean_box(0);
v___x_2838_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2838_, 0, v_cfg_2752_);
lean_ctor_set(v___x_2838_, 1, v_val_2830_);
lean_ctor_set(v___x_2838_, 2, v___x_2832_);
lean_ctor_set(v___x_2838_, 3, v___x_2833_);
lean_ctor_set(v___x_2838_, 4, v___x_2835_);
lean_ctor_set(v___x_2838_, 5, v___x_2836_);
lean_ctor_set(v___x_2838_, 6, v___x_2837_);
return l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg(v_eval_2748_, v_init_2751_, v___x_2838_, v_logExceptions_2749_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_);
}
else
{
lean_dec(v___x_2829_);
lean_dec_ref(v_eval_2748_);
goto v___jp_2772_;
}
}
}
}
else
{
lean_object* v___x_2841_; lean_object* v___x_2842_; 
v___x_2841_ = lean_box(v___x_2821_);
v___x_2842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2842_, 0, v___x_2841_);
v___y_2808_ = v___x_2842_;
v_val_2809_ = v___x_2821_;
goto v___jp_2807_;
}
}
else
{
lean_object* v___x_2843_; lean_object* v___x_2844_; 
v___x_2843_ = lean_box(v___x_2789_);
v___x_2844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2844_, 0, v___x_2843_);
v___y_2808_ = v___x_2844_;
v_val_2809_ = v___x_2789_;
goto v___jp_2807_;
}
v___jp_2807_:
{
lean_object* v___x_2810_; uint8_t v___x_2811_; 
v___x_2810_ = lean_unsigned_to_nat(2u);
v___x_2811_ = lean_nat_dec_eq(v___x_2785_, v___x_2810_);
lean_dec(v___x_2785_);
if (v___x_2811_ == 0)
{
lean_dec(v___y_2808_);
lean_dec_ref_known(v___x_2805_, 2);
lean_dec_ref(v_eval_2748_);
goto v___jp_2772_;
}
else
{
lean_object* v___x_2812_; lean_object* v___x_2813_; 
v___x_2812_ = l_Lean_Syntax_getArg(v_cfg_2752_, v___x_2786_);
v___x_2813_ = l_Lean_Elab_ConfigEval_foldConfigM___redArg___lam__4(v_atomAsIdent_2788_, v___x_2812_);
if (lean_obj_tag(v___x_2813_) == 1)
{
lean_dec_ref(v_onErr_2750_);
if (v_val_2809_ == 0)
{
lean_object* v_val_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; 
v_val_2814_ = lean_ctor_get(v___x_2813_, 0);
lean_inc(v_val_2814_);
lean_dec_ref_known(v___x_2813_, 1);
v___x_2815_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__10));
v___x_2816_ = l_Lean_mkCIdentFrom(v___x_2805_, v___x_2815_, v_val_2809_);
lean_dec_ref_known(v___x_2805_, 2);
v___y_2761_ = v_val_2814_;
v___y_2762_ = v___y_2808_;
v___y_2763_ = v___x_2816_;
goto v___jp_2760_;
}
else
{
lean_object* v_val_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; 
v_val_2817_ = lean_ctor_get(v___x_2813_, 0);
lean_inc(v_val_2817_);
lean_dec_ref_known(v___x_2813_, 1);
v___x_2818_ = ((lean_object*)(l_Lean_Elab_ConfigEval_foldConfigM___redArg___closed__7));
v___x_2819_ = l_Lean_mkCIdentFrom(v___x_2805_, v___x_2818_, v___x_2787_);
lean_dec_ref_known(v___x_2805_, 2);
v___y_2761_ = v_val_2817_;
v___y_2762_ = v___y_2808_;
v___y_2763_ = v___x_2819_;
goto v___jp_2760_;
}
}
else
{
lean_dec(v___x_2813_);
lean_dec(v___y_2808_);
lean_dec_ref_known(v___x_2805_, 2);
lean_dec_ref(v_eval_2748_);
goto v___jp_2772_;
}
}
}
}
else
{
lean_dec(v___x_2805_);
lean_dec(v___x_2785_);
lean_dec_ref(v_eval_2748_);
goto v___jp_2772_;
}
}
}
else
{
lean_object* v___x_2845_; lean_object* v___x_2846_; 
lean_dec(v___x_2785_);
v___x_2845_ = lean_unsigned_to_nat(0u);
v___x_2846_ = l_Lean_Syntax_getArg(v_cfg_2752_, v___x_2845_);
lean_dec(v_cfg_2752_);
v_cfg_2752_ = v___x_2846_;
goto _start;
}
}
else
{
lean_object* v___x_2849_; lean_object* v___y_2850_; uint8_t v___y_2851_; 
v___x_2849_ = l_Lean_Syntax_getArgs(v_cfg_2752_);
lean_dec(v_cfg_2752_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg(v_eval_2748_, v_logExceptions_2749_, v_onErr_2750_, v_init_2751_, v___x_2849_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_);
v___y_2850_ = _res.v0;
v___y_2851_ = _res.v1;
}
lean_dec_ref(v___x_2849_);
struct lean_results_1 _res = {v___y_2850_, v___y_2851_};
return _res;
}
v___jp_2760_:
{
lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; 
v___x_2764_ = l_Lean_TSyntax_getId(v___y_2761_);
v___x_2765_ = l_Lean_Name_eraseMacroScopes(v___x_2764_);
lean_dec(v___x_2764_);
v___x_2766_ = lean_box(0);
lean_inc(v___y_2761_);
v___x_2767_ = l_Lean_Syntax_identComponents(v___y_2761_, v___x_2766_);
v___x_2768_ = lean_box(0);
v___x_2769_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2769_, 0, v_cfg_2752_);
lean_ctor_set(v___x_2769_, 1, v___y_2761_);
lean_ctor_set(v___x_2769_, 2, v___y_2763_);
lean_ctor_set(v___x_2769_, 3, v___y_2762_);
lean_ctor_set(v___x_2769_, 4, v___x_2765_);
lean_ctor_set(v___x_2769_, 5, v___x_2767_);
lean_ctor_set(v___x_2769_, 6, v___x_2768_);
return l_Lean_Elab_ConfigEval_EvalConfigItem_trySet___redArg(v_eval_2748_, v_init_2751_, v___x_2769_, v_logExceptions_2749_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_);
}
v___jp_2772_:
{
lean_object* v_toCold_2773_; lean_object* v_currRecDepth_2774_; lean_object* v_ref_2775_; uint16_t v_optionFlags_2776_; uint8_t v_suppressElabErrors_2777_; uint8_t v_checkDeprecated_2778_; uint8_t v_isRecordingDeps_2779_; lean_object* v_ref_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; 
v_toCold_2773_ = lean_ctor_get(v___y_2757_, 0);
v_currRecDepth_2774_ = lean_ctor_get(v___y_2757_, 1);
v_ref_2775_ = lean_ctor_get(v___y_2757_, 2);
v_optionFlags_2776_ = lean_ctor_get_uint16(v___y_2757_, sizeof(void*)*3);
v_suppressElabErrors_2777_ = lean_ctor_get_uint8(v___y_2757_, sizeof(void*)*3 + 2);
v_checkDeprecated_2778_ = lean_ctor_get_uint8(v___y_2757_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2779_ = lean_ctor_get_uint8(v___y_2757_, sizeof(void*)*3 + 4);
v_ref_2780_ = l_Lean_replaceRef(v_cfg_2752_, v_ref_2775_);
lean_inc(v_currRecDepth_2774_);
lean_inc_ref(v_toCold_2773_);
v___x_2781_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2781_, 0, v_toCold_2773_);
lean_ctor_set(v___x_2781_, 1, v_currRecDepth_2774_);
lean_ctor_set(v___x_2781_, 2, v_ref_2780_);
lean_ctor_set_uint16(v___x_2781_, sizeof(void*)*3, v_optionFlags_2776_);
lean_ctor_set_uint8(v___x_2781_, sizeof(void*)*3 + 2, v_suppressElabErrors_2777_);
lean_ctor_set_uint8(v___x_2781_, sizeof(void*)*3 + 3, v_checkDeprecated_2778_);
lean_ctor_set_uint8(v___x_2781_, sizeof(void*)*3 + 4, v_isRecordingDeps_2779_);
lean_inc(v___y_2758_);
lean_inc(v___y_2756_);
lean_inc_ref(v___y_2755_);
lean_inc(v___y_2754_);
lean_inc_ref(v___y_2753_);
v___x_2782_ = lean_apply_9(v_onErr_2750_, v_init_2751_, v_cfg_2752_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___x_2781_, v___y_2758_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2782_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2782_);
lean_dec_ref(v___x_2782_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___redArg(lean_object* v_eval_2852_, uint8_t v_logExceptions_2853_, lean_object* v_onErr_2854_, lean_object* v_as_2855_, size_t v_i_2856_, size_t v_stop_2857_, lean_object* v_b_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_){
_start:
{
uint8_t v___x_2866_; 
v___x_2866_ = lean_usize_dec_eq(v_i_2856_, v_stop_2857_);
if (v___x_2866_ == 0)
{
lean_object* v___x_2867_; lean_object* v___y_2868_; uint8_t v___y_2869_; 
v___x_2867_ = lean_array_uget_borrowed(v_as_2855_, v_i_2856_);
lean_inc(v___x_2867_);
lean_inc_ref(v_onErr_2854_);
lean_inc_ref(v_eval_2852_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg(v_eval_2852_, v_logExceptions_2853_, v_onErr_2854_, v_b_2858_, v___x_2867_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_);
v___y_2868_ = _res.v0;
v___y_2869_ = _res.v1;
}
if (v___y_2869_ == 0)
{
size_t v___x_2870_; size_t v___x_2871_; 
v___x_2870_ = ((size_t)1ULL);
v___x_2871_ = lean_usize_add(v_i_2856_, v___x_2870_);
v_i_2856_ = v___x_2871_;
v_b_2858_ = v___y_2868_;
goto _start;
}
else
{
lean_dec_ref(v_onErr_2854_);
lean_dec_ref(v_eval_2852_);
struct lean_results_1 _res = {v___y_2868_, v___y_2869_};
return _res;
}
}
else
{
uint8_t v_tag_2874_; 
lean_dec_ref(v_onErr_2854_);
lean_dec_ref(v_eval_2852_);
v_tag_2874_ = 0;
struct lean_results_1 _res = {v_b_2858_, v_tag_2874_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg(lean_object* v_eval_2875_, uint8_t v_logExceptions_2876_, lean_object* v_onErr_2877_, lean_object* v_init_2878_, lean_object* v_cfgs_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_){
_start:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; 
v___x_2887_ = lean_unsigned_to_nat(0u);
v___x_2888_ = lean_array_get_size(v_cfgs_2879_);
v___x_2889_ = lean_nat_dec_lt(v___x_2887_, v___x_2888_);
if (v___x_2889_ == 0)
{
uint8_t v_tag_2890_; 
lean_dec_ref(v_onErr_2877_);
lean_dec_ref(v_eval_2875_);
v_tag_2890_ = 0;
struct lean_results_1 _res = {v_init_2878_, v_tag_2890_};
return _res;
}
else
{
size_t v___x_2891_; size_t v___x_2892_; 
v___x_2891_ = ((size_t)0ULL);
v___x_2892_ = lean_usize_of_nat(v___x_2888_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___redArg(v_eval_2875_, v_logExceptions_2876_, v_onErr_2877_, v_cfgs_2879_, v___x_2891_, v___x_2892_, v_init_2878_, v___y_2880_, v___y_2881_, v___y_2882_, v___y_2883_, v___y_2884_, v___y_2885_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg___boxed(lean_object* v_eval_2895_, lean_object* v_logExceptions_2896_, lean_object* v_onErr_2897_, lean_object* v_init_2898_, lean_object* v_cfgs_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_){
_start:
{
uint8_t v_logExceptions_boxed_2907_; lean_object* v_res_2908_; 
v_logExceptions_boxed_2907_ = lean_unbox(v_logExceptions_2896_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg(v_eval_2895_, v_logExceptions_boxed_2907_, v_onErr_2897_, v_init_2898_, v_cfgs_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
v_res_2908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2908_, 0, _res.v0);
}
lean_dec(v___y_2905_);
lean_dec_ref(v___y_2904_);
lean_dec(v___y_2903_);
lean_dec_ref(v___y_2902_);
lean_dec(v___y_2901_);
lean_dec_ref(v___y_2900_);
lean_dec_ref(v_cfgs_2899_);
return v_res_2908_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_eval_2909_, lean_object* v_logExceptions_2910_, lean_object* v_onErr_2911_, lean_object* v_as_2912_, lean_object* v_i_2913_, lean_object* v_stop_2914_, lean_object* v_b_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_){
_start:
{
uint8_t v_logExceptions_boxed_2923_; size_t v_i_boxed_2924_; size_t v_stop_boxed_2925_; lean_object* v_res_2926_; 
v_logExceptions_boxed_2923_ = lean_unbox(v_logExceptions_2910_);
v_i_boxed_2924_ = lean_unbox_usize(v_i_2913_);
lean_dec(v_i_2913_);
v_stop_boxed_2925_ = lean_unbox_usize(v_stop_2914_);
lean_dec(v_stop_2914_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___redArg(v_eval_2909_, v_logExceptions_boxed_2923_, v_onErr_2911_, v_as_2912_, v_i_boxed_2924_, v_stop_boxed_2925_, v_b_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_);
v_res_2926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2926_, 0, _res.v0);
}
lean_dec(v___y_2921_);
lean_dec_ref(v___y_2920_);
lean_dec(v___y_2919_);
lean_dec_ref(v___y_2918_);
lean_dec(v___y_2917_);
lean_dec_ref(v___y_2916_);
lean_dec_ref(v_as_2912_);
return v_res_2926_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg___boxed(lean_object* v_eval_2927_, lean_object* v_logExceptions_2928_, lean_object* v_onErr_2929_, lean_object* v_init_2930_, lean_object* v_cfg_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_){
_start:
{
uint8_t v_logExceptions_boxed_2939_; lean_object* v_res_2940_; 
v_logExceptions_boxed_2939_ = lean_unbox(v_logExceptions_2928_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg(v_eval_2927_, v_logExceptions_boxed_2939_, v_onErr_2929_, v_init_2930_, v_cfg_2931_, v___y_2932_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v_res_2940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2940_, 0, _res.v0);
}
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
lean_dec(v___y_2933_);
lean_dec_ref(v___y_2932_);
return v_res_2940_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig___redArg(lean_object* v_eval_2941_, lean_object* v_init_2942_, lean_object* v_cfg_2943_, lean_object* v_onErr_2944_, uint8_t v_logExceptions_2945_, lean_object* v_a_2946_, lean_object* v_a_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_){
_start:
{
return l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg(v_eval_2941_, v_logExceptions_2945_, v_onErr_2944_, v_init_2942_, v_cfg_2943_, v_a_2946_, v_a_2947_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig___redArg___boxed(lean_object* v_eval_2955_, lean_object* v_init_2956_, lean_object* v_cfg_2957_, lean_object* v_onErr_2958_, lean_object* v_logExceptions_2959_, lean_object* v_a_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_){
_start:
{
uint8_t v_logExceptions_boxed_2967_; lean_object* v_res_2968_; 
v_logExceptions_boxed_2967_ = lean_unbox(v_logExceptions_2959_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig___redArg(v_eval_2955_, v_init_2956_, v_cfg_2957_, v_onErr_2958_, v_logExceptions_boxed_2967_, v_a_2960_, v_a_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_);
v_res_2968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2968_, 0, _res.v0);
}
lean_dec(v_a_2965_);
lean_dec_ref(v_a_2964_);
lean_dec(v_a_2963_);
lean_dec_ref(v_a_2962_);
lean_dec(v_a_2961_);
lean_dec_ref(v_a_2960_);
return v_res_2968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig(lean_object* v_00_u03b1_2969_, lean_object* v_eval_2970_, lean_object* v_init_2971_, lean_object* v_cfg_2972_, lean_object* v_onErr_2973_, uint8_t v_logExceptions_2974_, lean_object* v_a_2975_, lean_object* v_a_2976_, lean_object* v_a_2977_, lean_object* v_a_2978_, lean_object* v_a_2979_, lean_object* v_a_2980_){
_start:
{
return l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg(v_eval_2970_, v_logExceptions_2974_, v_onErr_2973_, v_init_2971_, v_cfg_2972_, v_a_2975_, v_a_2976_, v_a_2977_, v_a_2978_, v_a_2979_, v_a_2980_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig___boxed(lean_object* v_00_u03b1_2984_, lean_object* v_eval_2985_, lean_object* v_init_2986_, lean_object* v_cfg_2987_, lean_object* v_onErr_2988_, lean_object* v_logExceptions_2989_, lean_object* v_a_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_){
_start:
{
uint8_t v_logExceptions_boxed_2997_; lean_object* v_res_2998_; 
v_logExceptions_boxed_2997_ = lean_unbox(v_logExceptions_2989_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig(v_00_u03b1_2984_, v_eval_2985_, v_init_2986_, v_cfg_2987_, v_onErr_2988_, v_logExceptions_boxed_2997_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_, v_a_2994_, v_a_2995_);
v_res_2998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2998_, 0, _res.v0);
}
lean_dec(v_a_2995_);
lean_dec_ref(v_a_2994_);
lean_dec(v_a_2993_);
lean_dec_ref(v_a_2992_);
lean_dec(v_a_2991_);
lean_dec_ref(v_a_2990_);
return v_res_2998_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0(lean_object* v_00_u03b1_2999_, lean_object* v_eval_3000_, uint8_t v_logExceptions_3001_, lean_object* v_onErr_3002_, lean_object* v_init_3003_, lean_object* v_cfg_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_){
_start:
{
return l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg(v_eval_3000_, v_logExceptions_3001_, v_onErr_3002_, v_init_3003_, v_cfg_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___boxed(lean_object* v_00_u03b1_3014_, lean_object* v_eval_3015_, lean_object* v_logExceptions_3016_, lean_object* v_onErr_3017_, lean_object* v_init_3018_, lean_object* v_cfg_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_){
_start:
{
uint8_t v_logExceptions_boxed_3027_; lean_object* v_res_3028_; 
v_logExceptions_boxed_3027_ = lean_unbox(v_logExceptions_3016_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0(v_00_u03b1_3014_, v_eval_3015_, v_logExceptions_boxed_3027_, v_onErr_3017_, v_init_3018_, v_cfg_3019_, v___y_3020_, v___y_3021_, v___y_3022_, v___y_3023_, v___y_3024_, v___y_3025_);
v_res_3028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3028_, 0, _res.v0);
}
lean_dec(v___y_3025_);
lean_dec_ref(v___y_3024_);
lean_dec(v___y_3023_);
lean_dec_ref(v___y_3022_);
lean_dec(v___y_3021_);
lean_dec_ref(v___y_3020_);
return v_res_3028_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1(lean_object* v_00_u03b1_3029_, lean_object* v_eval_3030_, uint8_t v_logExceptions_3031_, lean_object* v_onErr_3032_, lean_object* v_init_3033_, lean_object* v_cfgs_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_){
_start:
{
return l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg(v_eval_3030_, v_logExceptions_3031_, v_onErr_3032_, v_init_3033_, v_cfgs_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3044_, lean_object* v_eval_3045_, lean_object* v_logExceptions_3046_, lean_object* v_onErr_3047_, lean_object* v_init_3048_, lean_object* v_cfgs_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_){
_start:
{
uint8_t v_logExceptions_boxed_3057_; lean_object* v_res_3058_; 
v_logExceptions_boxed_3057_ = lean_unbox(v_logExceptions_3046_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1(v_00_u03b1_3044_, v_eval_3045_, v_logExceptions_boxed_3057_, v_onErr_3047_, v_init_3048_, v_cfgs_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
v_res_3058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3058_, 0, _res.v0);
}
lean_dec(v___y_3055_);
lean_dec_ref(v___y_3054_);
lean_dec(v___y_3053_);
lean_dec_ref(v___y_3052_);
lean_dec(v___y_3051_);
lean_dec_ref(v___y_3050_);
lean_dec_ref(v_cfgs_3049_);
return v_res_3058_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1(lean_object* v_s_3059_, lean_object* v_inst_3060_, lean_object* v_R_3061_, lean_object* v_a_3062_, uint8_t v_b_3063_, lean_object* v_c_3064_){
_start:
{
uint8_t v___x_3065_; 
v___x_3065_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___redArg(v_s_3059_, v_a_3062_, v_b_3063_);
return v___x_3065_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1___boxed(lean_object* v_s_3066_, lean_object* v_inst_3067_, lean_object* v_R_3068_, lean_object* v_a_3069_, lean_object* v_b_3070_, lean_object* v_c_3071_){
_start:
{
uint8_t v_b_boxed_3072_; uint8_t v_res_3073_; lean_object* v_r_3074_; 
v_b_boxed_3072_ = lean_unbox(v_b_3070_);
v_res_3073_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__0_spec__1(v_s_3066_, v_inst_3067_, v_R_3068_, v_a_3069_, v_b_boxed_3072_, v_c_3071_);
lean_dec_ref(v_s_3066_);
v_r_3074_ = lean_box(v_res_3073_);
return v_r_3074_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_3075_, lean_object* v_eval_3076_, uint8_t v_logExceptions_3077_, lean_object* v_onErr_3078_, lean_object* v_as_3079_, size_t v_i_3080_, size_t v_stop_3081_, lean_object* v_b_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___redArg(v_eval_3076_, v_logExceptions_3077_, v_onErr_3078_, v_as_3079_, v_i_3080_, v_stop_3081_, v_b_3082_, v___y_3083_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3088_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_3092_, lean_object* v_eval_3093_, lean_object* v_logExceptions_3094_, lean_object* v_onErr_3095_, lean_object* v_as_3096_, lean_object* v_i_3097_, lean_object* v_stop_3098_, lean_object* v_b_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_){
_start:
{
uint8_t v_logExceptions_boxed_3107_; size_t v_i_boxed_3108_; size_t v_stop_boxed_3109_; lean_object* v_res_3110_; 
v_logExceptions_boxed_3107_ = lean_unbox(v_logExceptions_3094_);
v_i_boxed_3108_ = lean_unbox_usize(v_i_3097_);
lean_dec(v_i_3097_);
v_stop_boxed_3109_ = lean_unbox_usize(v_stop_3098_);
lean_dec(v_stop_3098_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1_spec__3(v_00_u03b1_3092_, v_eval_3093_, v_logExceptions_boxed_3107_, v_onErr_3095_, v_as_3096_, v_i_boxed_3108_, v_stop_boxed_3109_, v_b_3099_, v___y_3100_, v___y_3101_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_);
v_res_3110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3110_, 0, _res.v0);
}
lean_dec(v___y_3105_);
lean_dec_ref(v___y_3104_);
lean_dec(v___y_3103_);
lean_dec_ref(v___y_3102_);
lean_dec(v___y_3101_);
lean_dec_ref(v___y_3100_);
lean_dec_ref(v_as_3096_);
return v_res_3110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs___redArg(lean_object* v_eval_3111_, lean_object* v_init_3112_, lean_object* v_cfgs_3113_, lean_object* v_onErr_3114_, uint8_t v_logExceptions_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_, lean_object* v_a_3120_, lean_object* v_a_3121_){
_start:
{
return l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg(v_eval_3111_, v_logExceptions_3115_, v_onErr_3114_, v_init_3112_, v_cfgs_3113_, v_a_3116_, v_a_3117_, v_a_3118_, v_a_3119_, v_a_3120_, v_a_3121_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs___redArg___boxed(lean_object* v_eval_3125_, lean_object* v_init_3126_, lean_object* v_cfgs_3127_, lean_object* v_onErr_3128_, lean_object* v_logExceptions_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_, lean_object* v_a_3133_, lean_object* v_a_3134_, lean_object* v_a_3135_, lean_object* v_a_3136_){
_start:
{
uint8_t v_logExceptions_boxed_3137_; lean_object* v_res_3138_; 
v_logExceptions_boxed_3137_ = lean_unbox(v_logExceptions_3129_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs___redArg(v_eval_3125_, v_init_3126_, v_cfgs_3127_, v_onErr_3128_, v_logExceptions_boxed_3137_, v_a_3130_, v_a_3131_, v_a_3132_, v_a_3133_, v_a_3134_, v_a_3135_);
v_res_3138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3138_, 0, _res.v0);
}
lean_dec(v_a_3135_);
lean_dec_ref(v_a_3134_);
lean_dec(v_a_3133_);
lean_dec_ref(v_a_3132_);
lean_dec(v_a_3131_);
lean_dec_ref(v_a_3130_);
lean_dec_ref(v_cfgs_3127_);
return v_res_3138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs(lean_object* v_00_u03b1_3139_, lean_object* v_eval_3140_, lean_object* v_init_3141_, lean_object* v_cfgs_3142_, lean_object* v_onErr_3143_, uint8_t v_logExceptions_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_){
_start:
{
return l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg(v_eval_3140_, v_logExceptions_3144_, v_onErr_3143_, v_init_3141_, v_cfgs_3142_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v_a_3149_, v_a_3150_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs___boxed(lean_object* v_00_u03b1_3154_, lean_object* v_eval_3155_, lean_object* v_init_3156_, lean_object* v_cfgs_3157_, lean_object* v_onErr_3158_, lean_object* v_logExceptions_3159_, lean_object* v_a_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_){
_start:
{
uint8_t v_logExceptions_boxed_3167_; lean_object* v_res_3168_; 
v_logExceptions_boxed_3167_ = lean_unbox(v_logExceptions_3159_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs(v_00_u03b1_3154_, v_eval_3155_, v_init_3156_, v_cfgs_3157_, v_onErr_3158_, v_logExceptions_boxed_3167_, v_a_3160_, v_a_3161_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_);
v_res_3168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3168_, 0, _res.v0);
}
lean_dec(v_a_3165_);
lean_dec_ref(v_a_3164_);
lean_dec(v_a_3163_);
lean_dec_ref(v_a_3162_);
lean_dec(v_a_3161_);
lean_dec_ref(v_a_3160_);
lean_dec_ref(v_cfgs_3157_);
return v_res_3168_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_3169_; lean_object* v___x_3170_; 
v___x_3169_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_3170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3170_, 0, v___x_3169_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg(){
_start:
{
lean_object* v___x_3172_; 
v___x_3172_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg___closed__0);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg___boxed(lean_object* v___dummy_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg();
return v_res_3174_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0(void){
_start:
{
lean_object* v___x_3175_; 
v___x_3175_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___redArg();
return v___x_3175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2(lean_object* v_00_u03b2_3176_){
_start:
{
lean_object* v___x_3177_; 
v___x_3177_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0);
return v___x_3177_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_ConfigEval_runConfigElab___redArg___lam__0(lean_object* v_x_3178_){
_start:
{
uint8_t v___x_3179_; 
v___x_3179_ = 0;
return v___x_3179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___lam__0___boxed(lean_object* v_x_3180_){
_start:
{
uint8_t v_res_3181_; lean_object* v_r_3182_; 
v_res_3181_ = l_Lean_Elab_ConfigEval_runConfigElab___redArg___lam__0(v_x_3180_);
lean_dec(v_x_3180_);
v_r_3182_ = lean_box(v_res_3181_);
return v_r_3182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___redArg(lean_object* v___y_3183_){
_start:
{
lean_object* v___x_3185_; lean_object* v_infoState_3186_; lean_object* v_trees_3187_; lean_object* v___x_3188_; lean_object* v_infoState_3189_; lean_object* v_env_3190_; lean_object* v_nextMacroScope_3191_; lean_object* v_ngen_3192_; lean_object* v_auxDeclNGen_3193_; lean_object* v_traceState_3194_; lean_object* v_cache_3195_; lean_object* v_recordedDeps_3196_; lean_object* v_messages_3197_; lean_object* v_snapshotTasks_3198_; lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3221_; 
v___x_3185_ = lean_st_ref_get(v___y_3183_);
v_infoState_3186_ = lean_ctor_get(v___x_3185_, 8);
lean_inc_ref(v_infoState_3186_);
lean_dec(v___x_3185_);
v_trees_3187_ = lean_ctor_get(v_infoState_3186_, 2);
lean_inc_ref(v_trees_3187_);
lean_dec_ref(v_infoState_3186_);
v___x_3188_ = lean_st_ref_take(v___y_3183_);
v_infoState_3189_ = lean_ctor_get(v___x_3188_, 8);
v_env_3190_ = lean_ctor_get(v___x_3188_, 0);
v_nextMacroScope_3191_ = lean_ctor_get(v___x_3188_, 1);
v_ngen_3192_ = lean_ctor_get(v___x_3188_, 2);
v_auxDeclNGen_3193_ = lean_ctor_get(v___x_3188_, 3);
v_traceState_3194_ = lean_ctor_get(v___x_3188_, 4);
v_cache_3195_ = lean_ctor_get(v___x_3188_, 5);
v_recordedDeps_3196_ = lean_ctor_get(v___x_3188_, 6);
v_messages_3197_ = lean_ctor_get(v___x_3188_, 7);
v_snapshotTasks_3198_ = lean_ctor_get(v___x_3188_, 9);
v_isSharedCheck_3221_ = !lean_is_exclusive(v___x_3188_);
if (v_isSharedCheck_3221_ == 0)
{
v___x_3200_ = v___x_3188_;
v_isShared_3201_ = v_isSharedCheck_3221_;
goto v_resetjp_3199_;
}
else
{
lean_inc(v_snapshotTasks_3198_);
lean_inc(v_infoState_3189_);
lean_inc(v_messages_3197_);
lean_inc(v_recordedDeps_3196_);
lean_inc(v_cache_3195_);
lean_inc(v_traceState_3194_);
lean_inc(v_auxDeclNGen_3193_);
lean_inc(v_ngen_3192_);
lean_inc(v_nextMacroScope_3191_);
lean_inc(v_env_3190_);
lean_dec(v___x_3188_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3221_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
uint8_t v_enabled_3202_; lean_object* v_assignment_3203_; lean_object* v_lazyAssignment_3204_; lean_object* v___x_3206_; uint8_t v_isShared_3207_; uint8_t v_isSharedCheck_3219_; 
v_enabled_3202_ = lean_ctor_get_uint8(v_infoState_3189_, sizeof(void*)*3);
v_assignment_3203_ = lean_ctor_get(v_infoState_3189_, 0);
v_lazyAssignment_3204_ = lean_ctor_get(v_infoState_3189_, 1);
v_isSharedCheck_3219_ = !lean_is_exclusive(v_infoState_3189_);
if (v_isSharedCheck_3219_ == 0)
{
lean_object* v_unused_3220_; 
v_unused_3220_ = lean_ctor_get(v_infoState_3189_, 2);
lean_dec(v_unused_3220_);
v___x_3206_ = v_infoState_3189_;
v_isShared_3207_ = v_isSharedCheck_3219_;
goto v_resetjp_3205_;
}
else
{
lean_inc(v_lazyAssignment_3204_);
lean_inc(v_assignment_3203_);
lean_dec(v_infoState_3189_);
v___x_3206_ = lean_box(0);
v_isShared_3207_ = v_isSharedCheck_3219_;
goto v_resetjp_3205_;
}
v_resetjp_3205_:
{
lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3212_; 
v___x_3208_ = lean_unsigned_to_nat(32u);
v___x_3209_ = lean_mk_empty_array_with_capacity(v___x_3208_);
lean_dec_ref(v___x_3209_);
v___x_3210_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__1___closed__1);
if (v_isShared_3207_ == 0)
{
lean_ctor_set(v___x_3206_, 2, v___x_3210_);
v___x_3212_ = v___x_3206_;
goto v_reusejp_3211_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v_assignment_3203_);
lean_ctor_set(v_reuseFailAlloc_3218_, 1, v_lazyAssignment_3204_);
lean_ctor_set(v_reuseFailAlloc_3218_, 2, v___x_3210_);
lean_ctor_set_uint8(v_reuseFailAlloc_3218_, sizeof(void*)*3, v_enabled_3202_);
v___x_3212_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3211_;
}
v_reusejp_3211_:
{
lean_object* v___x_3214_; 
if (v_isShared_3201_ == 0)
{
lean_ctor_set(v___x_3200_, 8, v___x_3212_);
v___x_3214_ = v___x_3200_;
goto v_reusejp_3213_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v_env_3190_);
lean_ctor_set(v_reuseFailAlloc_3217_, 1, v_nextMacroScope_3191_);
lean_ctor_set(v_reuseFailAlloc_3217_, 2, v_ngen_3192_);
lean_ctor_set(v_reuseFailAlloc_3217_, 3, v_auxDeclNGen_3193_);
lean_ctor_set(v_reuseFailAlloc_3217_, 4, v_traceState_3194_);
lean_ctor_set(v_reuseFailAlloc_3217_, 5, v_cache_3195_);
lean_ctor_set(v_reuseFailAlloc_3217_, 6, v_recordedDeps_3196_);
lean_ctor_set(v_reuseFailAlloc_3217_, 7, v_messages_3197_);
lean_ctor_set(v_reuseFailAlloc_3217_, 8, v___x_3212_);
lean_ctor_set(v_reuseFailAlloc_3217_, 9, v_snapshotTasks_3198_);
v___x_3214_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3213_;
}
v_reusejp_3213_:
{
lean_object* v___x_3215_; uint8_t v_tag_3216_; 
v___x_3215_ = lean_st_ref_put(v___y_3183_, v___x_3214_);
v_tag_3216_ = 0;
struct lean_results_1 _res = {v_trees_3187_, v_tag_3216_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v___y_3222_, lean_object* v___y_3223_){
_start:
{
lean_object* v_res_3224_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___redArg(v___y_3222_);
v_res_3224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3224_, 0, _res.v0);
}
lean_dec(v___y_3222_);
return v_res_3224_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__9(lean_object* v___x_3225_, lean_object* v_ctx_x3f_3226_, size_t v_sz_3227_, size_t v_i_3228_, lean_object* v_bs_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_){
_start:
{
uint8_t v___x_3237_; 
v___x_3237_ = lean_usize_dec_lt(v_i_3228_, v_sz_3227_);
if (v___x_3237_ == 0)
{
uint8_t v_tag_3238_; 
lean_dec_ref(v_ctx_x3f_3226_);
v_tag_3238_ = 0;
struct lean_results_1 _res = {v_bs_3229_, v_tag_3238_};
return _res;
}
else
{
lean_object* v_assignment_3239_; lean_object* v_v_3240_; lean_object* v___x_3241_; lean_object* v_bs_x27_3242_; lean_object* v_a_3244_; lean_object* v_tree_3250_; lean_object* v___x_3251_; 
v_assignment_3239_ = lean_ctor_get(v___x_3225_, 0);
v_v_3240_ = lean_array_uget(v_bs_3229_, v_i_3228_);
v___x_3241_ = lean_unsigned_to_nat(0u);
v_bs_x27_3242_ = lean_array_uset(v_bs_3229_, v_i_3228_, v___x_3241_);
v_tree_3250_ = l_Lean_Elab_InfoTree_substitute(v_v_3240_, v_assignment_3239_);
lean_inc_ref(v_ctx_x3f_3226_);
lean_inc(v___y_3235_);
lean_inc_ref(v___y_3234_);
lean_inc(v___y_3233_);
lean_inc_ref(v___y_3232_);
lean_inc(v___y_3231_);
lean_inc_ref(v___y_3230_);
v___x_3251_ = lean_apply_7(v_ctx_x3f_3226_, v___y_3230_, v___y_3231_, v___y_3232_, v___y_3233_, v___y_3234_, v___y_3235_, lean_box(0));
if (lean_ptr_tag(v___x_3251_) == 0)
{
lean_object* v_a_3252_; 
v_a_3252_ = lean_ctor_get(v___x_3251_, 0);
lean_inc(v_a_3252_);
lean_dec_ref_known(v___x_3251_, 1);
if (!lean_is_scalar(v_a_3252_))
{
lean_object* v_val_3253_; lean_object* v___x_3254_; 
v_val_3253_ = lean_ctor_get(v_a_3252_, 0);
lean_inc(v_val_3253_);
lean_dec_ref_known(v_a_3252_, 1);
v___x_3254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3254_, 0, v_val_3253_);
lean_ctor_set(v___x_3254_, 1, v_tree_3250_);
v_a_3244_ = v___x_3254_;
goto v___jp_3243_;
}
else
{
v_a_3244_ = v_tree_3250_;
goto v___jp_3243_;
}
}
else
{
lean_object* v_a_3255_; uint8_t v_tag_3256_; 
lean_dec_ref(v_tree_3250_);
lean_dec_ref(v_bs_x27_3242_);
lean_dec_ref(v_ctx_x3f_3226_);
v_a_3255_ = lean_ctor_get(v___x_3251_, 0);
lean_inc(v_a_3255_);
lean_dec_ref_known(v___x_3251_, 1);
v_tag_3256_ = 1;
struct lean_results_1 _res = {v_a_3255_, v_tag_3256_};
return _res;
}
v___jp_3243_:
{
size_t v___x_3245_; size_t v___x_3246_; lean_object* v___x_3247_; 
v___x_3245_ = ((size_t)1ULL);
v___x_3246_ = lean_usize_add(v_i_3228_, v___x_3245_);
v___x_3247_ = lean_array_uset(v_bs_x27_3242_, v_i_3228_, v_a_3244_);
v_i_3228_ = v___x_3246_;
v_bs_3229_ = v___x_3247_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__9___boxed(lean_object* v___x_3257_, lean_object* v_ctx_x3f_3258_, lean_object* v_sz_3259_, lean_object* v_i_3260_, lean_object* v_bs_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_){
_start:
{
size_t v_sz_boxed_3269_; size_t v_i_boxed_3270_; lean_object* v_res_3271_; 
v_sz_boxed_3269_ = lean_unbox_usize(v_sz_3259_);
lean_dec(v_sz_3259_);
v_i_boxed_3270_ = lean_unbox_usize(v_i_3260_);
lean_dec(v_i_3260_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__9(v___x_3257_, v_ctx_x3f_3258_, v_sz_boxed_3269_, v_i_boxed_3270_, v_bs_3261_, v___y_3262_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_);
v_res_3271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3271_, 0, _res.v0);
}
lean_dec(v___y_3267_);
lean_dec_ref(v___y_3266_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3264_);
lean_dec(v___y_3263_);
lean_dec_ref(v___y_3262_);
lean_dec_ref(v___x_3257_);
return v_res_3271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8(lean_object* v___x_3272_, lean_object* v_ctx_x3f_3273_, lean_object* v_x_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_){
_start:
{
if (lean_ptr_tag(v_x_3274_) == 0)
{
lean_object* v_cs_3282_; lean_object* v___x_3284_; uint8_t v_isShared_3285_; uint8_t v_isSharedCheck_3295_; 
v_cs_3282_ = lean_ctor_get(v_x_3274_, 0);
v_isSharedCheck_3295_ = !lean_is_exclusive(v_x_3274_);
if (v_isSharedCheck_3295_ == 0)
{
v___x_3284_ = v_x_3274_;
v_isShared_3285_ = v_isSharedCheck_3295_;
goto v_resetjp_3283_;
}
else
{
lean_inc(v_cs_3282_);
lean_dec(v_x_3274_);
v___x_3284_ = lean_box(0);
v_isShared_3285_ = v_isSharedCheck_3295_;
goto v_resetjp_3283_;
}
v_resetjp_3283_:
{
size_t v_sz_3286_; size_t v___x_3287_; lean_object* v___y_3288_; uint8_t v___y_3289_; 
v_sz_3286_ = lean_array_size(v_cs_3282_);
v___x_3287_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8_spec__9(v___x_3272_, v_ctx_x3f_3273_, v_sz_3286_, v___x_3287_, v_cs_3282_, v___y_3275_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___y_3280_);
v___y_3288_ = _res.v0;
v___y_3289_ = _res.v1;
}
if (v___y_3289_ == 0)
{
lean_object* v___x_3291_; 
if (v_isShared_3285_ == 0)
{
lean_ctor_set(v___x_3284_, 0, v___y_3288_);
v___x_3291_ = v___x_3284_;
goto v_reusejp_3290_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v___y_3288_);
v___x_3291_ = v_reuseFailAlloc_3293_;
goto v_reusejp_3290_;
}
v_reusejp_3290_:
{
uint8_t v_tag_3292_; 
v_tag_3292_ = 0;
struct lean_results_1 _res = {v___x_3291_, v_tag_3292_};
return _res;
}
}
else
{
uint8_t v_tag_3294_; 
lean_del_object(v___x_3284_);
v_tag_3294_ = 1;
struct lean_results_1 _res = {v___y_3288_, v_tag_3294_};
return _res;
}
}
}
else
{
lean_object* v_vs_3296_; lean_object* v___x_3298_; uint8_t v_isShared_3299_; uint8_t v_isSharedCheck_3309_; 
v_vs_3296_ = lean_ctor_get(v_x_3274_, 0);
v_isSharedCheck_3309_ = !lean_is_exclusive(v_x_3274_);
if (v_isSharedCheck_3309_ == 0)
{
v___x_3298_ = v_x_3274_;
v_isShared_3299_ = v_isSharedCheck_3309_;
goto v_resetjp_3297_;
}
else
{
lean_inc(v_vs_3296_);
lean_dec(v_x_3274_);
v___x_3298_ = lean_box(0);
v_isShared_3299_ = v_isSharedCheck_3309_;
goto v_resetjp_3297_;
}
v_resetjp_3297_:
{
size_t v_sz_3300_; size_t v___x_3301_; lean_object* v___y_3302_; uint8_t v___y_3303_; 
v_sz_3300_ = lean_array_size(v_vs_3296_);
v___x_3301_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__9(v___x_3272_, v_ctx_x3f_3273_, v_sz_3300_, v___x_3301_, v_vs_3296_, v___y_3275_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___y_3280_);
v___y_3302_ = _res.v0;
v___y_3303_ = _res.v1;
}
if (v___y_3303_ == 0)
{
lean_object* v___x_3305_; 
if (v_isShared_3299_ == 0)
{
lean_ctor_set(v___x_3298_, 0, v___y_3302_);
v___x_3305_ = v___x_3298_;
goto v_reusejp_3304_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v___y_3302_);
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
else
{
uint8_t v_tag_3308_; 
lean_del_object(v___x_3298_);
v_tag_3308_ = 1;
struct lean_results_1 _res = {v___y_3302_, v_tag_3308_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8_spec__9(lean_object* v___x_3310_, lean_object* v_ctx_x3f_3311_, size_t v_sz_3312_, size_t v_i_3313_, lean_object* v_bs_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_){
_start:
{
uint8_t v___x_3322_; 
v___x_3322_ = lean_usize_dec_lt(v_i_3313_, v_sz_3312_);
if (v___x_3322_ == 0)
{
uint8_t v_tag_3323_; 
lean_dec_ref(v_ctx_x3f_3311_);
v_tag_3323_ = 0;
struct lean_results_1 _res = {v_bs_3314_, v_tag_3323_};
return _res;
}
else
{
lean_object* v_v_3324_; lean_object* v___x_3325_; lean_object* v_bs_x27_3326_; lean_object* v___y_3327_; uint8_t v___y_3328_; 
v_v_3324_ = lean_array_uget(v_bs_3314_, v_i_3313_);
v___x_3325_ = lean_unsigned_to_nat(0u);
v_bs_x27_3326_ = lean_array_uset(v_bs_3314_, v_i_3313_, v___x_3325_);
lean_inc_ref(v_ctx_x3f_3311_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8(v___x_3310_, v_ctx_x3f_3311_, v_v_3324_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
v___y_3327_ = _res.v0;
v___y_3328_ = _res.v1;
}
if (v___y_3328_ == 0)
{
size_t v___x_3329_; size_t v___x_3330_; lean_object* v___x_3331_; 
v___x_3329_ = ((size_t)1ULL);
v___x_3330_ = lean_usize_add(v_i_3313_, v___x_3329_);
v___x_3331_ = lean_array_uset(v_bs_x27_3326_, v_i_3313_, v___y_3327_);
v_i_3313_ = v___x_3330_;
v_bs_3314_ = v___x_3331_;
goto _start;
}
else
{
uint8_t v_tag_3334_; 
lean_dec_ref(v_bs_x27_3326_);
lean_dec_ref(v_ctx_x3f_3311_);
v_tag_3334_ = 1;
struct lean_results_1 _res = {v___y_3327_, v_tag_3334_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8_spec__9___boxed(lean_object* v___x_3335_, lean_object* v_ctx_x3f_3336_, lean_object* v_sz_3337_, lean_object* v_i_3338_, lean_object* v_bs_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_){
_start:
{
size_t v_sz_boxed_3347_; size_t v_i_boxed_3348_; lean_object* v_res_3349_; 
v_sz_boxed_3347_ = lean_unbox_usize(v_sz_3337_);
lean_dec(v_sz_3337_);
v_i_boxed_3348_ = lean_unbox_usize(v_i_3338_);
lean_dec(v_i_3338_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8_spec__9(v___x_3335_, v_ctx_x3f_3336_, v_sz_boxed_3347_, v_i_boxed_3348_, v_bs_3339_, v___y_3340_, v___y_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_);
v_res_3349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3349_, 0, _res.v0);
}
lean_dec(v___y_3345_);
lean_dec_ref(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec_ref(v___y_3342_);
lean_dec(v___y_3341_);
lean_dec_ref(v___y_3340_);
lean_dec_ref(v___x_3335_);
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8___boxed(lean_object* v___x_3350_, lean_object* v_ctx_x3f_3351_, lean_object* v_x_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_, lean_object* v___y_3359_){
_start:
{
lean_object* v_res_3360_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8(v___x_3350_, v_ctx_x3f_3351_, v_x_3352_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
v_res_3360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3360_, 0, _res.v0);
}
lean_dec(v___y_3358_);
lean_dec_ref(v___y_3357_);
lean_dec(v___y_3356_);
lean_dec_ref(v___y_3355_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
lean_dec_ref(v___x_3350_);
return v_res_3360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5(lean_object* v___x_3361_, lean_object* v_ctx_x3f_3362_, lean_object* v_t_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_){
_start:
{
lean_object* v_root_3371_; lean_object* v_tail_3372_; lean_object* v_size_3373_; size_t v_shift_3374_; lean_object* v_tailOff_3375_; lean_object* v___x_3377_; uint8_t v_isShared_3378_; uint8_t v_isSharedCheck_3391_; 
v_root_3371_ = lean_ctor_get(v_t_3363_, 0);
v_tail_3372_ = lean_ctor_get(v_t_3363_, 1);
v_size_3373_ = lean_ctor_get(v_t_3363_, 2);
v_shift_3374_ = lean_ctor_get_usize(v_t_3363_, 4);
v_tailOff_3375_ = lean_ctor_get(v_t_3363_, 3);
v_isSharedCheck_3391_ = !lean_is_exclusive(v_t_3363_);
if (v_isSharedCheck_3391_ == 0)
{
v___x_3377_ = v_t_3363_;
v_isShared_3378_ = v_isSharedCheck_3391_;
goto v_resetjp_3376_;
}
else
{
lean_inc(v_tailOff_3375_);
lean_inc(v_size_3373_);
lean_inc(v_tail_3372_);
lean_inc(v_root_3371_);
lean_dec(v_t_3363_);
v___x_3377_ = lean_box(0);
v_isShared_3378_ = v_isSharedCheck_3391_;
goto v_resetjp_3376_;
}
v_resetjp_3376_:
{
lean_object* v___y_3379_; uint8_t v___y_3380_; 
lean_inc_ref(v_ctx_x3f_3362_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__8(v___x_3361_, v_ctx_x3f_3362_, v_root_3371_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
v___y_3379_ = _res.v0;
v___y_3380_ = _res.v1;
}
if (v___y_3380_ == 0)
{
size_t v_sz_3381_; size_t v___x_3382_; lean_object* v___y_3383_; uint8_t v___y_3384_; 
v_sz_3381_ = lean_array_size(v_tail_3372_);
v___x_3382_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5_spec__9(v___x_3361_, v_ctx_x3f_3362_, v_sz_3381_, v___x_3382_, v_tail_3372_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
v___y_3383_ = _res.v0;
v___y_3384_ = _res.v1;
}
if (v___y_3384_ == 0)
{
lean_object* v___x_3386_; 
if (v_isShared_3378_ == 0)
{
lean_ctor_set(v___x_3377_, 1, v___y_3383_);
lean_ctor_set(v___x_3377_, 0, v___y_3379_);
v___x_3386_ = v___x_3377_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3388_; 
v_reuseFailAlloc_3388_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_3388_, 0, v___y_3379_);
lean_ctor_set(v_reuseFailAlloc_3388_, 1, v___y_3383_);
lean_ctor_set(v_reuseFailAlloc_3388_, 2, v_size_3373_);
lean_ctor_set(v_reuseFailAlloc_3388_, 3, v_tailOff_3375_);
lean_ctor_set_usize(v_reuseFailAlloc_3388_, 4, v_shift_3374_);
v___x_3386_ = v_reuseFailAlloc_3388_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
uint8_t v_tag_3387_; 
v_tag_3387_ = 0;
struct lean_results_1 _res = {v___x_3386_, v_tag_3387_};
return _res;
}
}
else
{
uint8_t v_tag_3389_; 
lean_dec(v___y_3379_);
lean_del_object(v___x_3377_);
lean_dec(v_tailOff_3375_);
lean_dec(v_size_3373_);
v_tag_3389_ = 1;
struct lean_results_1 _res = {v___y_3383_, v_tag_3389_};
return _res;
}
}
else
{
uint8_t v_tag_3390_; 
lean_del_object(v___x_3377_);
lean_dec(v_tailOff_3375_);
lean_dec(v_size_3373_);
lean_dec_ref(v_tail_3372_);
lean_dec_ref(v_ctx_x3f_3362_);
v_tag_3390_ = 1;
struct lean_results_1 _res = {v___y_3379_, v_tag_3390_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5___boxed(lean_object* v___x_3392_, lean_object* v_ctx_x3f_3393_, lean_object* v_t_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_){
_start:
{
lean_object* v_res_3402_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5(v___x_3392_, v_ctx_x3f_3393_, v_t_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_);
v_res_3402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3402_, 0, _res.v0);
}
lean_dec(v___y_3400_);
lean_dec_ref(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
lean_dec(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___x_3392_);
return v_res_3402_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___lam__0(lean_object* v___y_3403_, lean_object* v_ctx_x3f_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v_a_3410_, lean_object* v_a_x3f_3411_){
_start:
{
lean_object* v___x_3413_; lean_object* v_infoState_3414_; lean_object* v_trees_3415_; lean_object* v___y_3416_; uint8_t v___y_3417_; 
v___x_3413_ = lean_st_ref_get(v___y_3403_);
v_infoState_3414_ = lean_ctor_get(v___x_3413_, 8);
lean_inc_ref(v_infoState_3414_);
lean_dec(v___x_3413_);
v_trees_3415_ = lean_ctor_get(v_infoState_3414_, 2);
lean_inc_ref(v_trees_3415_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__5(v_infoState_3414_, v_ctx_x3f_3404_, v_trees_3415_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3403_);
v___y_3416_ = _res.v0;
v___y_3417_ = _res.v1;
}
lean_dec_ref(v_infoState_3414_);
if (v___y_3417_ == 0)
{
lean_object* v___x_3418_; lean_object* v_infoState_3419_; lean_object* v_env_3420_; lean_object* v_nextMacroScope_3421_; lean_object* v_ngen_3422_; lean_object* v_auxDeclNGen_3423_; lean_object* v_traceState_3424_; lean_object* v_cache_3425_; lean_object* v_recordedDeps_3426_; lean_object* v_messages_3427_; lean_object* v_snapshotTasks_3428_; lean_object* v___x_3430_; uint8_t v_isShared_3431_; uint8_t v_isSharedCheck_3450_; 
v___x_3418_ = lean_st_ref_take(v___y_3403_);
v_infoState_3419_ = lean_ctor_get(v___x_3418_, 8);
v_env_3420_ = lean_ctor_get(v___x_3418_, 0);
v_nextMacroScope_3421_ = lean_ctor_get(v___x_3418_, 1);
v_ngen_3422_ = lean_ctor_get(v___x_3418_, 2);
v_auxDeclNGen_3423_ = lean_ctor_get(v___x_3418_, 3);
v_traceState_3424_ = lean_ctor_get(v___x_3418_, 4);
v_cache_3425_ = lean_ctor_get(v___x_3418_, 5);
v_recordedDeps_3426_ = lean_ctor_get(v___x_3418_, 6);
v_messages_3427_ = lean_ctor_get(v___x_3418_, 7);
v_snapshotTasks_3428_ = lean_ctor_get(v___x_3418_, 9);
v_isSharedCheck_3450_ = !lean_is_exclusive(v___x_3418_);
if (v_isSharedCheck_3450_ == 0)
{
v___x_3430_ = v___x_3418_;
v_isShared_3431_ = v_isSharedCheck_3450_;
goto v_resetjp_3429_;
}
else
{
lean_inc(v_snapshotTasks_3428_);
lean_inc(v_infoState_3419_);
lean_inc(v_messages_3427_);
lean_inc(v_recordedDeps_3426_);
lean_inc(v_cache_3425_);
lean_inc(v_traceState_3424_);
lean_inc(v_auxDeclNGen_3423_);
lean_inc(v_ngen_3422_);
lean_inc(v_nextMacroScope_3421_);
lean_inc(v_env_3420_);
lean_dec(v___x_3418_);
v___x_3430_ = lean_box(0);
v_isShared_3431_ = v_isSharedCheck_3450_;
goto v_resetjp_3429_;
}
v_resetjp_3429_:
{
uint8_t v_enabled_3432_; lean_object* v_assignment_3433_; lean_object* v_lazyAssignment_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3448_; 
v_enabled_3432_ = lean_ctor_get_uint8(v_infoState_3419_, sizeof(void*)*3);
v_assignment_3433_ = lean_ctor_get(v_infoState_3419_, 0);
v_lazyAssignment_3434_ = lean_ctor_get(v_infoState_3419_, 1);
v_isSharedCheck_3448_ = !lean_is_exclusive(v_infoState_3419_);
if (v_isSharedCheck_3448_ == 0)
{
lean_object* v_unused_3449_; 
v_unused_3449_ = lean_ctor_get(v_infoState_3419_, 2);
lean_dec(v_unused_3449_);
v___x_3436_ = v_infoState_3419_;
v_isShared_3437_ = v_isSharedCheck_3448_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_lazyAssignment_3434_);
lean_inc(v_assignment_3433_);
lean_dec(v_infoState_3419_);
v___x_3436_ = lean_box(0);
v_isShared_3437_ = v_isSharedCheck_3448_;
goto v_resetjp_3435_;
}
v_resetjp_3435_:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3441_; 
v___x_3438_ = lean_box(0);
v___x_3439_ = l_Lean_PersistentArray_append___redArg(v_a_3410_, v___y_3416_);
lean_dec(v___y_3416_);
if (v_isShared_3437_ == 0)
{
lean_ctor_set(v___x_3436_, 2, v___x_3439_);
v___x_3441_ = v___x_3436_;
goto v_reusejp_3440_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v_assignment_3433_);
lean_ctor_set(v_reuseFailAlloc_3447_, 1, v_lazyAssignment_3434_);
lean_ctor_set(v_reuseFailAlloc_3447_, 2, v___x_3439_);
lean_ctor_set_uint8(v_reuseFailAlloc_3447_, sizeof(void*)*3, v_enabled_3432_);
v___x_3441_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3440_;
}
v_reusejp_3440_:
{
lean_object* v___x_3443_; 
if (v_isShared_3431_ == 0)
{
lean_ctor_set(v___x_3430_, 8, v___x_3441_);
v___x_3443_ = v___x_3430_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3446_, 0, v_env_3420_);
lean_ctor_set(v_reuseFailAlloc_3446_, 1, v_nextMacroScope_3421_);
lean_ctor_set(v_reuseFailAlloc_3446_, 2, v_ngen_3422_);
lean_ctor_set(v_reuseFailAlloc_3446_, 3, v_auxDeclNGen_3423_);
lean_ctor_set(v_reuseFailAlloc_3446_, 4, v_traceState_3424_);
lean_ctor_set(v_reuseFailAlloc_3446_, 5, v_cache_3425_);
lean_ctor_set(v_reuseFailAlloc_3446_, 6, v_recordedDeps_3426_);
lean_ctor_set(v_reuseFailAlloc_3446_, 7, v_messages_3427_);
lean_ctor_set(v_reuseFailAlloc_3446_, 8, v___x_3441_);
lean_ctor_set(v_reuseFailAlloc_3446_, 9, v_snapshotTasks_3428_);
v___x_3443_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
lean_object* v___x_3444_; uint8_t v_tag_3445_; 
v___x_3444_ = lean_st_ref_put(v___y_3403_, v___x_3443_);
v_tag_3445_ = 0;
struct lean_results_1 _res = {v___x_3438_, v_tag_3445_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3451_; 
lean_dec_ref(v_a_3410_);
v_tag_3451_ = 1;
struct lean_results_1 _res = {v___y_3416_, v_tag_3451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v___y_3452_, lean_object* v_ctx_x3f_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v_a_3459_, lean_object* v_a_x3f_3460_, lean_object* v___y_3461_){
_start:
{
lean_object* v_res_3462_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___lam__0(v___y_3452_, v_ctx_x3f_3453_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v_a_3459_, v_a_x3f_3460_);
v_res_3462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3462_, 0, _res.v0);
}
lean_dec(v_a_x3f_3460_);
lean_dec_ref(v___y_3458_);
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3456_);
lean_dec(v___y_3455_);
lean_dec_ref(v___y_3454_);
lean_dec(v___y_3452_);
return v_res_3462_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg(lean_object* v_x_3463_, lean_object* v_ctx_x3f_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_){
_start:
{
lean_object* v___x_3472_; lean_object* v_infoState_3473_; uint8_t v_enabled_3474_; 
v___x_3472_ = lean_st_ref_get(v___y_3470_);
v_infoState_3473_ = lean_ctor_get(v___x_3472_, 8);
lean_inc_ref(v_infoState_3473_);
lean_dec(v___x_3472_);
v_enabled_3474_ = lean_ctor_get_uint8(v_infoState_3473_, sizeof(void*)*3);
lean_dec_ref(v_infoState_3473_);
if (v_enabled_3474_ == 0)
{
lean_object* v___x_3475_; 
lean_dec_ref(v_ctx_x3f_3464_);
lean_inc(v___y_3470_);
lean_inc_ref(v___y_3469_);
lean_inc(v___y_3468_);
lean_inc_ref(v___y_3467_);
lean_inc(v___y_3466_);
lean_inc_ref(v___y_3465_);
v___x_3475_ = lean_apply_7(v_x_3463_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3475_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3475_);
lean_dec_ref(v___x_3475_);
return _res;
}
else
{
lean_object* v___y_3476_; uint8_t v___y_3477_; lean_object* v_r_3478_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___redArg(v___y_3470_);
v___y_3476_ = _res.v0;
v___y_3477_ = _res.v1;
}
lean_inc(v___y_3470_);
lean_inc_ref(v___y_3469_);
lean_inc(v___y_3468_);
lean_inc_ref(v___y_3467_);
lean_inc(v___y_3466_);
lean_inc_ref(v___y_3465_);
v_r_3478_ = lean_apply_7(v_x_3463_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, lean_box(0));
if (lean_ptr_tag(v_r_3478_) == 0)
{
lean_object* v_a_3479_; lean_object* v___x_3481_; uint8_t v_isShared_3482_; uint8_t v_isSharedCheck_3490_; 
v_a_3479_ = lean_ctor_get(v_r_3478_, 0);
v_isSharedCheck_3490_ = !lean_is_exclusive(v_r_3478_);
if (v_isSharedCheck_3490_ == 0)
{
v___x_3481_ = v_r_3478_;
v_isShared_3482_ = v_isSharedCheck_3490_;
goto v_resetjp_3480_;
}
else
{
lean_inc(v_a_3479_);
lean_dec(v_r_3478_);
v___x_3481_ = lean_box(0);
v_isShared_3482_ = v_isSharedCheck_3490_;
goto v_resetjp_3480_;
}
v_resetjp_3480_:
{
lean_object* v___x_3484_; 
lean_inc(v_a_3479_);
if (v_isShared_3482_ == 0)
{
lean_ctor_set_tag(v___x_3481_, 1);
v___x_3484_ = v___x_3481_;
goto v_reusejp_3483_;
}
else
{
lean_object* v_reuseFailAlloc_3489_; 
v_reuseFailAlloc_3489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3489_, 0, v_a_3479_);
v___x_3484_ = v_reuseFailAlloc_3489_;
goto v_reusejp_3483_;
}
v_reusejp_3483_:
{
lean_object* v___y_3485_; uint8_t v___y_3486_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___lam__0(v___y_3470_, v_ctx_x3f_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3476_, v___x_3484_);
v___y_3485_ = _res.v0;
v___y_3486_ = _res.v1;
}
lean_dec_ref(v___x_3484_);
if (v___y_3486_ == 0)
{
uint8_t v_tag_3487_; 
lean_dec(v___y_3485_);
v_tag_3487_ = 0;
struct lean_results_1 _res = {v_a_3479_, v_tag_3487_};
return _res;
}
else
{
uint8_t v_tag_3488_; 
lean_dec(v_a_3479_);
v_tag_3488_ = 1;
struct lean_results_1 _res = {v___y_3485_, v_tag_3488_};
return _res;
}
}
}
}
else
{
lean_object* v_a_3491_; lean_object* v___x_3492_; lean_object* v___y_3493_; uint8_t v___y_3494_; 
v_a_3491_ = lean_ctor_get(v_r_3478_, 0);
lean_inc(v_a_3491_);
lean_dec_ref_known(v_r_3478_, 1);
v___x_3492_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___lam__0(v___y_3470_, v_ctx_x3f_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3476_, v___x_3492_);
v___y_3493_ = _res.v0;
v___y_3494_ = _res.v1;
}
if (v___y_3494_ == 0)
{
uint8_t v_tag_3495_; 
lean_dec(v___y_3493_);
v_tag_3495_ = 1;
struct lean_results_1 _res = {v_a_3491_, v_tag_3495_};
return _res;
}
else
{
uint8_t v_tag_3496_; 
lean_dec(v_a_3491_);
v_tag_3496_ = 1;
struct lean_results_1 _res = {v___y_3493_, v_tag_3496_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg___boxed(lean_object* v_x_3497_, lean_object* v_ctx_x3f_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_){
_start:
{
lean_object* v_res_3506_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg(v_x_3497_, v_ctx_x3f_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_);
v_res_3506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3506_, 0, _res.v0);
}
lean_dec(v___y_3504_);
lean_dec_ref(v___y_3503_);
lean_dec(v___y_3502_);
lean_dec_ref(v___y_3501_);
lean_dec(v___y_3500_);
lean_dec_ref(v___y_3499_);
return v_res_3506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___redArg(lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_){
_start:
{
lean_object* v___x_3511_; lean_object* v_env_3512_; lean_object* v___x_3513_; lean_object* v_toCold_3514_; lean_object* v_mctx_3515_; lean_object* v_currNamespace_3516_; lean_object* v_openDecls_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v_ngen_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; uint8_t v_tag_3524_; 
v___x_3511_ = lean_st_ref_get(v___y_3509_);
v_env_3512_ = lean_ctor_get(v___x_3511_, 0);
lean_inc_ref(v_env_3512_);
lean_dec(v___x_3511_);
v___x_3513_ = lean_st_ref_get(v___y_3507_);
v_toCold_3514_ = lean_ctor_get(v___y_3508_, 0);
v_mctx_3515_ = lean_ctor_get(v___x_3513_, 0);
lean_inc_ref(v_mctx_3515_);
lean_dec(v___x_3513_);
v_currNamespace_3516_ = lean_ctor_get(v_toCold_3514_, 4);
v_openDecls_3517_ = lean_ctor_get(v_toCold_3514_, 5);
v___x_3518_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3508_);
v___x_3519_ = lean_st_ref_get(v___y_3509_);
v_ngen_3520_ = lean_ctor_get(v___x_3519_, 2);
lean_inc_ref(v_ngen_3520_);
lean_dec(v___x_3519_);
v___x_3521_ = lean_box(0);
v___x_3522_ = l_Lean_instInhabitedFileMap_default;
lean_inc(v_openDecls_3517_);
lean_inc(v_currNamespace_3516_);
v___x_3523_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3523_, 0, v_env_3512_);
lean_ctor_set(v___x_3523_, 1, v___x_3521_);
lean_ctor_set(v___x_3523_, 2, v___x_3522_);
lean_ctor_set(v___x_3523_, 3, v_mctx_3515_);
lean_ctor_set(v___x_3523_, 4, v___x_3518_);
lean_ctor_set(v___x_3523_, 5, v_currNamespace_3516_);
lean_ctor_set(v___x_3523_, 6, v_openDecls_3517_);
lean_ctor_set(v___x_3523_, 7, v_ngen_3520_);
v_tag_3524_ = 0;
struct lean_results_1 _res = {v___x_3523_, v_tag_3524_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_){
_start:
{
lean_object* v_res_3529_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___redArg(v___y_3525_, v___y_3526_, v___y_3527_);
v_res_3529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3529_, 0, _res.v0);
}
lean_dec(v___y_3527_);
lean_dec_ref(v___y_3526_);
lean_dec(v___y_3525_);
return v_res_3529_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0(lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_){
_start:
{
lean_object* v___y_3537_; uint8_t v___y_3538_; lean_object* v_toCold_3539_; lean_object* v_fileMap_3540_; lean_object* v_env_3541_; lean_object* v_mctx_3542_; lean_object* v_options_3543_; lean_object* v_currNamespace_3544_; lean_object* v_openDecls_3545_; lean_object* v_ngen_3546_; lean_object* v___x_3548_; uint8_t v_isShared_3549_; uint8_t v_isSharedCheck_3555_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___redArg(v___y_3533_, v___y_3534_, v___y_3535_);
v___y_3537_ = _res.v0;
v___y_3538_ = _res.v1;
}
v_toCold_3539_ = lean_ctor_get(v___y_3534_, 0);
v_fileMap_3540_ = lean_ctor_get(v_toCold_3539_, 1);
v_env_3541_ = lean_ctor_get(v___y_3537_, 0);
v_mctx_3542_ = lean_ctor_get(v___y_3537_, 3);
v_options_3543_ = lean_ctor_get(v___y_3537_, 4);
v_currNamespace_3544_ = lean_ctor_get(v___y_3537_, 5);
v_openDecls_3545_ = lean_ctor_get(v___y_3537_, 6);
v_ngen_3546_ = lean_ctor_get(v___y_3537_, 7);
v_isSharedCheck_3555_ = !lean_is_exclusive(v___y_3537_);
if (v_isSharedCheck_3555_ == 0)
{
lean_object* v_unused_3556_; lean_object* v_unused_3557_; 
v_unused_3556_ = lean_ctor_get(v___y_3537_, 2);
lean_dec(v_unused_3556_);
v_unused_3557_ = lean_ctor_get(v___y_3537_, 1);
lean_dec(v_unused_3557_);
v___x_3548_ = v___y_3537_;
v_isShared_3549_ = v_isSharedCheck_3555_;
goto v_resetjp_3547_;
}
else
{
lean_inc(v_ngen_3546_);
lean_inc(v_openDecls_3545_);
lean_inc(v_currNamespace_3544_);
lean_inc(v_options_3543_);
lean_inc(v_mctx_3542_);
lean_inc(v_env_3541_);
lean_dec(v___y_3537_);
v___x_3548_ = lean_box(0);
v_isShared_3549_ = v_isSharedCheck_3555_;
goto v_resetjp_3547_;
}
v_resetjp_3547_:
{
lean_object* v___x_3550_; lean_object* v___x_3552_; 
v___x_3550_ = lean_box(0);
lean_inc_ref(v_fileMap_3540_);
if (v_isShared_3549_ == 0)
{
lean_ctor_set(v___x_3548_, 2, v_fileMap_3540_);
lean_ctor_set(v___x_3548_, 1, v___x_3550_);
v___x_3552_ = v___x_3548_;
goto v_reusejp_3551_;
}
else
{
lean_object* v_reuseFailAlloc_3554_; 
v_reuseFailAlloc_3554_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3554_, 0, v_env_3541_);
lean_ctor_set(v_reuseFailAlloc_3554_, 1, v___x_3550_);
lean_ctor_set(v_reuseFailAlloc_3554_, 2, v_fileMap_3540_);
lean_ctor_set(v_reuseFailAlloc_3554_, 3, v_mctx_3542_);
lean_ctor_set(v_reuseFailAlloc_3554_, 4, v_options_3543_);
lean_ctor_set(v_reuseFailAlloc_3554_, 5, v_currNamespace_3544_);
lean_ctor_set(v_reuseFailAlloc_3554_, 6, v_openDecls_3545_);
lean_ctor_set(v_reuseFailAlloc_3554_, 7, v_ngen_3546_);
v___x_3552_ = v_reuseFailAlloc_3554_;
goto v_reusejp_3551_;
}
v_reusejp_3551_:
{
uint8_t v_tag_3553_; 
v_tag_3553_ = 0;
struct lean_results_1 _res = {v___x_3552_, v_tag_3553_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0___boxed(lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_){
_start:
{
lean_object* v_res_3565_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0(v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
v_res_3565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3565_, 0, _res.v0);
}
lean_dec(v___y_3563_);
lean_dec_ref(v___y_3562_);
lean_dec(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec(v___y_3559_);
lean_dec_ref(v___y_3558_);
return v_res_3565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___lam__0(lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_){
_start:
{
lean_object* v___y_3573_; uint8_t v___y_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; uint8_t v_tag_3577_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0(v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_, v___y_3570_, v___y_3571_);
v___y_3573_ = _res.v0;
v___y_3574_ = _res.v1;
}
v___x_3575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3575_, 0, v___y_3573_);
v___x_3576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3576_, 0, v___x_3575_);
v_tag_3577_ = 0;
struct lean_results_1 _res = {v___x_3576_, v_tag_3577_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___lam__0___boxed(lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_){
_start:
{
lean_object* v_res_3585_; 
{
struct lean_results_1 _res = l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___lam__0(v___y_3578_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_, v___y_3583_);
v_res_3585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3585_, 0, _res.v0);
}
lean_dec(v___y_3583_);
lean_dec_ref(v___y_3582_);
lean_dec(v___y_3581_);
lean_dec_ref(v___y_3580_);
lean_dec(v___y_3579_);
lean_dec_ref(v___y_3578_);
return v_res_3585_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg(lean_object* v_x_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_){
_start:
{
lean_object* v___f_3595_; 
v___f_3595_ = ((lean_object*)(l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___closed__0));
return l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg(v_x_3587_, v___f_3595_, v___y_3588_, v___y_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg___boxed(lean_object* v_x_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_){
_start:
{
lean_object* v_res_3606_; 
{
struct lean_results_1 _res = l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg(v_x_3598_, v___y_3599_, v___y_3600_, v___y_3601_, v___y_3602_, v___y_3603_, v___y_3604_);
v_res_3606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3606_, 0, _res.v0);
}
lean_dec(v___y_3604_);
lean_dec_ref(v___y_3603_);
lean_dec(v___y_3602_);
lean_dec_ref(v___y_3601_);
lean_dec(v___y_3600_);
lean_dec_ref(v___y_3599_);
return v_res_3606_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0(lean_object* v_00_u03b1_3607_, lean_object* v_x_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_){
_start:
{
return l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___redArg(v_x_3608_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_, v___y_3614_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___boxed(lean_object* v_00_u03b1_3618_, lean_object* v_x_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_){
_start:
{
lean_object* v_res_3627_; 
{
struct lean_results_1 _res = l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0(v_00_u03b1_3618_, v_x_3619_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_);
v_res_3627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3627_, 0, _res.v0);
}
lean_dec(v___y_3625_);
lean_dec_ref(v___y_3624_);
lean_dec(v___y_3623_);
lean_dec_ref(v___y_3622_);
lean_dec(v___y_3621_);
lean_dec_ref(v___y_3620_);
return v_res_3627_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_3628_; lean_object* v___x_3629_; 
v___x_3628_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_3629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3629_, 0, v___x_3628_);
return v___x_3629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg(){
_start:
{
lean_object* v___x_3631_; 
v___x_3631_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg___closed__0);
return v___x_3631_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg___boxed(lean_object* v___dummy_3632_){
_start:
{
lean_object* v_res_3633_; 
v_res_3633_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg();
return v_res_3633_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__3(void){
_start:
{
lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3645_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_3646_ = lean_box(1);
v___x_3647_ = lean_box(0);
v___x_3648_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3648_, 0, v___x_3647_);
lean_ctor_set(v___x_3648_, 1, v___x_3646_);
lean_ctor_set(v___x_3648_, 2, v___x_3647_);
lean_ctor_set(v___x_3648_, 3, v___x_3647_);
lean_ctor_set(v___x_3648_, 4, v___x_3647_);
lean_ctor_set(v___x_3648_, 5, v___x_3646_);
lean_ctor_set(v___x_3648_, 6, v___x_3647_);
lean_ctor_set(v___x_3648_, 7, v___x_3646_);
lean_ctor_set(v___x_3648_, 8, v___x_3645_);
return v___x_3648_;
}
}
static uint64_t _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__5(void){
_start:
{
lean_object* v___x_3655_; uint64_t v___x_3656_; 
v___x_3655_ = ((lean_object*)(l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__4));
v___x_3656_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3655_);
return v___x_3656_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__6(void){
_start:
{
uint64_t v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; 
v___x_3657_ = lean_uint64_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__5, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__5_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__5);
v___x_3658_ = ((lean_object*)(l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__4));
v___x_3659_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3659_, 0, v___x_3658_);
lean_ctor_set_uint64(v___x_3659_, sizeof(void*)*1, v___x_3657_);
return v___x_3659_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__7(void){
_start:
{
uint8_t v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; uint8_t v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; 
v___x_3660_ = 1;
v___x_3661_ = lean_unsigned_to_nat(0u);
v___x_3662_ = lean_box(0);
v___x_3663_ = ((lean_object*)(l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__1));
v___x_3664_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__1);
v___x_3665_ = lean_box(1);
v___x_3666_ = 0;
v___x_3667_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__6, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__6_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__6);
v___x_3668_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3668_, 0, v___x_3667_);
lean_ctor_set(v___x_3668_, 1, v___x_3665_);
lean_ctor_set(v___x_3668_, 2, v___x_3664_);
lean_ctor_set(v___x_3668_, 3, v___x_3663_);
lean_ctor_set(v___x_3668_, 4, v___x_3662_);
lean_ctor_set(v___x_3668_, 5, v___x_3661_);
lean_ctor_set(v___x_3668_, 6, v___x_3662_);
lean_ctor_set_uint8(v___x_3668_, sizeof(void*)*7, v___x_3666_);
lean_ctor_set_uint8(v___x_3668_, sizeof(void*)*7 + 1, v___x_3666_);
lean_ctor_set_uint8(v___x_3668_, sizeof(void*)*7 + 2, v___x_3666_);
lean_ctor_set_uint8(v___x_3668_, sizeof(void*)*7 + 3, v___x_3660_);
return v___x_3668_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__8(void){
_start:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3669_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0);
v___x_3670_ = lean_unsigned_to_nat(0u);
v___x_3671_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3671_, 0, v___x_3670_);
lean_ctor_set(v___x_3671_, 1, v___x_3670_);
lean_ctor_set(v___x_3671_, 2, v___x_3670_);
lean_ctor_set(v___x_3671_, 3, v___x_3670_);
lean_ctor_set(v___x_3671_, 4, v___x_3669_);
lean_ctor_set(v___x_3671_, 5, v___x_3669_);
lean_ctor_set(v___x_3671_, 6, v___x_3669_);
lean_ctor_set(v___x_3671_, 7, v___x_3669_);
lean_ctor_set(v___x_3671_, 8, v___x_3669_);
lean_ctor_set(v___x_3671_, 9, v___x_3669_);
lean_ctor_set(v___x_3671_, 10, v___x_3669_);
return v___x_3671_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9(void){
_start:
{
lean_object* v___x_3672_; 
v___x_3672_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3___redArg();
return v___x_3672_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__10(void){
_start:
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
v___x_3673_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0);
v___x_3674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3674_, 0, v___x_3673_);
lean_ctor_set(v___x_3674_, 1, v___x_3673_);
return v___x_3674_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__11(void){
_start:
{
lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; 
v___x_3675_ = lean_unsigned_to_nat(0u);
v___x_3676_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0);
v___x_3677_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3677_, 0, v___x_3676_);
lean_ctor_set(v___x_3677_, 1, v___x_3676_);
lean_ctor_set(v___x_3677_, 2, v___x_3675_);
return v___x_3677_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__12(void){
_start:
{
lean_object* v___x_3678_; lean_object* v___x_3679_; 
v___x_3678_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0);
v___x_3679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3679_, 0, v___x_3678_);
lean_ctor_set(v___x_3679_, 1, v___x_3678_);
return v___x_3679_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__13(void){
_start:
{
lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; 
v___x_3680_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ConfigEval_runConfigElab_spec__2___closed__0);
v___x_3681_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__12, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__12_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__12);
v___x_3682_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__11, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__11_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__11);
v___x_3683_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__10, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__10_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__10);
v___x_3684_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0);
v___x_3685_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9);
v___x_3686_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3686_, 0, v___x_3685_);
lean_ctor_set(v___x_3686_, 1, v___x_3684_);
lean_ctor_set(v___x_3686_, 2, v___x_3683_);
lean_ctor_set(v___x_3686_, 3, v___x_3684_);
lean_ctor_set(v___x_3686_, 4, v___x_3684_);
lean_ctor_set(v___x_3686_, 5, v___x_3684_);
lean_ctor_set(v___x_3686_, 6, v___x_3682_);
lean_ctor_set(v___x_3686_, 7, v___x_3681_);
lean_ctor_set(v___x_3686_, 8, v___x_3680_);
return v___x_3686_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__14(void){
_start:
{
lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3687_ = lean_obj_once(&l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0, &l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0_once, _init_l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo___closed__0);
v___x_3688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3688_, 0, v___x_3687_);
lean_ctor_set(v___x_3688_, 1, v___x_3687_);
lean_ctor_set(v___x_3688_, 2, v___x_3687_);
lean_ctor_set(v___x_3688_, 3, v___x_3687_);
lean_ctor_set(v___x_3688_, 4, v___x_3687_);
return v___x_3688_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__15(void){
_start:
{
lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; 
v___x_3689_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__14, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__14_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__14);
v___x_3690_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_ConfigEval_ConfigItem_addConstInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4);
v___x_3691_ = lean_box(1);
v___x_3692_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__13, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__13_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__13);
v___x_3693_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__8, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__8_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__8);
v___x_3694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3694_, 0, v___x_3693_);
lean_ctor_set(v___x_3694_, 1, v___x_3692_);
lean_ctor_set(v___x_3694_, 2, v___x_3691_);
lean_ctor_set(v___x_3694_, 3, v___x_3690_);
lean_ctor_set(v___x_3694_, 4, v___x_3689_);
return v___x_3694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_runConfigElab___redArg(lean_object* v_mx_3695_, lean_object* v_a_3696_, lean_object* v_a_3697_){
_start:
{
lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___y_3705_; uint8_t v___y_3706_; 
v___x_3699_ = lean_alloc_closure((void*)(l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0___boxed), 9, 2);
lean_closure_set(v___x_3699_, 0, lean_box(0));
lean_closure_set(v___x_3699_, 1, v_mx_3695_);
v___x_3700_ = ((lean_object*)(l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__2));
v___x_3701_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__3, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__3_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__3);
v___x_3702_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__7, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__7_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__7);
v___x_3703_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__15, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__15_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__15);
v___x_3704_ = lean_st_mk_ref(v___x_3703_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_run___redArg(v___x_3699_, v___x_3700_, v___x_3701_, v___x_3702_, v___x_3704_, v_a_3696_, v_a_3697_);
v___y_3705_ = _res.v0;
v___y_3706_ = _res.v1;
}
if (v___y_3706_ == 0)
{
lean_object* v_fst_3707_; lean_object* v___x_3708_; uint8_t v_tag_3709_; 
v_fst_3707_ = lean_ctor_get(v___y_3705_, 0);
lean_inc(v_fst_3707_);
lean_dec(v___y_3705_);
v___x_3708_ = lean_st_ref_get(v___x_3704_);
lean_dec(v___x_3704_);
lean_dec(v___x_3708_);
v_tag_3709_ = 0;
struct lean_results_1 _res = {v_fst_3707_, v_tag_3709_};
return _res;
}
else
{
uint8_t v_tag_3710_; 
lean_dec(v___x_3704_);
v_tag_3710_ = 1;
struct lean_results_1 _res = {v___y_3705_, v_tag_3710_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_runConfigElab___redArg___boxed(lean_object* v_mx_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_){
_start:
{
lean_object* v_res_3715_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_runConfigElab___redArg(v_mx_3711_, v_a_3712_, v_a_3713_);
v_res_3715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3715_, 0, _res.v0);
}
lean_dec(v_a_3713_);
lean_dec_ref(v_a_3712_);
return v_res_3715_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_runConfigElab(lean_object* v_00_u03b1_3716_, lean_object* v_mx_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_){
_start:
{
return l_Lean_Elab_ConfigEval_runConfigElab___redArg(v_mx_3717_, v_a_3718_, v_a_3719_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_runConfigElab___boxed(lean_object* v_00_u03b1_3723_, lean_object* v_mx_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_){
_start:
{
lean_object* v_res_3728_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_runConfigElab(v_00_u03b1_3723_, v_mx_3724_, v_a_3725_, v_a_3726_);
v_res_3728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3728_, 0, _res.v0);
}
lean_dec(v_a_3726_);
lean_dec_ref(v_a_3725_);
return v_res_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1_spec__3(lean_object* v_00_u03b2_3729_){
_start:
{
lean_object* v___x_3730_; 
v___x_3730_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9);
return v___x_3730_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1___redArg(){
_start:
{
lean_object* v___x_3732_; 
v___x_3732_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9);
return v___x_3732_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1___redArg___boxed(lean_object* v___dummy_3733_){
_start:
{
lean_object* v_res_3734_; 
v_res_3734_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1___redArg();
return v_res_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ConfigEval_runConfigElab_spec__1(lean_object* v_00_u03b2_3735_){
_start:
{
lean_object* v___x_3736_; 
v___x_3736_ = lean_obj_once(&l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9, &l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9_once, _init_l_Lean_Elab_ConfigEval_runConfigElab___redArg___closed__9);
return v___x_3736_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2(lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_){
_start:
{
return l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___redArg(v___y_3740_, v___y_3741_, v___y_3742_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2___boxed(lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_){
_start:
{
lean_object* v_res_3753_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__0_spec__2(v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_);
v_res_3753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3753_, 0, _res.v0);
}
lean_dec(v___y_3751_);
lean_dec_ref(v___y_3750_);
lean_dec(v___y_3749_);
lean_dec_ref(v___y_3748_);
lean_dec(v___y_3747_);
lean_dec_ref(v___y_3746_);
return v_res_3753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4(lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___redArg(v___y_3759_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4___boxed(lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_){
_start:
{
lean_object* v_res_3770_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1_spec__4(v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_, v___y_3767_, v___y_3768_);
v_res_3770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3770_, 0, _res.v0);
}
lean_dec(v___y_3768_);
lean_dec_ref(v___y_3767_);
lean_dec(v___y_3766_);
lean_dec_ref(v___y_3765_);
lean_dec(v___y_3764_);
lean_dec_ref(v___y_3763_);
return v_res_3770_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1(lean_object* v_00_u03b1_3771_, lean_object* v_x_3772_, lean_object* v_ctx_x3f_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_){
_start:
{
return l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___redArg(v_x_3772_, v_ctx_x3f_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3783_, lean_object* v_x_3784_, lean_object* v_ctx_x3f_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_, lean_object* v___y_3792_){
_start:
{
lean_object* v_res_3793_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_ConfigEval_runConfigElab_spec__0_spec__1(v_00_u03b1_3783_, v_x_3784_, v_ctx_x3f_3785_, v___y_3786_, v___y_3787_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v_res_3793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3793_, 0, _res.v0);
}
lean_dec(v___y_3791_);
lean_dec_ref(v___y_3790_);
lean_dec(v___y_3789_);
lean_dec_ref(v___y_3788_);
lean_dec(v___y_3787_);
lean_dec_ref(v___y_3786_);
return v_res_3793_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg___lam__0(lean_object* v_eval_3794_, uint8_t v_logExceptions_3795_, lean_object* v_onErr_3796_, lean_object* v_init_3797_, lean_object* v_cfg_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_){
_start:
{
return l_Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0___redArg(v_eval_3794_, v_logExceptions_3795_, v_onErr_3796_, v_init_3797_, v_cfg_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg___lam__0___boxed(lean_object* v_eval_3808_, lean_object* v_logExceptions_3809_, lean_object* v_onErr_3810_, lean_object* v_init_3811_, lean_object* v_cfg_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_){
_start:
{
uint8_t v_logExceptions_boxed_3820_; lean_object* v_res_3821_; 
v_logExceptions_boxed_3820_ = lean_unbox(v_logExceptions_3809_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg___lam__0(v_eval_3808_, v_logExceptions_boxed_3820_, v_onErr_3810_, v_init_3811_, v_cfg_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_);
v_res_3821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3821_, 0, _res.v0);
}
lean_dec(v___y_3818_);
lean_dec_ref(v___y_3817_);
lean_dec(v___y_3816_);
lean_dec_ref(v___y_3815_);
lean_dec(v___y_3814_);
lean_dec_ref(v___y_3813_);
return v_res_3821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(lean_object* v_eval_3822_, lean_object* v_init_3823_, lean_object* v_cfg_3824_, lean_object* v_onErr_3825_, uint8_t v_logExceptions_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_){
_start:
{
lean_object* v___x_3830_; uint8_t v___x_3831_; 
v___x_3830_ = lean_unsigned_to_nat(0u);
lean_inc(v_cfg_3824_);
v___x_3831_ = l_Lean_Syntax_matchesNull(v_cfg_3824_, v___x_3830_);
if (v___x_3831_ == 0)
{
lean_object* v___x_3832_; lean_object* v___f_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; uint8_t v___x_3836_; 
v___x_3832_ = lean_box(v_logExceptions_3826_);
lean_inc(v_cfg_3824_);
lean_inc(v_init_3823_);
v___f_3833_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg___lam__0___boxed), 12, 5);
lean_closure_set(v___f_3833_, 0, v_eval_3822_);
lean_closure_set(v___f_3833_, 1, v___x_3832_);
lean_closure_set(v___f_3833_, 2, v_onErr_3825_);
lean_closure_set(v___f_3833_, 3, v_init_3823_);
lean_closure_set(v___f_3833_, 4, v_cfg_3824_);
v___x_3834_ = l_Lean_Syntax_getNumArgs(v_cfg_3824_);
v___x_3835_ = lean_unsigned_to_nat(1u);
v___x_3836_ = lean_nat_dec_eq(v___x_3834_, v___x_3835_);
lean_dec(v___x_3834_);
if (v___x_3836_ == 0)
{
lean_dec(v_cfg_3824_);
lean_dec(v_init_3823_);
return l_Lean_Elab_ConfigEval_runConfigElab___redArg(v___f_3833_, v_a_3827_, v_a_3828_);
}
else
{
lean_object* v___x_3839_; uint8_t v___x_3840_; 
v___x_3839_ = l_Lean_Syntax_getArg(v_cfg_3824_, v___x_3830_);
lean_dec(v_cfg_3824_);
v___x_3840_ = l_Lean_Syntax_matchesNull(v___x_3839_, v___x_3830_);
if (v___x_3840_ == 0)
{
lean_dec(v_init_3823_);
return l_Lean_Elab_ConfigEval_runConfigElab___redArg(v___f_3833_, v_a_3827_, v_a_3828_);
}
else
{
uint8_t v_tag_3843_; 
lean_dec_ref(v___f_3833_);
v_tag_3843_ = 0;
struct lean_results_1 _res = {v_init_3823_, v_tag_3843_};
return _res;
}
}
}
else
{
uint8_t v_tag_3844_; 
lean_dec_ref(v_onErr_3825_);
lean_dec(v_cfg_3824_);
lean_dec_ref(v_eval_3822_);
v_tag_3844_ = 0;
struct lean_results_1 _res = {v_init_3823_, v_tag_3844_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg___boxed(lean_object* v_eval_3845_, lean_object* v_init_3846_, lean_object* v_cfg_3847_, lean_object* v_onErr_3848_, lean_object* v_logExceptions_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_, lean_object* v_a_3852_){
_start:
{
uint8_t v_logExceptions_boxed_3853_; lean_object* v_res_3854_; 
v_logExceptions_boxed_3853_ = lean_unbox(v_logExceptions_3849_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_3845_, v_init_3846_, v_cfg_3847_, v_onErr_3848_, v_logExceptions_boxed_3853_, v_a_3850_, v_a_3851_);
v_res_3854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3854_, 0, _res.v0);
}
lean_dec(v_a_3851_);
lean_dec_ref(v_a_3850_);
return v_res_3854_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27(lean_object* v_00_u03b1_3855_, lean_object* v_eval_3856_, lean_object* v_init_3857_, lean_object* v_cfg_3858_, lean_object* v_onErr_3859_, uint8_t v_logExceptions_3860_, lean_object* v_a_3861_, lean_object* v_a_3862_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_3856_, v_init_3857_, v_cfg_3858_, v_onErr_3859_, v_logExceptions_3860_, v_a_3861_, v_a_3862_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___boxed(lean_object* v_00_u03b1_3866_, lean_object* v_eval_3867_, lean_object* v_init_3868_, lean_object* v_cfg_3869_, lean_object* v_onErr_3870_, lean_object* v_logExceptions_3871_, lean_object* v_a_3872_, lean_object* v_a_3873_, lean_object* v_a_3874_){
_start:
{
uint8_t v_logExceptions_boxed_3875_; lean_object* v_res_3876_; 
v_logExceptions_boxed_3875_ = lean_unbox(v_logExceptions_3871_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27(v_00_u03b1_3866_, v_eval_3867_, v_init_3868_, v_cfg_3869_, v_onErr_3870_, v_logExceptions_boxed_3875_, v_a_3872_, v_a_3873_);
v_res_3876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3876_, 0, _res.v0);
}
lean_dec(v_a_3873_);
lean_dec_ref(v_a_3872_);
return v_res_3876_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg___lam__0(lean_object* v_eval_3877_, uint8_t v_logExceptions_3878_, lean_object* v_onErr_3879_, lean_object* v_init_3880_, lean_object* v_cfgs_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_){
_start:
{
return l_Lean_Elab_ConfigEval_foldConfigsM___at___00Lean_Elab_ConfigEval_foldConfigM___at___00Lean_Elab_ConfigEval_EvalConfigItem_setConfig_spec__0_spec__1___redArg(v_eval_3877_, v_logExceptions_3878_, v_onErr_3879_, v_init_3880_, v_cfgs_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg___lam__0___boxed(lean_object* v_eval_3891_, lean_object* v_logExceptions_3892_, lean_object* v_onErr_3893_, lean_object* v_init_3894_, lean_object* v_cfgs_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_){
_start:
{
uint8_t v_logExceptions_boxed_3903_; lean_object* v_res_3904_; 
v_logExceptions_boxed_3903_ = lean_unbox(v_logExceptions_3892_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg___lam__0(v_eval_3891_, v_logExceptions_boxed_3903_, v_onErr_3893_, v_init_3894_, v_cfgs_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_);
v_res_3904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3904_, 0, _res.v0);
}
lean_dec(v___y_3901_);
lean_dec_ref(v___y_3900_);
lean_dec(v___y_3899_);
lean_dec_ref(v___y_3898_);
lean_dec(v___y_3897_);
lean_dec_ref(v___y_3896_);
lean_dec_ref(v_cfgs_3895_);
return v_res_3904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg(lean_object* v_eval_3905_, lean_object* v_init_3906_, lean_object* v_cfgs_3907_, lean_object* v_onErr_3908_, uint8_t v_logExceptions_3909_, lean_object* v_a_3910_, lean_object* v_a_3911_){
_start:
{
lean_object* v___x_3913_; lean_object* v___x_3914_; uint8_t v___x_3915_; 
v___x_3913_ = lean_array_get_size(v_cfgs_3907_);
v___x_3914_ = lean_unsigned_to_nat(0u);
v___x_3915_ = lean_nat_dec_eq(v___x_3913_, v___x_3914_);
if (v___x_3915_ == 0)
{
lean_object* v___x_3916_; lean_object* v___f_3917_; 
v___x_3916_ = lean_box(v_logExceptions_3909_);
v___f_3917_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg___lam__0___boxed), 12, 5);
lean_closure_set(v___f_3917_, 0, v_eval_3905_);
lean_closure_set(v___f_3917_, 1, v___x_3916_);
lean_closure_set(v___f_3917_, 2, v_onErr_3908_);
lean_closure_set(v___f_3917_, 3, v_init_3906_);
lean_closure_set(v___f_3917_, 4, v_cfgs_3907_);
return l_Lean_Elab_ConfigEval_runConfigElab___redArg(v___f_3917_, v_a_3910_, v_a_3911_);
}
else
{
uint8_t v_tag_3920_; 
lean_dec_ref(v_onErr_3908_);
lean_dec_ref(v_cfgs_3907_);
lean_dec_ref(v_eval_3905_);
v_tag_3920_ = 0;
struct lean_results_1 _res = {v_init_3906_, v_tag_3920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg___boxed(lean_object* v_eval_3921_, lean_object* v_init_3922_, lean_object* v_cfgs_3923_, lean_object* v_onErr_3924_, lean_object* v_logExceptions_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_){
_start:
{
uint8_t v_logExceptions_boxed_3929_; lean_object* v_res_3930_; 
v_logExceptions_boxed_3929_ = lean_unbox(v_logExceptions_3925_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg(v_eval_3921_, v_init_3922_, v_cfgs_3923_, v_onErr_3924_, v_logExceptions_boxed_3929_, v_a_3926_, v_a_3927_);
v_res_3930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3930_, 0, _res.v0);
}
lean_dec(v_a_3927_);
lean_dec_ref(v_a_3926_);
return v_res_3930_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27(lean_object* v_00_u03b1_3931_, lean_object* v_eval_3932_, lean_object* v_init_3933_, lean_object* v_cfgs_3934_, lean_object* v_onErr_3935_, uint8_t v_logExceptions_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___redArg(v_eval_3932_, v_init_3933_, v_cfgs_3934_, v_onErr_3935_, v_logExceptions_3936_, v_a_3937_, v_a_3938_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27___boxed(lean_object* v_00_u03b1_3942_, lean_object* v_eval_3943_, lean_object* v_init_3944_, lean_object* v_cfgs_3945_, lean_object* v_onErr_3946_, lean_object* v_logExceptions_3947_, lean_object* v_a_3948_, lean_object* v_a_3949_, lean_object* v_a_3950_){
_start:
{
uint8_t v_logExceptions_boxed_3951_; lean_object* v_res_3952_; 
v_logExceptions_boxed_3951_ = lean_unbox(v_logExceptions_3947_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs_x27(v_00_u03b1_3942_, v_eval_3943_, v_init_3944_, v_cfgs_3945_, v_onErr_3946_, v_logExceptions_boxed_3951_, v_a_3948_, v_a_3949_);
v_res_3952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3952_, 0, _res.v0);
}
lean_dec(v_a_3949_);
lean_dec_ref(v_a_3948_);
return v_res_3952_;
}
}
lean_object* runtime_initialize_Lean_Elab_ConfigEval_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_SyntheticMVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_ConfigEval_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_ConfigEval_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_ConfigEval_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_SyntheticMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ConfigEval_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_ConfigEval_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_ConfigEval_Types(uint8_t builtin);
lean_object* initialize_Lean_Elab_SyntheticMVars(uint8_t builtin);
lean_object* initialize_Lean_Elab_ConfigEval_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_ConfigEval_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_ConfigEval_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_SyntheticMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_ConfigEval_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ConfigEval_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_ConfigEval_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_ConfigEval_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
