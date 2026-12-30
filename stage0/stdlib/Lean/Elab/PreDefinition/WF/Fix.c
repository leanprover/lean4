// Lean compiler output
// Module: Lean.Elab.PreDefinition.WF.Fix
// Imports: public import Lean.Data.Array public import Lean.Elab.PreDefinition.Basic public import Lean.Elab.PreDefinition.WF.Basic public import Lean.Meta.ArgsPacker public import Lean.Meta.Match.MatcherApp.Transform public import Lean.Meta.Tactic.Cleanup public import Lean.Util.HasConstCache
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
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Meta_ArgsPacker_unpack(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getMVarsNoDelayed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalContext_isSubPrefixOf(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvar___override(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_getRecAppSyntax_x3f(lean_object*);
struct lean_results_1 l_Lean_Elab_WF_applyCleanWfTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_evalTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_reportUnsolvedGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdataExpr_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_setType___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_setGoals___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_evalTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkInitialTacticInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_withDeclName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
struct lean_results_1 l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRecAppWithSyntax(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_HasConstCache_containsUnsafe(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkMData(lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_arity(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getMotivePos(lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_numAlts(lean_object*);
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_MatcherApp_addArg_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_MatcherApp_altNumParams(lean_object*);
lean_object* l_Lean_Meta_MatcherApp_toExpr(lean_object*);
struct lean_results_1 l_Lean_Elab_ensureNoRecFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_addPPExplicitToExposeDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
extern lean_object* l_Lean_instInhabitedLocalDecl_default;
lean_object* l_Lean_LocalContext_size(lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalContext_isEmpty(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalContext_contains(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_setUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "wf"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "replaceRecApps"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(40, 215, 222, 176, 152, 52, 0, 225)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(222, 200, 98, 106, 253, 180, 239, 155)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(54, 49, 183, 192, 189, 122, 168, 8)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(68, 153, 95, 135, 30, 171, 176, 236)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "Type check every step of the well-founded definition translation"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "WF"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(24, 25, 43, 203, 194, 237, 195, 214)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(7, 7, 223, 43, 113, 218, 153, 204)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(253, 66, 61, 195, 239, 57, 103, 30)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_5 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(65, 40, 109, 48, 223, 99, 87, 96)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value_aux_5),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(255, 91, 253, 16, 215, 73, 25, 62)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_debug_definition_wf_replaceRecApps;
static const lean_array_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "unexpected empty local context"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12_spec__21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Type not preserved transforming"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\nto"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nType was"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__5;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "\nand now is"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__7;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Type error introduced when transforming"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__4_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__5 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__5_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__6 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.Match.MatcherApp.Basic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.matchMatcherApp\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected constructor"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__0;
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__1;
static const lean_ctor_object l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__2 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(235, 76, 232, 241, 91, 21, 77, 227)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "replaceRecApp: eta-expanding"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "unexpected matcher application alternative"};
static const lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__0 = (const lean_object*)&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__0_value;
static lean_once_cell_t l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__1;
static const lean_string_object l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "\nat application"};
static const lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__2 = (const lean_object*)&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__2_value;
static lean_once_cell_t l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12_spec__21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__0;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "type of functorial "};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " is"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__5;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "replaceRecApps:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "casesOn"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "PSum"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 224, 206, 173, 168, 27, 198, 53)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 115, 173, 38, 27, 113, 160, 8)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inl"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 224, 206, 173, 168, 27, 198, 53)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__3_value),LEAN_SCALAR_PTR_LITERAL(14, 217, 178, 28, 107, 212, 157, 131)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__4_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inr"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 224, 206, 173, 168, 27, 198, 53)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__5_value),LEAN_SCALAR_PTR_LITERAL(201, 156, 94, 164, 220, 114, 107, 70)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "_private.Lean.Elab.PreDefinition.WF.Fix.0.Lean.Elab.WF.processPSigmaCasesOn"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Elab.PreDefinition.WF.Fix"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "PSigma"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__4_value),LEAN_SCALAR_PTR_LITERAL(0, 171, 149, 177, 120, 131, 37, 223)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 129, 3, 119, 45, 252, 168, 83)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "tacticDecreasing_tactic"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 100, 186, 108, 185, 30, 251, 120)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "decreasing_tactic"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_WF_assignSubsumed___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_WF_assignSubsumed___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_WF_assignSubsumed___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_assignSubsumed___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_assignSubsumed___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_WF_assignSubsumed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_WF_assignSubsumed___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_WF_assignSubsumed___closed__0 = (const lean_object*)&l_Lean_Elab_WF_assignSubsumed___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_assignSubsumed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_assignSubsumed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "MVar does not look like a recursive call:"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Cannot unpack param, unexpected expression:"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_groupGoalsByFunction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_groupGoalsByFunction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 78, 141, 85, 50, 255, 216, 83)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "MVar not annotated as a recursive call:"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__0_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_solveDecreasingGoals___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_solveDecreasingGoals___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__6;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_solveDecreasingGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_solveDecreasingGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12(lean_object*);
static const lean_string_object l_Lean_Elab_WF_isNatLtWF___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "WellFoundedRelation"};
static const lean_object* l_Lean_Elab_WF_isNatLtWF___closed__0 = (const lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__0_value;
static const lean_string_object l_Lean_Elab_WF_isNatLtWF___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "invImage"};
static const lean_object* l_Lean_Elab_WF_isNatLtWF___closed__1 = (const lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__1_value;
static const lean_ctor_object l_Lean_Elab_WF_isNatLtWF___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 146, 95, 132, 177, 137, 153, 47)}};
static const lean_ctor_object l_Lean_Elab_WF_isNatLtWF___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__1_value),LEAN_SCALAR_PTR_LITERAL(135, 39, 237, 9, 162, 64, 203, 142)}};
static const lean_object* l_Lean_Elab_WF_isNatLtWF___closed__2 = (const lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__2_value;
static const lean_string_object l_Lean_Elab_WF_isNatLtWF___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Elab_WF_isNatLtWF___closed__3 = (const lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__3_value;
static const lean_ctor_object l_Lean_Elab_WF_isNatLtWF___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Elab_WF_isNatLtWF___closed__4 = (const lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__4_value;
static lean_once_cell_t l_Lean_Elab_WF_isNatLtWF___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_isNatLtWF___closed__5;
static const lean_string_object l_Lean_Elab_WF_isNatLtWF___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "wellFoundedRelation"};
static const lean_object* l_Lean_Elab_WF_isNatLtWF___closed__6 = (const lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__6_value;
static const lean_ctor_object l_Lean_Elab_WF_isNatLtWF___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Elab_WF_isNatLtWF___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__6_value),LEAN_SCALAR_PTR_LITERAL(59, 239, 228, 16, 102, 197, 88, 90)}};
static const lean_object* l_Lean_Elab_WF_isNatLtWF___closed__7 = (const lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__7_value;
static lean_once_cell_t l_Lean_Elab_WF_isNatLtWF___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_isNatLtWF___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_isNatLtWF(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_isNatLtWF___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_mkFix___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "WellFounded"};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__0_value;
static const lean_string_object l_Lean_Elab_WF_mkFix___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fix"};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(153, 177, 70, 214, 156, 62, 227, 219)}};
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__3_value),LEAN_SCALAR_PTR_LITERAL(209, 126, 194, 128, 117, 36, 224, 78)}};
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(196, 0, 160, 225, 119, 146, 123, 62)}};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__2_value;
static const lean_string_object l_Lean_Elab_WF_mkFix___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Rel"};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__3_value;
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 146, 95, 132, 177, 137, 153, 47)}};
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(255, 24, 124, 58, 76, 167, 34, 175)}};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__4_value;
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_isNatLtWF___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 146, 95, 132, 177, 137, 153, 47)}};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__5 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__5_value;
static const lean_string_object l_Lean_Elab_WF_mkFix___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "opaqueId"};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__6 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(194, 89, 34, 148, 92, 203, 118, 146)}};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(153, 177, 70, 214, 156, 62, 227, 219)}};
static const lean_ctor_object l_Lean_Elab_WF_mkFix___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(172, 133, 211, 204, 28, 206, 53, 233)}};
static const lean_object* l_Lean_Elab_WF_mkFix___lam__1___closed__8 = (const lean_object*)&l_Lean_Elab_WF_mkFix___lam__1___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___lam__3___boxed(lean_object**);
static const lean_ctor_object l_Lean_Elab_WF_mkFix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_WF_mkFix___closed__0 = (const lean_object*)&l_Lean_Elab_WF_mkFix___closed__0_value;
static const lean_ctor_object l_Lean_Elab_WF_mkFix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Elab_WF_mkFix___closed__1 = (const lean_object*)&l_Lean_Elab_WF_mkFix___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_));
v___x_49_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_));
v___x_50_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4__spec__0(v___x_48_, v___x_49_, v___x_50_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4____boxed(lean_object* v_a_53_){
_start:
{
lean_object* v_res_54_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4_();
v_res_54_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_54_, 0, _res.v0);
}
return v_res_54_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg(lean_object* v_decreasingProp_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_ref_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___y_66_; uint8_t v___y_67_; 
v_ref_63_ = lean_ctor_get(v_a_60_, 2);
lean_inc(v_ref_63_);
v___x_64_ = l_Lean_mkRecAppWithSyntax(v_decreasingProp_57_, v_ref_63_);
v___x_65_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_64_, v___x_65_, v_a_58_, v_a_59_, v_a_60_, v_a_61_);
v___y_66_ = _res.v0;
v___y_67_ = _res.v1;
}
if (v___y_67_ == 0)
{
lean_object* v___x_68_; lean_object* v___x_69_; uint8_t v___x_70_; lean_object* v___y_71_; uint8_t v___y_72_; 
v___x_68_ = l_Lean_Expr_mvarId_x21(v___y_66_);
v___x_69_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg___closed__0));
v___x_70_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore(v___x_68_, v___x_69_, v___x_70_, v_a_58_, v_a_59_, v_a_60_, v_a_61_);
v___y_71_ = _res.v0;
v___y_72_ = _res.v1;
}
if (v___y_72_ == 0)
{
uint8_t v_tag_73_; 
lean_dec(v___y_71_);
v_tag_73_ = 0;
struct lean_results_1 _res = {v___y_66_, v_tag_73_};
return _res;
}
else
{
uint8_t v_tag_74_; 
lean_dec(v___y_66_);
v_tag_74_ = 1;
struct lean_results_1 _res = {v___y_71_, v_tag_74_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_66_, v___y_67_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg___boxed(lean_object* v_decreasingProp_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg(v_decreasingProp_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v_a_79_);
lean_dec_ref(v_a_78_);
lean_dec(v_a_77_);
lean_dec_ref(v_a_76_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof(lean_object* v_decreasingProp_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_){
_start:
{
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg(v_decreasingProp_82_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___boxed(lean_object* v_decreasingProp_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
lean_object* v_res_100_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof(v_decreasingProp_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
lean_dec(v_a_94_);
lean_dec_ref(v_a_93_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__0(lean_object* v_msg_101_){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_102_ = l_Lean_instInhabitedLocalDecl_default;
v___x_103_ = lean_panic_fn_borrowed(v___x_102_, v_msg_101_);
return v___x_103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1(lean_object* v_msgData_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v___x_110_; lean_object* v_env_111_; uint8_t v___x_112_; lean_object* v_env_113_; lean_object* v___x_114_; lean_object* v_toCold_115_; lean_object* v_mctx_116_; lean_object* v_lctx_117_; lean_object* v_options_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v_tag_121_; 
v___x_110_ = lean_st_ref_get(v___y_108_);
v_env_111_ = lean_ctor_get(v___x_110_, 0);
lean_inc_ref(v_env_111_);
lean_dec(v___x_110_);
v___x_112_ = 0;
v_env_113_ = l_Lean_Environment_setRecordingDeps(v_env_111_, v___x_112_);
v___x_114_ = lean_st_ref_get(v___y_106_);
v_toCold_115_ = lean_ctor_get(v___y_107_, 0);
v_mctx_116_ = lean_ctor_get(v___x_114_, 0);
lean_inc_ref(v_mctx_116_);
lean_dec(v___x_114_);
v_lctx_117_ = lean_ctor_get(v___y_105_, 2);
v_options_118_ = lean_ctor_get(v_toCold_115_, 2);
lean_inc_ref(v_options_118_);
lean_inc_ref(v_lctx_117_);
v___x_119_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_119_, 0, v_env_113_);
lean_ctor_set(v___x_119_, 1, v_mctx_116_);
lean_ctor_set(v___x_119_, 2, v_lctx_117_);
lean_ctor_set(v___x_119_, 3, v_options_118_);
v___x_120_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_120_, 0, v___x_119_);
lean_ctor_set(v___x_120_, 1, v_msgData_104_);
v_tag_121_ = 0;
struct lean_results_1 _res = {v___x_120_, v_tag_121_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1___boxed(lean_object* v_msgData_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1(v_msgData_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg(lean_object* v_msg_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_){
_start:
{
lean_object* v_ref_135_; lean_object* v___y_136_; uint8_t v___y_137_; lean_object* v___x_138_; uint8_t v_tag_139_; 
v_ref_135_ = lean_ctor_get(v___y_132_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1(v_msg_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_);
v___y_136_ = _res.v0;
v___y_137_ = _res.v1;
}
lean_inc(v_ref_135_);
v___x_138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_138_, 0, v_ref_135_);
lean_ctor_set(v___x_138_, 1, v___y_136_);
v_tag_139_ = 1;
struct lean_results_1 _res = {v___x_138_, v_tag_139_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg___boxed(lean_object* v_msg_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg(v_msg_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
return v_res_146_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__3(void){
_start:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_150_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__2));
v___x_151_ = lean_unsigned_to_nat(14u);
v___x_152_ = lean_unsigned_to_nat(22u);
v___x_153_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__1));
v___x_154_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__0));
v___x_155_ = l_mkPanicMessageWithDecl(v___x_154_, v___x_153_, v___x_152_, v___x_151_, v___x_150_);
return v___x_155_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__5(void){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__4));
v___x_158_ = l_Lean_stringToMessageData(v___x_157_);
return v___x_158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId(lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v___y_165_; lean_object* v___y_169_; lean_object* v_lctx_173_; lean_object* v___x_174_; uint8_t v___x_184_; 
v_lctx_173_ = lean_ctor_get(v_a_159_, 2);
v___x_174_ = lean_box(0);
v___x_184_ = l_Lean_LocalContext_isEmpty(v_lctx_173_);
if (v___x_184_ == 0)
{
goto v___jp_175_;
}
else
{
lean_object* v___x_185_; lean_object* v___y_186_; uint8_t v___y_187_; uint8_t v_tag_188_; 
v___x_185_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__5, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__5);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg(v___x_185_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_186_ = _res.v0;
v___y_187_ = _res.v1;
}
v_tag_188_ = 1;
struct lean_results_1 _res = {v___y_186_, v_tag_188_};
return _res;
}
v___jp_164_:
{
lean_object* v___x_166_; uint8_t v_tag_167_; 
v___x_166_ = l_Lean_LocalDecl_fvarId(v___y_165_);
lean_dec_ref(v___y_165_);
v_tag_167_ = 0;
struct lean_results_1 _res = {v___x_166_, v_tag_167_};
return _res;
}
v___jp_168_:
{
if (!lean_is_scalar(v___y_169_))
{
lean_object* v_val_172_; 
v_val_172_ = lean_ctor_get(v___y_169_, 0);
lean_inc(v_val_172_);
lean_dec_ref_known(v___y_169_, 1);
v___y_165_ = v_val_172_;
goto v___jp_164_;
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_170_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___closed__3);
v___x_171_ = l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__0(v___x_170_);
v___y_165_ = v___x_171_;
goto v___jp_164_;
}
}
v___jp_175_:
{
lean_object* v_decls_176_; lean_object* v_size_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v_decls_176_ = lean_ctor_get(v_lctx_173_, 1);
v_size_177_ = lean_ctor_get(v_decls_176_, 2);
v___x_178_ = l_Lean_LocalContext_size(v_lctx_173_);
v___x_179_ = lean_unsigned_to_nat(1u);
v___x_180_ = lean_nat_sub(v___x_178_, v___x_179_);
lean_dec(v___x_178_);
v___x_181_ = lean_nat_dec_lt(v___x_180_, v_size_177_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; 
lean_dec(v___x_180_);
v___x_182_ = l_outOfBounds___redArg(v___x_174_);
v___y_169_ = v___x_182_;
goto v___jp_168_;
}
else
{
lean_object* v___x_183_; 
v___x_183_ = l_Lean_PersistentArray_get_x21___redArg(v___x_174_, v_decls_176_, v___x_180_);
lean_dec(v___x_180_);
v___y_169_ = v___x_183_;
goto v___jp_168_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId___boxed(lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
lean_object* v_res_194_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId(v_a_189_, v_a_190_, v_a_191_, v_a_192_);
v_res_194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_194_, 0, _res.v0);
}
lean_dec(v_a_192_);
lean_dec_ref(v_a_191_);
lean_dec(v_a_190_);
lean_dec_ref(v_a_189_);
return v_res_194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1(lean_object* v_00_u03b1_195_, lean_object* v_msg_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg(v_msg_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___boxed(lean_object* v_00_u03b1_204_, lean_object* v_msg_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
lean_object* v_res_211_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1(v_00_u03b1_204_, v_msg_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_);
v_res_211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_211_, 0, _res.v0);
}
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
return v_res_211_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___redArg(lean_object* v_lctxid_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_lctx_215_; uint8_t v___x_216_; uint8_t v_tag_217_; lean_object* v___x_218_; 
v_lctx_215_ = lean_ctor_get(v_a_213_, 2);
v___x_216_ = l_Lean_LocalContext_contains(v_lctx_215_, v_lctxid_212_);
v_tag_217_ = 0;
v___x_218_ = lean_box(v___x_216_);
struct lean_results_1 _res = {v___x_218_, v_tag_217_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___redArg___boxed(lean_object* v_lctxid_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___redArg(v_lctxid_219_, v_a_220_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec_ref(v_a_220_);
lean_dec(v_lctxid_219_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid(lean_object* v_lctxid_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___redArg(v_lctxid_223_, v_a_224_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___boxed(lean_object* v_lctxid_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_){
_start:
{
lean_object* v_res_237_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid(v_lctxid_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec(v_a_235_);
lean_dec_ref(v_a_234_);
lean_dec(v_a_233_);
lean_dec_ref(v_a_232_);
lean_dec(v_lctxid_231_);
return v_res_237_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___redArg(lean_object* v_recFnName_238_, lean_object* v_e_239_, lean_object* v_a_240_){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v_fst_247_; lean_object* v_snd_248_; lean_object* v___x_249_; uint8_t v_tag_250_; 
v___x_242_ = lean_unsigned_to_nat(1u);
v___x_243_ = lean_mk_empty_array_with_capacity(v___x_242_);
v___x_244_ = lean_array_push(v___x_243_, v_recFnName_238_);
v___x_245_ = lean_st_ref_take(v_a_240_);
v___x_246_ = l_Lean_HasConstCache_containsUnsafe(v___x_244_, v_e_239_, v___x_245_);
lean_dec_ref(v___x_244_);
v_fst_247_ = lean_ctor_get(v___x_246_, 0);
lean_inc(v_fst_247_);
v_snd_248_ = lean_ctor_get(v___x_246_, 1);
lean_inc(v_snd_248_);
lean_dec_ref(v___x_246_);
v___x_249_ = lean_st_ref_put(v_a_240_, v_snd_248_);
v_tag_250_ = 0;
struct lean_results_1 _res = {v_fst_247_, v_tag_250_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___redArg___boxed(lean_object* v_recFnName_251_, lean_object* v_e_252_, lean_object* v_a_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_res_255_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___redArg(v_recFnName_251_, v_e_252_, v_a_253_);
v_res_255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_255_, 0, _res.v0);
}
lean_dec(v_a_253_);
return v_res_255_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn(lean_object* v_recFnName_256_, lean_object* v_e_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_){
_start:
{
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___redArg(v_recFnName_256_, v_e_257_, v_a_258_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___boxed(lean_object* v_recFnName_269_, lean_object* v_e_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn(v_recFnName_269_, v_e_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_);
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
lean_dec(v_a_272_);
lean_dec(v_a_271_);
return v_res_280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg(lean_object* v_cls_284_, lean_object* v_msg_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v_ref_291_; lean_object* v___y_292_; uint8_t v___y_293_; lean_object* v___x_294_; lean_object* v_traceState_295_; lean_object* v_env_296_; lean_object* v_nextMacroScope_297_; lean_object* v_ngen_298_; lean_object* v_auxDeclNGen_299_; lean_object* v_cache_300_; lean_object* v_recordedDeps_301_; lean_object* v_messages_302_; lean_object* v_infoState_303_; lean_object* v_snapshotTasks_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_332_; 
v_ref_291_ = lean_ctor_get(v___y_288_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1(v_msg_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
v___x_294_ = lean_st_ref_take(v___y_289_);
v_traceState_295_ = lean_ctor_get(v___x_294_, 4);
v_env_296_ = lean_ctor_get(v___x_294_, 0);
v_nextMacroScope_297_ = lean_ctor_get(v___x_294_, 1);
v_ngen_298_ = lean_ctor_get(v___x_294_, 2);
v_auxDeclNGen_299_ = lean_ctor_get(v___x_294_, 3);
v_cache_300_ = lean_ctor_get(v___x_294_, 5);
v_recordedDeps_301_ = lean_ctor_get(v___x_294_, 6);
v_messages_302_ = lean_ctor_get(v___x_294_, 7);
v_infoState_303_ = lean_ctor_get(v___x_294_, 8);
v_snapshotTasks_304_ = lean_ctor_get(v___x_294_, 9);
v_isSharedCheck_332_ = !lean_is_exclusive(v___x_294_);
if (v_isSharedCheck_332_ == 0)
{
v___x_306_ = v___x_294_;
v_isShared_307_ = v_isSharedCheck_332_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_snapshotTasks_304_);
lean_inc(v_infoState_303_);
lean_inc(v_messages_302_);
lean_inc(v_recordedDeps_301_);
lean_inc(v_cache_300_);
lean_inc(v_traceState_295_);
lean_inc(v_auxDeclNGen_299_);
lean_inc(v_ngen_298_);
lean_inc(v_nextMacroScope_297_);
lean_inc(v_env_296_);
lean_dec(v___x_294_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_332_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
uint64_t v_tid_308_; lean_object* v_traces_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_331_; 
v_tid_308_ = lean_ctor_get_uint64(v_traceState_295_, sizeof(void*)*1);
v_traces_309_ = lean_ctor_get(v_traceState_295_, 0);
v_isSharedCheck_331_ = !lean_is_exclusive(v_traceState_295_);
if (v_isSharedCheck_331_ == 0)
{
v___x_311_ = v_traceState_295_;
v_isShared_312_ = v_isSharedCheck_331_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_traces_309_);
lean_dec(v_traceState_295_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_331_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_313_; lean_object* v___x_314_; double v___x_315_; uint8_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_324_; 
v___x_313_ = lean_box(0);
v___x_314_ = lean_box(0);
v___x_315_ = lean_float_of_bits(0ULL);
v___x_316_ = 0;
v___x_317_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__0));
v___x_318_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_318_, 0, v_cls_284_);
lean_ctor_set(v___x_318_, 1, v___x_314_);
lean_ctor_set(v___x_318_, 2, v___x_317_);
lean_ctor_set_float(v___x_318_, sizeof(void*)*3, v___x_315_);
lean_ctor_set_float(v___x_318_, sizeof(void*)*3 + 8, v___x_315_);
lean_ctor_set_uint8(v___x_318_, sizeof(void*)*3 + 16, v___x_316_);
v___x_319_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__1));
v___x_320_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_320_, 0, v___x_318_);
lean_ctor_set(v___x_320_, 1, v___y_292_);
lean_ctor_set(v___x_320_, 2, v___x_319_);
lean_inc(v_ref_291_);
v___x_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_321_, 0, v_ref_291_);
lean_ctor_set(v___x_321_, 1, v___x_320_);
v___x_322_ = l_Lean_PersistentArray_push___redArg(v_traces_309_, v___x_321_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_322_);
v___x_324_ = v___x_311_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_322_);
lean_ctor_set_uint64(v_reuseFailAlloc_330_, sizeof(void*)*1, v_tid_308_);
v___x_324_ = v_reuseFailAlloc_330_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
lean_object* v___x_326_; 
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 4, v___x_324_);
v___x_326_ = v___x_306_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v_env_296_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v_nextMacroScope_297_);
lean_ctor_set(v_reuseFailAlloc_329_, 2, v_ngen_298_);
lean_ctor_set(v_reuseFailAlloc_329_, 3, v_auxDeclNGen_299_);
lean_ctor_set(v_reuseFailAlloc_329_, 4, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_329_, 5, v_cache_300_);
lean_ctor_set(v_reuseFailAlloc_329_, 6, v_recordedDeps_301_);
lean_ctor_set(v_reuseFailAlloc_329_, 7, v_messages_302_);
lean_ctor_set(v_reuseFailAlloc_329_, 8, v_infoState_303_);
lean_ctor_set(v_reuseFailAlloc_329_, 9, v_snapshotTasks_304_);
v___x_326_ = v_reuseFailAlloc_329_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_327_; uint8_t v_tag_328_; 
v___x_327_ = lean_st_ref_put(v___y_289_, v___x_326_);
v_tag_328_ = 0;
struct lean_results_1 _res = {v___x_313_, v_tag_328_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___boxed(lean_object* v_cls_333_, lean_object* v_msg_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg(v_cls_333_, v_msg_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12_spec__21___redArg(lean_object* v_x_341_, lean_object* v_x_342_){
_start:
{
if (!lean_is_scalar(v_x_342_))
{
lean_object* v_key_343_; lean_object* v_value_344_; lean_object* v_tail_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_368_; 
v_key_343_ = lean_ctor_get(v_x_342_, 0);
v_value_344_ = lean_ctor_get(v_x_342_, 1);
v_tail_345_ = lean_ctor_get(v_x_342_, 2);
v_isSharedCheck_368_ = !lean_is_exclusive(v_x_342_);
if (v_isSharedCheck_368_ == 0)
{
v___x_347_ = v_x_342_;
v_isShared_348_ = v_isSharedCheck_368_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_tail_345_);
lean_inc(v_value_344_);
lean_inc(v_key_343_);
lean_dec(v_x_342_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_368_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v___x_349_; uint64_t v___x_350_; uint64_t v___x_351_; uint64_t v___x_352_; uint64_t v_fold_353_; uint64_t v___x_354_; uint64_t v___x_355_; uint64_t v___x_356_; size_t v___x_357_; size_t v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v___x_361_; lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_349_ = lean_array_get_size(v_x_341_);
v___x_350_ = l_Lean_Expr_hash(v_key_343_);
v___x_351_ = 32ULL;
v___x_352_ = lean_uint64_shift_right(v___x_350_, v___x_351_);
v_fold_353_ = lean_uint64_xor(v___x_350_, v___x_352_);
v___x_354_ = 16ULL;
v___x_355_ = lean_uint64_shift_right(v_fold_353_, v___x_354_);
v___x_356_ = lean_uint64_xor(v_fold_353_, v___x_355_);
v___x_357_ = lean_uint64_to_usize(v___x_356_);
v___x_358_ = lean_usize_of_nat(v___x_349_);
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_sub(v___x_358_, v___x_359_);
v___x_361_ = lean_usize_land(v___x_357_, v___x_360_);
v___x_362_ = lean_array_uget_borrowed(v_x_341_, v___x_361_);
lean_inc(v___x_362_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 2, v___x_362_);
v___x_364_ = v___x_347_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_key_343_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_value_344_);
lean_ctor_set(v_reuseFailAlloc_367_, 2, v___x_362_);
v___x_364_ = v_reuseFailAlloc_367_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_365_; 
v___x_365_ = lean_array_uset(v_x_341_, v___x_361_, v___x_364_);
v_x_341_ = v___x_365_;
v_x_342_ = v_tail_345_;
goto _start;
}
}
}
else
{
return v_x_341_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12___redArg(lean_object* v_i_369_, lean_object* v_source_370_, lean_object* v_target_371_){
_start:
{
lean_object* v___x_372_; uint8_t v___x_373_; 
v___x_372_ = lean_array_get_size(v_source_370_);
v___x_373_ = lean_nat_dec_lt(v_i_369_, v___x_372_);
if (v___x_373_ == 0)
{
lean_dec_ref(v_source_370_);
lean_dec(v_i_369_);
return v_target_371_;
}
else
{
lean_object* v_xs_374_; lean_object* v_es_375_; lean_object* v___x_376_; lean_object* v_source_377_; lean_object* v_target_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v_xs_374_ = lean_ensure_exclusive_array(v_source_370_);
v_es_375_ = lean_array_fget_borrowed(v_xs_374_, v_i_369_);
v___x_376_ = lean_box(0);
v_source_377_ = lean_array_fset_exclusive_no_dec(v_xs_374_, v_i_369_, v___x_376_);
v_target_378_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12_spec__21___redArg(v_target_371_, v_es_375_);
v___x_379_ = lean_unsigned_to_nat(1u);
v___x_380_ = lean_nat_add(v_i_369_, v___x_379_);
lean_dec(v_i_369_);
v_i_369_ = v___x_380_;
v_source_370_ = v_source_377_;
v_target_371_ = v_target_378_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5___redArg(lean_object* v_data_382_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v_nbuckets_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_383_ = lean_array_get_size(v_data_382_);
v___x_384_ = lean_unsigned_to_nat(2u);
v_nbuckets_385_ = lean_nat_mul(v___x_383_, v___x_384_);
v___x_386_ = lean_unsigned_to_nat(0u);
v___x_387_ = lean_box(0);
v___x_388_ = lean_mk_array(v_nbuckets_385_, v___x_387_);
v___x_389_ = lean_array_propagate_mark(v_data_382_, v___x_388_);
v___x_390_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12___redArg(v___x_386_, v_data_382_, v___x_389_);
return v___x_390_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___redArg(lean_object* v_a_391_, lean_object* v_x_392_){
_start:
{
if (!lean_is_scalar(v_x_392_))
{
lean_object* v_key_394_; lean_object* v_tail_395_; uint8_t v___x_396_; 
v_key_394_ = lean_ctor_get(v_x_392_, 0);
v_tail_395_ = lean_ctor_get(v_x_392_, 2);
v___x_396_ = lean_expr_eqv(v_key_394_, v_a_391_);
if (v___x_396_ == 0)
{
v_x_392_ = v_tail_395_;
goto _start;
}
else
{
return v___x_396_;
}
}
else
{
uint8_t v___x_393_; 
v___x_393_ = 0;
return v___x_393_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___redArg___boxed(lean_object* v_a_398_, lean_object* v_x_399_){
_start:
{
uint8_t v_res_400_; lean_object* v_r_401_; 
v_res_400_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___redArg(v_a_398_, v_x_399_);
lean_dec(v_x_399_);
lean_dec_ref(v_a_398_);
v_r_401_ = lean_box(v_res_400_);
return v_r_401_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__6___redArg(lean_object* v_a_402_, lean_object* v_b_403_, lean_object* v_x_404_){
_start:
{
if (!lean_is_scalar(v_x_404_))
{
lean_object* v_key_405_; lean_object* v_value_406_; lean_object* v_tail_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_419_; 
v_key_405_ = lean_ctor_get(v_x_404_, 0);
v_value_406_ = lean_ctor_get(v_x_404_, 1);
v_tail_407_ = lean_ctor_get(v_x_404_, 2);
v_isSharedCheck_419_ = !lean_is_exclusive(v_x_404_);
if (v_isSharedCheck_419_ == 0)
{
v___x_409_ = v_x_404_;
v_isShared_410_ = v_isSharedCheck_419_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_tail_407_);
lean_inc(v_value_406_);
lean_inc(v_key_405_);
lean_dec(v_x_404_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_419_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
uint8_t v___x_411_; 
v___x_411_ = lean_expr_eqv(v_key_405_, v_a_402_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; lean_object* v___x_414_; 
v___x_412_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__6___redArg(v_a_402_, v_b_403_, v_tail_407_);
if (v_isShared_410_ == 0)
{
lean_ctor_set(v___x_409_, 2, v___x_412_);
v___x_414_ = v___x_409_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v_key_405_);
lean_ctor_set(v_reuseFailAlloc_415_, 1, v_value_406_);
lean_ctor_set(v_reuseFailAlloc_415_, 2, v___x_412_);
v___x_414_ = v_reuseFailAlloc_415_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
return v___x_414_;
}
}
else
{
lean_object* v___x_417_; 
lean_dec(v_value_406_);
lean_dec(v_key_405_);
if (v_isShared_410_ == 0)
{
lean_ctor_set(v___x_409_, 1, v_b_403_);
lean_ctor_set(v___x_409_, 0, v_a_402_);
v___x_417_ = v___x_409_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v_a_402_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v_b_403_);
lean_ctor_set(v_reuseFailAlloc_418_, 2, v_tail_407_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
return v___x_417_;
}
}
}
}
else
{
lean_dec(v_b_403_);
lean_dec_ref(v_a_402_);
return v_x_404_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4___redArg(lean_object* v_m_420_, lean_object* v_a_421_, lean_object* v_b_422_){
_start:
{
lean_object* v_size_423_; lean_object* v_buckets_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_467_; 
v_size_423_ = lean_ctor_get(v_m_420_, 0);
v_buckets_424_ = lean_ctor_get(v_m_420_, 1);
v_isSharedCheck_467_ = !lean_is_exclusive(v_m_420_);
if (v_isSharedCheck_467_ == 0)
{
v___x_426_ = v_m_420_;
v_isShared_427_ = v_isSharedCheck_467_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_buckets_424_);
lean_inc(v_size_423_);
lean_dec(v_m_420_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_467_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; uint64_t v___x_431_; uint64_t v_fold_432_; uint64_t v___x_433_; uint64_t v___x_434_; uint64_t v___x_435_; size_t v___x_436_; size_t v___x_437_; size_t v___x_438_; size_t v___x_439_; size_t v___x_440_; lean_object* v_bkt_441_; uint8_t v___x_442_; 
v___x_428_ = lean_array_get_size(v_buckets_424_);
v___x_429_ = l_Lean_Expr_hash(v_a_421_);
v___x_430_ = 32ULL;
v___x_431_ = lean_uint64_shift_right(v___x_429_, v___x_430_);
v_fold_432_ = lean_uint64_xor(v___x_429_, v___x_431_);
v___x_433_ = 16ULL;
v___x_434_ = lean_uint64_shift_right(v_fold_432_, v___x_433_);
v___x_435_ = lean_uint64_xor(v_fold_432_, v___x_434_);
v___x_436_ = lean_uint64_to_usize(v___x_435_);
v___x_437_ = lean_usize_of_nat(v___x_428_);
v___x_438_ = ((size_t)1ULL);
v___x_439_ = lean_usize_sub(v___x_437_, v___x_438_);
v___x_440_ = lean_usize_land(v___x_436_, v___x_439_);
v_bkt_441_ = lean_array_uget_borrowed(v_buckets_424_, v___x_440_);
v___x_442_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___redArg(v_a_421_, v_bkt_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v_size_x27_444_; lean_object* v___x_445_; lean_object* v_buckets_x27_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_443_ = lean_unsigned_to_nat(1u);
v_size_x27_444_ = lean_nat_add(v_size_423_, v___x_443_);
lean_dec(v_size_423_);
lean_inc(v_bkt_441_);
v___x_445_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_445_, 0, v_a_421_);
lean_ctor_set(v___x_445_, 1, v_b_422_);
lean_ctor_set(v___x_445_, 2, v_bkt_441_);
v_buckets_x27_446_ = lean_array_uset(v_buckets_424_, v___x_440_, v___x_445_);
v___x_447_ = lean_unsigned_to_nat(4u);
v___x_448_ = lean_nat_mul(v_size_x27_444_, v___x_447_);
v___x_449_ = lean_unsigned_to_nat(3u);
v___x_450_ = lean_nat_div(v___x_448_, v___x_449_);
lean_dec(v___x_448_);
v___x_451_ = lean_array_get_size(v_buckets_x27_446_);
v___x_452_ = lean_nat_dec_le(v___x_450_, v___x_451_);
lean_dec(v___x_450_);
if (v___x_452_ == 0)
{
lean_object* v_val_453_; lean_object* v___x_455_; 
v_val_453_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5___redArg(v_buckets_x27_446_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 1, v_val_453_);
lean_ctor_set(v___x_426_, 0, v_size_x27_444_);
v___x_455_ = v___x_426_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_size_x27_444_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v_val_453_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
else
{
lean_object* v___x_458_; 
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 1, v_buckets_x27_446_);
lean_ctor_set(v___x_426_, 0, v_size_x27_444_);
v___x_458_ = v___x_426_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_size_x27_444_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_buckets_x27_446_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
}
else
{
lean_object* v___x_460_; lean_object* v_buckets_x27_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_465_; 
lean_inc(v_bkt_441_);
v___x_460_ = lean_box(0);
v_buckets_x27_461_ = lean_array_uset(v_buckets_424_, v___x_440_, v___x_460_);
v___x_462_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__6___redArg(v_a_421_, v_b_422_, v_bkt_441_);
v___x_463_ = lean_array_uset(v_buckets_x27_461_, v___x_440_, v___x_462_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 1, v___x_463_);
v___x_465_ = v___x_426_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_size_423_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v___x_463_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg(lean_object* v_msg_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v_ref_474_; lean_object* v___y_475_; uint8_t v___y_476_; lean_object* v___x_477_; uint8_t v_tag_478_; 
v_ref_474_ = lean_ctor_get(v___y_471_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1(v_msg_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v___y_475_ = _res.v0;
v___y_476_ = _res.v1;
}
lean_inc(v_ref_474_);
v___x_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_477_, 0, v_ref_474_);
lean_ctor_set(v___x_477_, 1, v___y_475_);
v_tag_478_ = 1;
struct lean_results_1 _res = {v___x_477_, v_tag_478_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg___boxed(lean_object* v_msg_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v_res_485_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg(v_msg_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v_res_485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_485_, 0, _res.v0);
}
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
return v_res_485_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__1(void){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__0));
v___x_488_ = l_Lean_stringToMessageData(v___x_487_);
return v___x_488_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3(void){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__2));
v___x_491_ = l_Lean_stringToMessageData(v___x_490_);
return v___x_491_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__5(void){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__4));
v___x_494_ = l_Lean_stringToMessageData(v___x_493_);
return v___x_494_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__7(void){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__6));
v___x_497_ = l_Lean_stringToMessageData(v___x_496_);
return v___x_497_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__9(void){
_start:
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__8));
v___x_500_ = l_Lean_stringToMessageData(v___x_499_);
return v___x_500_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0(lean_object* v_e_501_, lean_object* v_a_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_){
_start:
{
lean_object* v___y_555_; uint8_t v___y_556_; 
lean_inc_ref(v_a_502_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v_a_502_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
if (v___y_556_ == 0)
{
uint8_t v___x_557_; 
v___x_557_ = lean_unbox(v___y_555_);
lean_dec(v___y_555_);
if (v___x_557_ == 0)
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___y_565_; uint8_t v___y_566_; 
v___x_558_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__9, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__9_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__9);
lean_inc_ref(v_e_501_);
v___x_559_ = l_Lean_indentExpr(v_e_501_);
v___x_560_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_560_, 0, v___x_558_);
lean_ctor_set(v___x_560_, 1, v___x_559_);
v___x_561_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3);
v___x_562_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_562_, 0, v___x_560_);
lean_ctor_set(v___x_562_, 1, v___x_561_);
lean_inc_ref(v_a_502_);
v___x_563_ = l_Lean_indentExpr(v_a_502_);
v___x_564_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_562_);
lean_ctor_set(v___x_564_, 1, v___x_563_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg(v___x_564_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_dec(v___y_565_);
goto v___jp_512_;
}
else
{
lean_dec_ref(v_a_502_);
lean_dec_ref(v_e_501_);
struct lean_results_1 _res = {v___y_565_, v___y_566_};
return _res;
}
}
else
{
goto v___jp_512_;
}
}
else
{
uint8_t v_tag_567_; 
lean_dec_ref(v_a_502_);
lean_dec_ref(v_e_501_);
v_tag_567_ = 1;
struct lean_results_1 _res = {v___y_555_, v_tag_567_};
return _res;
}
v___jp_512_:
{
lean_object* v___x_513_; 
lean_inc_ref(v_e_501_);
v___x_513_ = lean_infer_type(v_e_501_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
if (lean_ptr_tag(v___x_513_) == 0)
{
lean_object* v_a_514_; lean_object* v___x_515_; 
v_a_514_ = lean_ctor_get(v___x_513_, 0);
lean_inc(v_a_514_);
lean_dec_ref_known(v___x_513_, 1);
lean_inc_ref(v_a_502_);
v___x_515_ = lean_infer_type(v_a_502_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
if (lean_ptr_tag(v___x_515_) == 0)
{
lean_object* v_a_516_; lean_object* v___y_517_; uint8_t v___y_518_; 
v_a_516_ = lean_ctor_get(v___x_515_, 0);
lean_inc_n(v_a_516_, 2);
lean_dec_ref_known(v___x_515_, 1);
lean_inc(v_a_514_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_514_, v_a_516_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_517_ = _res.v0;
v___y_518_ = _res.v1;
}
if (v___y_518_ == 0)
{
uint8_t v___x_519_; 
v___x_519_ = lean_unbox(v___y_517_);
lean_dec(v___y_517_);
if (v___x_519_ == 0)
{
lean_object* v___y_520_; uint8_t v___y_521_; 
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v_a_514_, v_a_516_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_520_ = _res.v0;
v___y_521_ = _res.v1;
}
if (v___y_521_ == 0)
{
lean_object* v_fst_522_; lean_object* v_snd_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_546_; 
v_fst_522_ = lean_ctor_get(v___y_520_, 0);
v_snd_523_ = lean_ctor_get(v___y_520_, 1);
v_isSharedCheck_546_ = !lean_is_exclusive(v___y_520_);
if (v_isSharedCheck_546_ == 0)
{
v___x_525_ = v___y_520_;
v_isShared_526_ = v_isSharedCheck_546_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_snd_523_);
lean_inc(v_fst_522_);
lean_dec(v___y_520_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_546_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_530_; 
v___x_527_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__1, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__1);
v___x_528_ = l_Lean_indentExpr(v_e_501_);
if (v_isShared_526_ == 0)
{
lean_ctor_set_tag(v___x_525_, 8);
lean_ctor_set(v___x_525_, 1, v___x_528_);
lean_ctor_set(v___x_525_, 0, v___x_527_);
v___x_530_ = v___x_525_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v___x_528_);
v___x_530_ = v_reuseFailAlloc_545_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_531_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__3);
v___x_532_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_532_, 0, v___x_530_);
lean_ctor_set(v___x_532_, 1, v___x_531_);
v___x_533_ = l_Lean_indentExpr(v_a_502_);
v___x_534_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_534_, 0, v___x_532_);
lean_ctor_set(v___x_534_, 1, v___x_533_);
v___x_535_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__5, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__5);
v___x_536_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_534_);
lean_ctor_set(v___x_536_, 1, v___x_535_);
v___x_537_ = l_Lean_indentExpr(v_fst_522_);
v___x_538_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_538_, 0, v___x_536_);
lean_ctor_set(v___x_538_, 1, v___x_537_);
v___x_539_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__7, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__7_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___closed__7);
v___x_540_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_540_, 0, v___x_538_);
lean_ctor_set(v___x_540_, 1, v___x_539_);
v___x_541_ = l_Lean_indentExpr(v_snd_523_);
v___x_542_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_542_, 0, v___x_540_);
lean_ctor_set(v___x_542_, 1, v___x_541_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg(v___x_542_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
}
}
}
else
{
uint8_t v_tag_547_; 
lean_dec_ref(v_a_502_);
lean_dec_ref(v_e_501_);
v_tag_547_ = 1;
struct lean_results_1 _res = {v___y_520_, v_tag_547_};
return _res;
}
}
else
{
lean_object* v___x_548_; uint8_t v_tag_549_; 
lean_dec(v_a_516_);
lean_dec(v_a_514_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v_e_501_);
v___x_548_ = lean_box(0);
v_tag_549_ = 0;
struct lean_results_1 _res = {v___x_548_, v_tag_549_};
return _res;
}
}
else
{
uint8_t v_tag_550_; 
lean_dec(v_a_516_);
lean_dec(v_a_514_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v_e_501_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_517_, v_tag_550_};
return _res;
}
}
else
{
lean_object* v_a_551_; uint8_t v_tag_552_; 
lean_dec(v_a_514_);
lean_dec_ref(v_a_502_);
lean_dec_ref(v_e_501_);
v_a_551_ = lean_ctor_get(v___x_515_, 0);
lean_inc(v_a_551_);
lean_dec_ref_known(v___x_515_, 1);
v_tag_552_ = 1;
struct lean_results_1 _res = {v_a_551_, v_tag_552_};
return _res;
}
}
else
{
lean_object* v_a_553_; uint8_t v_tag_554_; 
lean_dec_ref(v_a_502_);
lean_dec_ref(v_e_501_);
v_a_553_ = lean_ctor_get(v___x_513_, 0);
lean_inc(v_a_553_);
lean_dec_ref_known(v___x_513_, 1);
v_tag_554_ = 1;
struct lean_results_1 _res = {v_a_553_, v_tag_554_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___boxed(lean_object* v_e_568_, lean_object* v_a_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
lean_object* v_res_579_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0(v_e_568_, v_a_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_);
v_res_579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_579_, 0, _res.v0);
}
lean_dec(v___y_577_);
lean_dec_ref(v___y_576_);
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec(v___y_571_);
lean_dec(v___y_570_);
return v_res_579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___redArg(lean_object* v_ref_580_, lean_object* v_msg_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
lean_object* v_toCold_591_; lean_object* v_currRecDepth_592_; lean_object* v_ref_593_; uint16_t v_optionFlags_594_; uint8_t v_suppressElabErrors_595_; uint8_t v_checkDeprecated_596_; uint8_t v_isRecordingDeps_597_; lean_object* v_ref_598_; lean_object* v___x_599_; lean_object* v___y_600_; uint8_t v___y_601_; 
v_toCold_591_ = lean_ctor_get(v___y_588_, 0);
v_currRecDepth_592_ = lean_ctor_get(v___y_588_, 1);
v_ref_593_ = lean_ctor_get(v___y_588_, 2);
v_optionFlags_594_ = lean_ctor_get_uint16(v___y_588_, sizeof(void*)*3);
v_suppressElabErrors_595_ = lean_ctor_get_uint8(v___y_588_, sizeof(void*)*3 + 2);
v_checkDeprecated_596_ = lean_ctor_get_uint8(v___y_588_, sizeof(void*)*3 + 3);
v_isRecordingDeps_597_ = lean_ctor_get_uint8(v___y_588_, sizeof(void*)*3 + 4);
v_ref_598_ = l_Lean_replaceRef(v_ref_580_, v_ref_593_);
lean_inc(v_currRecDepth_592_);
lean_inc_ref(v_toCold_591_);
v___x_599_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_599_, 0, v_toCold_591_);
lean_ctor_set(v___x_599_, 1, v_currRecDepth_592_);
lean_ctor_set(v___x_599_, 2, v_ref_598_);
lean_ctor_set_uint16(v___x_599_, sizeof(void*)*3, v_optionFlags_594_);
lean_ctor_set_uint8(v___x_599_, sizeof(void*)*3 + 2, v_suppressElabErrors_595_);
lean_ctor_set_uint8(v___x_599_, sizeof(void*)*3 + 3, v_checkDeprecated_596_);
lean_ctor_set_uint8(v___x_599_, sizeof(void*)*3 + 4, v_isRecordingDeps_597_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg(v_msg_581_, v___y_586_, v___y_587_, v___x_599_, v___y_589_);
v___y_600_ = _res.v0;
v___y_601_ = _res.v1;
}
lean_dec_ref_known(v___x_599_, 3);
struct lean_results_1 _res = {v___y_600_, v___y_601_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___redArg___boxed(lean_object* v_ref_602_, lean_object* v_msg_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___redArg(v_ref_602_, v_msg_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec(v___y_604_);
lean_dec(v_ref_602_);
return v_res_613_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0(void){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_614_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1(void){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_615_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0);
v___x_616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_616_, 0, v___x_615_);
return v___x_616_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__2(void){
_start:
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_617_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1);
v___x_618_ = lean_unsigned_to_nat(0u);
v___x_619_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
lean_ctor_set(v___x_619_, 1, v___x_618_);
lean_ctor_set(v___x_619_, 2, v___x_618_);
lean_ctor_set(v___x_619_, 3, v___x_618_);
lean_ctor_set(v___x_619_, 4, v___x_617_);
lean_ctor_set(v___x_619_, 5, v___x_617_);
lean_ctor_set(v___x_619_, 6, v___x_617_);
lean_ctor_set(v___x_619_, 7, v___x_617_);
lean_ctor_set(v___x_619_, 8, v___x_617_);
lean_ctor_set(v___x_619_, 9, v___x_617_);
lean_ctor_set(v___x_619_, 10, v___x_617_);
return v___x_619_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__3(void){
_start:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_620_ = lean_unsigned_to_nat(32u);
v___x_621_ = lean_mk_empty_array_with_capacity(v___x_620_);
v___x_622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
return v___x_622_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__4(void){
_start:
{
size_t v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_623_ = ((size_t)5ULL);
v___x_624_ = lean_unsigned_to_nat(0u);
v___x_625_ = lean_unsigned_to_nat(32u);
v___x_626_ = lean_mk_empty_array_with_capacity(v___x_625_);
v___x_627_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__3);
v___x_628_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_628_, 0, v___x_627_);
lean_ctor_set(v___x_628_, 1, v___x_626_);
lean_ctor_set(v___x_628_, 2, v___x_624_);
lean_ctor_set(v___x_628_, 3, v___x_624_);
lean_ctor_set_usize(v___x_628_, 4, v___x_623_);
return v___x_628_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__5(void){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_629_ = lean_box(1);
v___x_630_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__4);
v___x_631_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__1);
v___x_632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v___x_630_);
lean_ctor_set(v___x_632_, 2, v___x_629_);
return v___x_632_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7(void){
_start:
{
lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_634_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__6));
v___x_635_ = l_Lean_stringToMessageData(v___x_634_);
return v___x_635_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__9(void){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_637_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__8));
v___x_638_ = l_Lean_stringToMessageData(v___x_637_);
return v___x_638_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__11(void){
_start:
{
lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_640_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__10));
v___x_641_ = l_Lean_stringToMessageData(v___x_640_);
return v___x_641_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__13(void){
_start:
{
lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_643_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__12));
v___x_644_ = l_Lean_stringToMessageData(v___x_643_);
return v___x_644_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__15(void){
_start:
{
lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_646_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__14));
v___x_647_ = l_Lean_stringToMessageData(v___x_646_);
return v___x_647_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__17(void){
_start:
{
lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_649_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__16));
v___x_650_ = l_Lean_stringToMessageData(v___x_649_);
return v___x_650_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__19(void){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_652_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__18));
v___x_653_ = l_Lean_stringToMessageData(v___x_652_);
return v___x_653_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__21(void){
_start:
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__20));
v___x_656_ = l_Lean_stringToMessageData(v___x_655_);
return v___x_656_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__23(void){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; 
v___x_658_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__22));
v___x_659_ = l_Lean_stringToMessageData(v___x_658_);
return v___x_659_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__25(void){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__24));
v___x_662_ = l_Lean_stringToMessageData(v___x_661_);
return v___x_662_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__27(void){
_start:
{
lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_664_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__26));
v___x_665_ = l_Lean_stringToMessageData(v___x_664_);
return v___x_665_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg(lean_object* v_msg_666_, lean_object* v_declHint_667_, lean_object* v___y_668_){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v_env_672_; uint8_t v___x_673_; 
v___x_670_ = lean_box(0);
v___x_671_ = lean_st_ref_get(v___y_668_);
v_env_672_ = lean_ctor_get(v___x_671_, 0);
lean_inc_ref(v_env_672_);
lean_dec(v___x_671_);
v___x_673_ = l_Lean_Name_isAnonymous(v_declHint_667_);
if (v___x_673_ == 0)
{
uint8_t v_isExporting_674_; 
v_isExporting_674_ = lean_ctor_get_uint8(v_env_672_, sizeof(void*)*13);
if (v_isExporting_674_ == 0)
{
uint8_t v_tag_675_; 
lean_dec_ref(v_env_672_);
lean_dec(v_declHint_667_);
v_tag_675_ = 0;
struct lean_results_1 _res = {v_msg_666_, v_tag_675_};
return _res;
}
else
{
lean_object* v___x_676_; uint8_t v___x_677_; 
lean_inc_ref(v_env_672_);
v___x_676_ = l_Lean_Environment_setExporting(v_env_672_, v___x_673_);
v___x_677_ = l_Lean_Environment_contains(v___x_676_, v_declHint_667_, v_isExporting_674_);
if (v___x_677_ == 0)
{
uint8_t v_tag_678_; 
lean_dec_ref(v___x_676_);
lean_dec_ref(v_env_672_);
lean_dec(v_declHint_667_);
v_tag_678_ = 0;
struct lean_results_1 _res = {v_msg_666_, v_tag_678_};
return _res;
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v_c_684_; lean_object* v___x_685_; 
v___x_679_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__2);
v___x_680_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__5);
v___x_681_ = l_Lean_Options_empty;
lean_inc_ref(v___x_676_);
v___x_682_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_682_, 0, v___x_676_);
lean_ctor_set(v___x_682_, 1, v___x_679_);
lean_ctor_set(v___x_682_, 2, v___x_680_);
lean_ctor_set(v___x_682_, 3, v___x_681_);
lean_inc(v_declHint_667_);
v___x_683_ = l_Lean_MessageData_ofConstName(v_declHint_667_, v___x_673_);
v_c_684_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_684_, 0, v___x_682_);
lean_ctor_set(v_c_684_, 1, v___x_683_);
v___x_685_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_676_, v_declHint_667_);
lean_dec_ref(v___x_676_);
if (!lean_is_scalar(v___x_685_))
{
lean_object* v_val_693_; lean_object* v___x_694_; lean_object* v_modules_695_; lean_object* v_moduleNames_696_; lean_object* v_mod_697_; uint8_t v___x_710_; 
v_val_693_ = lean_ctor_get(v___x_685_, 0);
lean_inc(v_val_693_);
lean_dec_ref_known(v___x_685_, 1);
v___x_694_ = l_Lean_Environment_header(v_env_672_);
lean_dec_ref(v_env_672_);
v_modules_695_ = lean_ctor_get(v___x_694_, 3);
lean_inc_ref(v_modules_695_);
v_moduleNames_696_ = lean_ctor_get(v___x_694_, 4);
lean_inc_ref(v_moduleNames_696_);
lean_dec_ref(v___x_694_);
v_mod_697_ = lean_array_get(v___x_670_, v_moduleNames_696_, v_val_693_);
lean_dec_ref(v_moduleNames_696_);
v___x_710_ = l_Lean_isPrivateName(v_declHint_667_);
lean_dec(v_declHint_667_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; uint8_t v___x_712_; 
v___x_711_ = lean_array_get_size(v_modules_695_);
v___x_712_ = lean_nat_dec_lt(v_val_693_, v___x_711_);
if (v___x_712_ == 0)
{
lean_dec_ref(v_modules_695_);
lean_dec(v_val_693_);
goto v___jp_698_;
}
else
{
lean_object* v___x_713_; lean_object* v_toImport_714_; uint8_t v_isExported_715_; 
v___x_713_ = lean_array_fget(v_modules_695_, v_val_693_);
lean_dec(v_val_693_);
lean_dec_ref(v_modules_695_);
v_toImport_714_ = lean_ctor_get(v___x_713_, 0);
lean_inc_ref(v_toImport_714_);
lean_dec(v___x_713_);
v_isExported_715_ = lean_ctor_get_uint8(v_toImport_714_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_714_);
if (v_isExported_715_ == 0)
{
goto v___jp_698_;
}
else
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; uint8_t v_tag_729_; 
v___x_716_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__17);
v___x_717_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_716_);
lean_ctor_set(v___x_717_, 1, v_c_684_);
v___x_718_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__19);
v___x_719_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_719_, 0, v___x_717_);
lean_ctor_set(v___x_719_, 1, v___x_718_);
v___x_720_ = l_Lean_MessageData_ofName(v_mod_697_);
lean_inc_ref(v___x_720_);
v___x_721_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_721_, 0, v___x_719_);
lean_ctor_set(v___x_721_, 1, v___x_720_);
v___x_722_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__21);
v___x_723_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_721_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
v___x_724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
lean_ctor_set(v___x_724_, 1, v___x_720_);
v___x_725_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__23);
v___x_726_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_724_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
v___x_727_ = l_Lean_MessageData_note(v___x_726_);
v___x_728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_728_, 0, v_msg_666_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
v_tag_729_ = 0;
struct lean_results_1 _res = {v___x_728_, v_tag_729_};
return _res;
}
}
}
else
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; uint8_t v_tag_740_; 
lean_dec_ref(v_modules_695_);
lean_dec(v_val_693_);
v___x_730_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7);
v___x_731_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_731_, 0, v___x_730_);
lean_ctor_set(v___x_731_, 1, v_c_684_);
v___x_732_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__25);
v___x_733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_733_, 0, v___x_731_);
lean_ctor_set(v___x_733_, 1, v___x_732_);
v___x_734_ = l_Lean_MessageData_ofName(v_mod_697_);
v___x_735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_735_, 0, v___x_733_);
lean_ctor_set(v___x_735_, 1, v___x_734_);
v___x_736_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__27);
v___x_737_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_735_);
lean_ctor_set(v___x_737_, 1, v___x_736_);
v___x_738_ = l_Lean_MessageData_note(v___x_737_);
v___x_739_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_739_, 0, v_msg_666_);
lean_ctor_set(v___x_739_, 1, v___x_738_);
v_tag_740_ = 0;
struct lean_results_1 _res = {v___x_739_, v_tag_740_};
return _res;
}
v___jp_698_:
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; uint8_t v_tag_709_; 
v___x_699_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__11);
v___x_700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_700_, 0, v___x_699_);
lean_ctor_set(v___x_700_, 1, v_c_684_);
v___x_701_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__13);
v___x_702_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_702_, 0, v___x_700_);
lean_ctor_set(v___x_702_, 1, v___x_701_);
v___x_703_ = l_Lean_MessageData_ofName(v_mod_697_);
v___x_704_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_704_, 0, v___x_702_);
lean_ctor_set(v___x_704_, 1, v___x_703_);
v___x_705_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__15);
v___x_706_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_706_, 0, v___x_704_);
lean_ctor_set(v___x_706_, 1, v___x_705_);
v___x_707_ = l_Lean_MessageData_note(v___x_706_);
v___x_708_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_708_, 0, v_msg_666_);
lean_ctor_set(v___x_708_, 1, v___x_707_);
v_tag_709_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_709_};
return _res;
}
}
else
{
lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; uint8_t v_tag_692_; 
lean_dec_ref(v_env_672_);
lean_dec(v_declHint_667_);
v___x_686_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__7);
v___x_687_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_687_, 0, v___x_686_);
lean_ctor_set(v___x_687_, 1, v_c_684_);
v___x_688_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__9);
v___x_689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_689_, 0, v___x_687_);
lean_ctor_set(v___x_689_, 1, v___x_688_);
v___x_690_ = l_Lean_MessageData_note(v___x_689_);
v___x_691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_691_, 0, v_msg_666_);
lean_ctor_set(v___x_691_, 1, v___x_690_);
v_tag_692_ = 0;
struct lean_results_1 _res = {v___x_691_, v_tag_692_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_741_; 
lean_dec_ref(v_env_672_);
lean_dec(v_declHint_667_);
v_tag_741_ = 0;
struct lean_results_1 _res = {v_msg_666_, v_tag_741_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___boxed(lean_object* v_msg_742_, lean_object* v_declHint_743_, lean_object* v___y_744_, lean_object* v___y_745_){
_start:
{
lean_object* v_res_746_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg(v_msg_742_, v_declHint_743_, v___y_744_);
v_res_746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_746_, 0, _res.v0);
}
lean_dec(v___y_744_);
return v_res_746_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29(lean_object* v_msg_747_, lean_object* v_declHint_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_){
_start:
{
lean_object* v___y_758_; uint8_t v___y_759_; lean_object* v___x_760_; lean_object* v___x_761_; uint8_t v_tag_762_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg(v_msg_747_, v_declHint_748_, v___y_756_);
v___y_758_ = _res.v0;
v___y_759_ = _res.v1;
}
v___x_760_ = l_Lean_unknownIdentifierMessageTag;
v___x_761_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_761_, 0, v___x_760_);
lean_ctor_set(v___x_761_, 1, v___y_758_);
v_tag_762_ = 0;
struct lean_results_1 _res = {v___x_761_, v_tag_762_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29___boxed(lean_object* v_msg_763_, lean_object* v_declHint_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_){
_start:
{
lean_object* v_res_774_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29(v_msg_763_, v_declHint_764_, v___y_765_, v___y_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_);
v_res_774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_774_, 0, _res.v0);
}
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
lean_dec(v___y_768_);
lean_dec_ref(v___y_767_);
lean_dec(v___y_766_);
lean_dec(v___y_765_);
return v_res_774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___redArg(lean_object* v_ref_775_, lean_object* v_msg_776_, lean_object* v_declHint_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
lean_object* v___y_787_; uint8_t v___y_788_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29(v_msg_776_, v_declHint_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
v___y_787_ = _res.v0;
v___y_788_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___redArg(v_ref_775_, v___y_787_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___redArg___boxed(lean_object* v_ref_791_, lean_object* v_msg_792_, lean_object* v_declHint_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_){
_start:
{
lean_object* v_res_803_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___redArg(v_ref_791_, v_msg_792_, v_declHint_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
v_res_803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_803_, 0, _res.v0);
}
lean_dec(v___y_801_);
lean_dec_ref(v___y_800_);
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec(v___y_795_);
lean_dec(v___y_794_);
lean_dec(v_ref_791_);
return v_res_803_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__1(void){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_805_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__0));
v___x_806_ = l_Lean_stringToMessageData(v___x_805_);
return v___x_806_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__3(void){
_start:
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__2));
v___x_809_ = l_Lean_stringToMessageData(v___x_808_);
return v___x_809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg(lean_object* v_ref_810_, lean_object* v_constName_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v___x_821_; uint8_t v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_821_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__1);
v___x_822_ = 0;
lean_inc(v_constName_811_);
v___x_823_ = l_Lean_MessageData_ofConstName(v_constName_811_, v___x_822_);
v___x_824_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_821_);
lean_ctor_set(v___x_824_, 1, v___x_823_);
v___x_825_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___closed__3);
v___x_826_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_826_, 0, v___x_824_);
lean_ctor_set(v___x_826_, 1, v___x_825_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___redArg(v_ref_810_, v___x_826_, v_constName_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg___boxed(lean_object* v_ref_829_, lean_object* v_constName_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
lean_object* v_res_840_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg(v_ref_829_, v_constName_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
v_res_840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_840_, 0, _res.v0);
}
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec(v___y_832_);
lean_dec(v___y_831_);
lean_dec(v_ref_829_);
return v_res_840_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___redArg(lean_object* v_constName_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_){
_start:
{
lean_object* v_ref_851_; 
v_ref_851_ = lean_ctor_get(v___y_848_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg(v_ref_851_, v_constName_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___redArg___boxed(lean_object* v_constName_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
lean_object* v_res_864_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___redArg(v_constName_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_);
v_res_864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_864_, 0, _res.v0);
}
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec(v___y_855_);
return v_res_864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18(lean_object* v_constName_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_){
_start:
{
lean_object* v___x_875_; lean_object* v_env_876_; uint8_t v___x_877_; lean_object* v___x_878_; 
v___x_875_ = lean_st_ref_get(v___y_873_);
v_env_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc_ref(v_env_876_);
lean_dec(v___x_875_);
v___x_877_ = 0;
v___x_878_ = l_Lean_Environment_find_x3f(v_env_876_, v_constName_865_, v___x_877_);
lean_dec_ref(v_env_876_);
if (!lean_is_scalar(v___x_878_))
{
lean_object* v_val_881_; uint8_t v_tag_882_; 
lean_dec(v_constName_865_);
v_val_881_ = lean_ctor_get(v___x_878_, 0);
lean_inc(v_val_881_);
lean_dec_ref_known(v___x_878_, 1);
v_tag_882_ = 0;
struct lean_results_1 _res = {v_val_881_, v_tag_882_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___redArg(v_constName_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18___boxed(lean_object* v_constName_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_){
_start:
{
lean_object* v_res_893_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18(v_constName_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_);
v_res_893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_893_, 0, _res.v0);
}
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
lean_dec(v___y_889_);
lean_dec_ref(v___y_888_);
lean_dec(v___y_887_);
lean_dec_ref(v___y_886_);
lean_dec(v___y_885_);
lean_dec(v___y_884_);
return v_res_893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___redArg(lean_object* v_declName_894_, lean_object* v___y_895_){
_start:
{
lean_object* v___x_897_; lean_object* v_env_898_; lean_object* v___x_899_; uint8_t v_tag_900_; 
v___x_897_ = lean_st_ref_get(v___y_895_);
v_env_898_ = lean_ctor_get(v___x_897_, 0);
lean_inc_ref(v_env_898_);
lean_dec(v___x_897_);
v___x_899_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_898_, v_declName_894_);
lean_dec_ref(v_env_898_);
v_tag_900_ = 0;
struct lean_results_1 _res = {v___x_899_, v_tag_900_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___redArg___boxed(lean_object* v_declName_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
lean_object* v_res_904_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___redArg(v_declName_901_, v___y_902_);
v_res_904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_904_, 0, _res.v0);
}
lean_dec(v___y_902_);
return v_res_904_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__0(void){
_start:
{
lean_object* v___x_905_; 
v___x_905_ = l_instMonadEIO___redArg();
return v___x_905_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19(lean_object* v_msg_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v_toApplicative_924_; lean_object* v___x_926_; uint8_t v_isShared_927_; uint8_t v_isSharedCheck_1017_; 
v___x_922_ = lean_obj_once(&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__0, &l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__0_once, _init_l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__0);
v___x_923_ = l_StateRefT_x27_instMonad___redArg(v___x_922_);
v_toApplicative_924_ = lean_ctor_get(v___x_923_, 0);
v_isSharedCheck_1017_ = !lean_is_exclusive(v___x_923_);
if (v_isSharedCheck_1017_ == 0)
{
lean_object* v_unused_1018_; 
v_unused_1018_ = lean_ctor_get(v___x_923_, 1);
lean_dec(v_unused_1018_);
v___x_926_ = v___x_923_;
v_isShared_927_ = v_isSharedCheck_1017_;
goto v_resetjp_925_;
}
else
{
lean_inc(v_toApplicative_924_);
lean_dec(v___x_923_);
v___x_926_ = lean_box(0);
v_isShared_927_ = v_isSharedCheck_1017_;
goto v_resetjp_925_;
}
v_resetjp_925_:
{
lean_object* v_toFunctor_928_; lean_object* v_toSeq_929_; lean_object* v_toSeqLeft_930_; lean_object* v_toSeqRight_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_1015_; 
v_toFunctor_928_ = lean_ctor_get(v_toApplicative_924_, 0);
v_toSeq_929_ = lean_ctor_get(v_toApplicative_924_, 2);
v_toSeqLeft_930_ = lean_ctor_get(v_toApplicative_924_, 3);
v_toSeqRight_931_ = lean_ctor_get(v_toApplicative_924_, 4);
v_isSharedCheck_1015_ = !lean_is_exclusive(v_toApplicative_924_);
if (v_isSharedCheck_1015_ == 0)
{
lean_object* v_unused_1016_; 
v_unused_1016_ = lean_ctor_get(v_toApplicative_924_, 1);
lean_dec(v_unused_1016_);
v___x_933_ = v_toApplicative_924_;
v_isShared_934_ = v_isSharedCheck_1015_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_toSeqRight_931_);
lean_inc(v_toSeqLeft_930_);
lean_inc(v_toSeq_929_);
lean_inc(v_toFunctor_928_);
lean_dec(v_toApplicative_924_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_1015_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v___f_935_; lean_object* v___f_936_; lean_object* v___f_937_; lean_object* v___f_938_; lean_object* v___x_939_; lean_object* v___f_940_; lean_object* v___f_941_; lean_object* v___f_942_; lean_object* v___x_944_; 
v___f_935_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__1));
v___f_936_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__2));
lean_inc_ref(v_toFunctor_928_);
v___f_937_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_937_, 0, v_toFunctor_928_);
v___f_938_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_938_, 0, v_toFunctor_928_);
v___x_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_939_, 0, v___f_937_);
lean_ctor_set(v___x_939_, 1, v___f_938_);
v___f_940_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_940_, 0, v_toSeqRight_931_);
v___f_941_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_941_, 0, v_toSeqLeft_930_);
v___f_942_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_942_, 0, v_toSeq_929_);
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 4, v___f_940_);
lean_ctor_set(v___x_933_, 3, v___f_941_);
lean_ctor_set(v___x_933_, 2, v___f_942_);
lean_ctor_set(v___x_933_, 1, v___f_935_);
lean_ctor_set(v___x_933_, 0, v___x_939_);
v___x_944_ = v___x_933_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___x_939_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v___f_935_);
lean_ctor_set(v_reuseFailAlloc_1014_, 2, v___f_942_);
lean_ctor_set(v_reuseFailAlloc_1014_, 3, v___f_941_);
lean_ctor_set(v_reuseFailAlloc_1014_, 4, v___f_940_);
v___x_944_ = v_reuseFailAlloc_1014_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
lean_object* v___x_946_; 
if (v_isShared_927_ == 0)
{
lean_ctor_set(v___x_926_, 1, v___f_936_);
lean_ctor_set(v___x_926_, 0, v___x_944_);
v___x_946_ = v___x_926_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v___x_944_);
lean_ctor_set(v_reuseFailAlloc_1013_, 1, v___f_936_);
v___x_946_ = v_reuseFailAlloc_1013_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
lean_object* v___x_947_; lean_object* v_toApplicative_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_1011_; 
v___x_947_ = l_StateRefT_x27_instMonad___redArg(v___x_946_);
v_toApplicative_948_ = lean_ctor_get(v___x_947_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v___x_947_);
if (v_isSharedCheck_1011_ == 0)
{
lean_object* v_unused_1012_; 
v_unused_1012_ = lean_ctor_get(v___x_947_, 1);
lean_dec(v_unused_1012_);
v___x_950_ = v___x_947_;
v_isShared_951_ = v_isSharedCheck_1011_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_toApplicative_948_);
lean_dec(v___x_947_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_1011_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v_toFunctor_952_; lean_object* v_toSeq_953_; lean_object* v_toSeqLeft_954_; lean_object* v_toSeqRight_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_1009_; 
v_toFunctor_952_ = lean_ctor_get(v_toApplicative_948_, 0);
v_toSeq_953_ = lean_ctor_get(v_toApplicative_948_, 2);
v_toSeqLeft_954_ = lean_ctor_get(v_toApplicative_948_, 3);
v_toSeqRight_955_ = lean_ctor_get(v_toApplicative_948_, 4);
v_isSharedCheck_1009_ = !lean_is_exclusive(v_toApplicative_948_);
if (v_isSharedCheck_1009_ == 0)
{
lean_object* v_unused_1010_; 
v_unused_1010_ = lean_ctor_get(v_toApplicative_948_, 1);
lean_dec(v_unused_1010_);
v___x_957_ = v_toApplicative_948_;
v_isShared_958_ = v_isSharedCheck_1009_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_toSeqRight_955_);
lean_inc(v_toSeqLeft_954_);
lean_inc(v_toSeq_953_);
lean_inc(v_toFunctor_952_);
lean_dec(v_toApplicative_948_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_1009_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___f_959_; lean_object* v___f_960_; lean_object* v___f_961_; lean_object* v___f_962_; lean_object* v___x_963_; lean_object* v___f_964_; lean_object* v___f_965_; lean_object* v___f_966_; lean_object* v___x_968_; 
v___f_959_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__3));
v___f_960_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__4));
lean_inc_ref(v_toFunctor_952_);
v___f_961_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_961_, 0, v_toFunctor_952_);
v___f_962_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_962_, 0, v_toFunctor_952_);
v___x_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_963_, 0, v___f_961_);
lean_ctor_set(v___x_963_, 1, v___f_962_);
v___f_964_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_964_, 0, v_toSeqRight_955_);
v___f_965_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_965_, 0, v_toSeqLeft_954_);
v___f_966_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_966_, 0, v_toSeq_953_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 4, v___f_964_);
lean_ctor_set(v___x_957_, 3, v___f_965_);
lean_ctor_set(v___x_957_, 2, v___f_966_);
lean_ctor_set(v___x_957_, 1, v___f_959_);
lean_ctor_set(v___x_957_, 0, v___x_963_);
v___x_968_ = v___x_957_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v___x_963_);
lean_ctor_set(v_reuseFailAlloc_1008_, 1, v___f_959_);
lean_ctor_set(v_reuseFailAlloc_1008_, 2, v___f_966_);
lean_ctor_set(v_reuseFailAlloc_1008_, 3, v___f_965_);
lean_ctor_set(v_reuseFailAlloc_1008_, 4, v___f_964_);
v___x_968_ = v_reuseFailAlloc_1008_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
lean_object* v___x_970_; 
if (v_isShared_951_ == 0)
{
lean_ctor_set(v___x_950_, 1, v___f_960_);
lean_ctor_set(v___x_950_, 0, v___x_968_);
v___x_970_ = v___x_950_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_968_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v___f_960_);
v___x_970_ = v_reuseFailAlloc_1007_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
lean_object* v___x_971_; lean_object* v_toApplicative_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_1005_; 
v___x_971_ = l_StateRefT_x27_instMonad___redArg(v___x_970_);
v_toApplicative_972_ = lean_ctor_get(v___x_971_, 0);
v_isSharedCheck_1005_ = !lean_is_exclusive(v___x_971_);
if (v_isSharedCheck_1005_ == 0)
{
lean_object* v_unused_1006_; 
v_unused_1006_ = lean_ctor_get(v___x_971_, 1);
lean_dec(v_unused_1006_);
v___x_974_ = v___x_971_;
v_isShared_975_ = v_isSharedCheck_1005_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_toApplicative_972_);
lean_dec(v___x_971_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_1005_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v_toFunctor_976_; lean_object* v_toSeq_977_; lean_object* v_toSeqLeft_978_; lean_object* v_toSeqRight_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_1003_; 
v_toFunctor_976_ = lean_ctor_get(v_toApplicative_972_, 0);
v_toSeq_977_ = lean_ctor_get(v_toApplicative_972_, 2);
v_toSeqLeft_978_ = lean_ctor_get(v_toApplicative_972_, 3);
v_toSeqRight_979_ = lean_ctor_get(v_toApplicative_972_, 4);
v_isSharedCheck_1003_ = !lean_is_exclusive(v_toApplicative_972_);
if (v_isSharedCheck_1003_ == 0)
{
lean_object* v_unused_1004_; 
v_unused_1004_ = lean_ctor_get(v_toApplicative_972_, 1);
lean_dec(v_unused_1004_);
v___x_981_ = v_toApplicative_972_;
v_isShared_982_ = v_isSharedCheck_1003_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_toSeqRight_979_);
lean_inc(v_toSeqLeft_978_);
lean_inc(v_toSeq_977_);
lean_inc(v_toFunctor_976_);
lean_dec(v_toApplicative_972_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_1003_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___f_983_; lean_object* v___f_984_; lean_object* v___f_985_; lean_object* v___f_986_; lean_object* v___x_987_; lean_object* v___f_988_; lean_object* v___f_989_; lean_object* v___f_990_; lean_object* v___x_992_; 
v___f_983_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__5));
v___f_984_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___closed__6));
lean_inc_ref(v_toFunctor_976_);
v___f_985_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_985_, 0, v_toFunctor_976_);
v___f_986_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_986_, 0, v_toFunctor_976_);
v___x_987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_987_, 0, v___f_985_);
lean_ctor_set(v___x_987_, 1, v___f_986_);
v___f_988_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_988_, 0, v_toSeqRight_979_);
v___f_989_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_989_, 0, v_toSeqLeft_978_);
v___f_990_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_990_, 0, v_toSeq_977_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 4, v___f_988_);
lean_ctor_set(v___x_981_, 3, v___f_989_);
lean_ctor_set(v___x_981_, 2, v___f_990_);
lean_ctor_set(v___x_981_, 1, v___f_983_);
lean_ctor_set(v___x_981_, 0, v___x_987_);
v___x_992_ = v___x_981_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v___f_983_);
lean_ctor_set(v_reuseFailAlloc_1002_, 2, v___f_990_);
lean_ctor_set(v_reuseFailAlloc_1002_, 3, v___f_989_);
lean_ctor_set(v_reuseFailAlloc_1002_, 4, v___f_988_);
v___x_992_ = v_reuseFailAlloc_1002_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
lean_object* v___x_994_; 
if (v_isShared_975_ == 0)
{
lean_ctor_set(v___x_974_, 1, v___f_984_);
lean_ctor_set(v___x_974_, 0, v___x_992_);
v___x_994_ = v___x_974_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_992_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v___f_984_);
v___x_994_ = v_reuseFailAlloc_1001_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_43786__overap_999_; lean_object* v___x_1000_; 
v___x_995_ = l_StateRefT_x27_instMonad___redArg(v___x_994_);
v___x_996_ = l_StateRefT_x27_instMonad___redArg(v___x_995_);
v___x_997_ = l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
v___x_998_ = l_instInhabitedOfMonad___redArg(v___x_996_, v___x_997_);
v___x_43786__overap_999_ = lean_panic_fn_borrowed(v___x_998_, v_msg_912_);
lean_dec(v___x_998_);
lean_inc(v___y_920_);
lean_inc_ref(v___y_919_);
lean_inc(v___y_918_);
lean_inc_ref(v___y_917_);
lean_inc(v___y_916_);
lean_inc_ref(v___y_915_);
lean_inc(v___y_914_);
lean_inc(v___y_913_);
v___x_1000_ = lean_apply_9(v___x_43786__overap_999_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1000_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1000_);
lean_dec_ref(v___x_1000_);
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
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19___boxed(lean_object* v_msg_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v_res_1029_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19(v_msg_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_);
v_res_1029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1029_, 0, _res.v0);
}
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
lean_dec(v___y_1021_);
lean_dec(v___y_1020_);
return v_res_1029_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__3(void){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1033_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__2));
v___x_1034_ = lean_unsigned_to_nat(53u);
v___x_1035_ = lean_unsigned_to_nat(62u);
v___x_1036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__1));
v___x_1037_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__0));
v___x_1038_ = l_mkPanicMessageWithDecl(v___x_1037_, v___x_1036_, v___x_1035_, v___x_1034_, v___x_1033_);
return v___x_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21(size_t v_sz_1039_, size_t v_i_1040_, lean_object* v_bs_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
uint8_t v___x_1051_; 
v___x_1051_ = lean_usize_dec_lt(v_i_1040_, v_sz_1039_);
if (v___x_1051_ == 0)
{
uint8_t v_tag_1052_; 
v_tag_1052_ = 0;
struct lean_results_1 _res = {v_bs_1041_, v_tag_1052_};
return _res;
}
else
{
lean_object* v_v_1053_; lean_object* v___x_1054_; lean_object* v_bs_x27_1055_; lean_object* v_a_1057_; lean_object* v___y_1063_; uint8_t v___y_1064_; 
v_v_1053_ = lean_array_uget(v_bs_1041_, v_i_1040_);
v___x_1054_ = lean_unsigned_to_nat(0u);
v_bs_x27_1055_ = lean_array_uset(v_bs_1041_, v_i_1040_, v___x_1054_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18(v_v_1053_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_);
v___y_1063_ = _res.v0;
v___y_1064_ = _res.v1;
}
if (v___y_1064_ == 0)
{
if (lean_obj_tag(v___y_1063_) == 6)
{
lean_object* v_val_1065_; lean_object* v_numFields_1066_; uint8_t v___x_1067_; lean_object* v___x_1068_; 
v_val_1065_ = lean_ctor_get(v___y_1063_, 0);
lean_inc_ref(v_val_1065_);
lean_dec_ref_known(v___y_1063_, 1);
v_numFields_1066_ = lean_ctor_get(v_val_1065_, 4);
lean_inc(v_numFields_1066_);
lean_dec_ref(v_val_1065_);
v___x_1067_ = 0;
v___x_1068_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1068_, 0, v_numFields_1066_);
lean_ctor_set(v___x_1068_, 1, v___x_1054_);
lean_ctor_set_uint8(v___x_1068_, sizeof(void*)*2, v___x_1067_);
v_a_1057_ = v___x_1068_;
goto v___jp_1056_;
}
else
{
lean_object* v___x_1069_; lean_object* v___y_1070_; uint8_t v___y_1071_; 
lean_dec(v___y_1063_);
v___x_1069_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__19(v___x_1069_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_);
v___y_1070_ = _res.v0;
v___y_1071_ = _res.v1;
}
if (v___y_1071_ == 0)
{
v_a_1057_ = v___y_1070_;
goto v___jp_1056_;
}
else
{
uint8_t v_tag_1072_; 
lean_dec_ref(v_bs_x27_1055_);
v_tag_1072_ = 1;
struct lean_results_1 _res = {v___y_1070_, v_tag_1072_};
return _res;
}
}
}
else
{
uint8_t v_tag_1073_; 
lean_dec_ref(v_bs_x27_1055_);
v_tag_1073_ = 1;
struct lean_results_1 _res = {v___y_1063_, v_tag_1073_};
return _res;
}
v___jp_1056_:
{
size_t v___x_1058_; size_t v___x_1059_; lean_object* v___x_1060_; 
v___x_1058_ = ((size_t)1ULL);
v___x_1059_ = lean_usize_add(v_i_1040_, v___x_1058_);
v___x_1060_ = lean_array_uset(v_bs_x27_1055_, v_i_1040_, v_a_1057_);
v_i_1040_ = v___x_1059_;
v_bs_1041_ = v___x_1060_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21___boxed(lean_object* v_sz_1074_, lean_object* v_i_1075_, lean_object* v_bs_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
size_t v_sz_boxed_1086_; size_t v_i_boxed_1087_; lean_object* v_res_1088_; 
v_sz_boxed_1086_ = lean_unbox_usize(v_sz_1074_);
lean_dec(v_sz_1074_);
v_i_boxed_1087_ = lean_unbox_usize(v_i_1075_);
lean_dec(v_i_1075_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21(v_sz_boxed_1086_, v_i_boxed_1087_, v_bs_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
lean_dec(v___y_1078_);
lean_dec(v___y_1077_);
return v_res_1088_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__0(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1089_ = lean_box(0);
v___x_1090_ = lean_unsigned_to_nat(16u);
v___x_1091_ = lean_mk_array(v___x_1090_, v___x_1089_);
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__1(void){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1092_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__0, &l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__0_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__0);
v___x_1093_ = lean_unsigned_to_nat(0u);
v___x_1094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1093_);
lean_ctor_set(v___x_1094_, 1, v___x_1092_);
return v___x_1094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13(lean_object* v_e_1097_, uint8_t v_alsoCasesOn_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_){
_start:
{
uint8_t v___x_1111_; 
v___x_1111_ = l_Lean_Expr_isApp(v_e_1097_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; uint8_t v_tag_1113_; 
v___x_1112_ = lean_box(0);
v_tag_1113_ = 0;
struct lean_results_1 _res = {v___x_1112_, v_tag_1113_};
return _res;
}
else
{
lean_object* v___x_1114_; 
v___x_1114_ = l_Lean_Expr_getAppFn(v_e_1097_);
if (lean_ptr_tag(v___x_1114_) == 4)
{
lean_object* v_declName_1115_; lean_object* v_us_1116_; lean_object* v___x_1117_; lean_object* v___y_1118_; uint8_t v___y_1119_; 
v_declName_1115_ = lean_ctor_get(v___x_1114_, 0);
lean_inc_n(v_declName_1115_, 2);
v_us_1116_ = lean_ctor_get(v___x_1114_, 1);
lean_inc(v_us_1116_);
lean_dec_ref_known(v___x_1114_, 2);
v___x_1117_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___redArg(v_declName_1115_, v___y_1106_);
v___y_1118_ = _res.v0;
v___y_1119_ = _res.v1;
}
if (lean_obj_tag(v___y_1118_) == 1)
{
lean_object* v_val_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1154_; 
v_val_1120_ = lean_ctor_get(v___y_1118_, 0);
v_isSharedCheck_1154_ = !lean_is_exclusive(v___y_1118_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1122_ = v___y_1118_;
v_isShared_1123_ = v_isSharedCheck_1154_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_val_1120_);
lean_dec(v___y_1118_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1154_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1124_ = l_Lean_Expr_getAppNumArgs(v_e_1097_);
v___x_1125_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1124_, v_e_1097_);
lean_dec(v___x_1124_);
v___x_1126_ = lean_array_get_size(v___x_1125_);
v___x_1127_ = l_Lean_Meta_Match_MatcherInfo_arity(v_val_1120_);
v___x_1128_ = lean_nat_dec_lt(v___x_1126_, v___x_1127_);
lean_dec(v___x_1127_);
if (v___x_1128_ == 0)
{
lean_object* v_numParams_1129_; lean_object* v_numDiscrs_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
v_numParams_1129_ = lean_ctor_get(v_val_1120_, 0);
v_numDiscrs_1130_ = lean_ctor_get(v_val_1120_, 1);
v___x_1131_ = lean_array_mk(v_us_1116_);
v___x_1132_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_1129_);
v___x_1133_ = l_Array_extract___redArg(v___x_1125_, v___x_1132_, v_numParams_1129_);
v___x_1134_ = l_Lean_Meta_Match_MatcherInfo_getMotivePos(v_val_1120_);
v___x_1135_ = lean_array_get(v___x_1117_, v___x_1125_, v___x_1134_);
lean_dec(v___x_1134_);
v___x_1136_ = lean_unsigned_to_nat(1u);
v___x_1137_ = lean_nat_add(v_numParams_1129_, v___x_1136_);
v___x_1138_ = lean_nat_add(v___x_1137_, v_numDiscrs_1130_);
lean_inc(v___x_1138_);
lean_inc_ref_n(v___x_1125_, 2);
v___x_1139_ = l_Array_toSubarray___redArg(v___x_1125_, v___x_1137_, v___x_1138_);
v___x_1140_ = l_Subarray_copy___redArg(v___x_1139_);
v___x_1141_ = l_Lean_Meta_Match_MatcherInfo_numAlts(v_val_1120_);
v___x_1142_ = lean_nat_add(v___x_1138_, v___x_1141_);
lean_dec(v___x_1141_);
lean_inc(v___x_1142_);
v___x_1143_ = l_Array_toSubarray___redArg(v___x_1125_, v___x_1138_, v___x_1142_);
v___x_1144_ = l_Subarray_copy___redArg(v___x_1143_);
v___x_1145_ = l_Array_toSubarray___redArg(v___x_1125_, v___x_1142_, v___x_1126_);
v___x_1146_ = l_Subarray_copy___redArg(v___x_1145_);
v___x_1147_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1147_, 0, v_val_1120_);
lean_ctor_set(v___x_1147_, 1, v_declName_1115_);
lean_ctor_set(v___x_1147_, 2, v___x_1131_);
lean_ctor_set(v___x_1147_, 3, v___x_1133_);
lean_ctor_set(v___x_1147_, 4, v___x_1135_);
lean_ctor_set(v___x_1147_, 5, v___x_1140_);
lean_ctor_set(v___x_1147_, 6, v___x_1144_);
lean_ctor_set(v___x_1147_, 7, v___x_1146_);
if (v_isShared_1123_ == 0)
{
lean_ctor_set(v___x_1122_, 0, v___x_1147_);
v___x_1149_ = v___x_1122_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1147_);
v___x_1149_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
uint8_t v_tag_1150_; 
v_tag_1150_ = 0;
struct lean_results_1 _res = {v___x_1149_, v_tag_1150_};
return _res;
}
}
else
{
lean_object* v___x_1152_; uint8_t v_tag_1153_; 
lean_dec_ref(v___x_1125_);
lean_del_object(v___x_1122_);
lean_dec(v_val_1120_);
lean_dec(v_us_1116_);
lean_dec(v_declName_1115_);
v___x_1152_ = lean_box(0);
v_tag_1153_ = 0;
struct lean_results_1 _res = {v___x_1152_, v_tag_1153_};
return _res;
}
}
}
else
{
lean_object* v___x_1155_; 
lean_dec(v___y_1118_);
v___x_1155_ = lean_st_ref_get(v___y_1106_);
if (v_alsoCasesOn_1098_ == 0)
{
lean_dec(v___x_1155_);
lean_dec(v_us_1116_);
lean_dec(v_declName_1115_);
goto v___jp_1108_;
}
else
{
lean_object* v_env_1156_; uint8_t v___x_1157_; 
v_env_1156_ = lean_ctor_get(v___x_1155_, 0);
lean_inc_ref(v_env_1156_);
lean_dec(v___x_1155_);
lean_inc(v_declName_1115_);
v___x_1157_ = l_Lean_isCasesOnRecursor(v_env_1156_, v_declName_1115_);
lean_dec_ref(v_env_1156_);
if (v___x_1157_ == 0)
{
lean_dec(v_us_1116_);
lean_dec(v_declName_1115_);
goto v___jp_1108_;
}
else
{
lean_object* v_indName_1158_; lean_object* v___y_1159_; uint8_t v___y_1160_; 
v_indName_1158_ = l_Lean_Name_getPrefix(v_declName_1115_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18(v_indName_1158_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_);
v___y_1159_ = _res.v0;
v___y_1160_ = _res.v1;
}
if (v___y_1160_ == 0)
{
if (lean_obj_tag(v___y_1159_) == 5)
{
lean_object* v_val_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1226_; 
v_val_1161_ = lean_ctor_get(v___y_1159_, 0);
v_isSharedCheck_1226_ = !lean_is_exclusive(v___y_1159_);
if (v_isSharedCheck_1226_ == 0)
{
v___x_1163_ = v___y_1159_;
v_isShared_1164_ = v_isSharedCheck_1226_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_val_1161_);
lean_dec(v___y_1159_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1226_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v_toConstantVal_1165_; lean_object* v_numParams_1166_; lean_object* v_numIndices_1167_; lean_object* v_ctors_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v_toConstantVal_1165_ = lean_ctor_get(v_val_1161_, 0);
lean_inc_ref(v_toConstantVal_1165_);
v_numParams_1166_ = lean_ctor_get(v_val_1161_, 1);
lean_inc(v_numParams_1166_);
v_numIndices_1167_ = lean_ctor_get(v_val_1161_, 2);
lean_inc(v_numIndices_1167_);
v_ctors_1168_ = lean_ctor_get(v_val_1161_, 4);
lean_inc(v_ctors_1168_);
v___x_1169_ = l_Lean_Expr_getAppNumArgs(v_e_1097_);
v___x_1170_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1169_, v_e_1097_);
lean_dec(v___x_1169_);
v___x_1171_ = lean_unsigned_to_nat(1u);
v___x_1172_ = lean_nat_add(v_numParams_1166_, v___x_1171_);
v___x_1173_ = lean_nat_add(v___x_1172_, v_numIndices_1167_);
v___x_1174_ = lean_nat_add(v___x_1173_, v___x_1171_);
lean_dec(v___x_1173_);
v___x_1175_ = l_Lean_InductiveVal_numCtors(v_val_1161_);
lean_dec_ref(v_val_1161_);
v___x_1176_ = lean_nat_add(v___x_1174_, v___x_1175_);
lean_dec(v___x_1175_);
v___x_1177_ = lean_array_get_size(v___x_1170_);
v___x_1178_ = lean_nat_dec_le(v___x_1176_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; uint8_t v_tag_1180_; 
lean_dec(v___x_1176_);
lean_dec(v___x_1174_);
lean_dec(v___x_1172_);
lean_dec_ref(v___x_1170_);
lean_dec(v_ctors_1168_);
lean_dec(v_numIndices_1167_);
lean_dec(v_numParams_1166_);
lean_dec_ref(v_toConstantVal_1165_);
lean_del_object(v___x_1163_);
lean_dec(v_us_1116_);
lean_dec(v_declName_1115_);
v___x_1179_ = lean_box(0);
v_tag_1180_ = 0;
struct lean_results_1 _res = {v___x_1179_, v_tag_1180_};
return _res;
}
else
{
lean_object* v___x_1181_; lean_object* v_params_1182_; lean_object* v_motive_1183_; lean_object* v_discrs_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v_discrInfos_1187_; lean_object* v_alts_1188_; lean_object* v___y_1190_; lean_object* v___y_1191_; lean_object* v_lower_1217_; lean_object* v_upper_1218_; uint8_t v___x_1225_; 
v___x_1181_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_1166_);
lean_inc_ref_n(v___x_1170_, 3);
v_params_1182_ = l_Array_toSubarray___redArg(v___x_1170_, v___x_1181_, v_numParams_1166_);
v_motive_1183_ = lean_array_get(v___x_1117_, v___x_1170_, v_numParams_1166_);
lean_dec(v_numParams_1166_);
lean_inc(v___x_1174_);
v_discrs_1184_ = l_Array_toSubarray___redArg(v___x_1170_, v___x_1172_, v___x_1174_);
v___x_1185_ = lean_nat_add(v_numIndices_1167_, v___x_1171_);
lean_dec(v_numIndices_1167_);
v___x_1186_ = lean_box(0);
v_discrInfos_1187_ = lean_mk_array(v___x_1185_, v___x_1186_);
lean_inc(v___x_1176_);
v_alts_1188_ = l_Array_toSubarray___redArg(v___x_1170_, v___x_1174_, v___x_1176_);
v___x_1225_ = lean_nat_dec_le(v___x_1176_, v___x_1181_);
if (v___x_1225_ == 0)
{
v_lower_1217_ = v___x_1176_;
v_upper_1218_ = v___x_1177_;
goto v___jp_1216_;
}
else
{
lean_dec(v___x_1176_);
v_lower_1217_ = v___x_1181_;
v_upper_1218_ = v___x_1177_;
goto v___jp_1216_;
}
v___jp_1189_:
{
lean_object* v___x_1192_; size_t v_sz_1193_; size_t v___x_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; 
v___x_1192_ = lean_array_mk(v_ctors_1168_);
v_sz_1193_ = lean_array_size(v___x_1192_);
v___x_1194_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__21(v_sz_1193_, v___x_1194_, v___x_1192_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
if (v___y_1196_ == 0)
{
lean_object* v_start_1197_; lean_object* v_stop_1198_; lean_object* v_start_1199_; lean_object* v_stop_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1212_; 
v_start_1197_ = lean_ctor_get(v_params_1182_, 1);
v_stop_1198_ = lean_ctor_get(v_params_1182_, 2);
v_start_1199_ = lean_ctor_get(v_discrs_1184_, 1);
v_stop_1200_ = lean_ctor_get(v_discrs_1184_, 2);
v___x_1201_ = lean_nat_sub(v_stop_1198_, v_start_1197_);
v___x_1202_ = lean_nat_sub(v_stop_1200_, v_start_1199_);
v___x_1203_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__1, &l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__1_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__1);
v___x_1204_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1201_);
lean_ctor_set(v___x_1204_, 1, v___x_1202_);
lean_ctor_set(v___x_1204_, 2, v___y_1195_);
lean_ctor_set(v___x_1204_, 3, v___y_1191_);
lean_ctor_set(v___x_1204_, 4, v_discrInfos_1187_);
lean_ctor_set(v___x_1204_, 5, v___x_1203_);
v___x_1205_ = lean_array_mk(v_us_1116_);
v___x_1206_ = l_Subarray_copy___redArg(v_params_1182_);
v___x_1207_ = l_Subarray_copy___redArg(v_discrs_1184_);
v___x_1208_ = l_Subarray_copy___redArg(v_alts_1188_);
v___x_1209_ = l_Subarray_copy___redArg(v___y_1190_);
v___x_1210_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1204_);
lean_ctor_set(v___x_1210_, 1, v_declName_1115_);
lean_ctor_set(v___x_1210_, 2, v___x_1205_);
lean_ctor_set(v___x_1210_, 3, v___x_1206_);
lean_ctor_set(v___x_1210_, 4, v_motive_1183_);
lean_ctor_set(v___x_1210_, 5, v___x_1207_);
lean_ctor_set(v___x_1210_, 6, v___x_1208_);
lean_ctor_set(v___x_1210_, 7, v___x_1209_);
if (v_isShared_1164_ == 0)
{
lean_ctor_set_tag(v___x_1163_, 1);
lean_ctor_set(v___x_1163_, 0, v___x_1210_);
v___x_1212_ = v___x_1163_;
goto v_reusejp_1211_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v___x_1210_);
v___x_1212_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1211_;
}
v_reusejp_1211_:
{
uint8_t v_tag_1213_; 
v_tag_1213_ = 0;
struct lean_results_1 _res = {v___x_1212_, v_tag_1213_};
return _res;
}
}
else
{
uint8_t v_tag_1215_; 
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec_ref(v_alts_1188_);
lean_dec_ref(v_discrInfos_1187_);
lean_dec_ref(v_discrs_1184_);
lean_dec(v_motive_1183_);
lean_dec_ref(v_params_1182_);
lean_del_object(v___x_1163_);
lean_dec(v_us_1116_);
lean_dec(v_declName_1115_);
v_tag_1215_ = 1;
struct lean_results_1 _res = {v___y_1195_, v_tag_1215_};
return _res;
}
}
v___jp_1216_:
{
lean_object* v_levelParams_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; uint8_t v___x_1223_; 
v_levelParams_1219_ = lean_ctor_get(v_toConstantVal_1165_, 1);
lean_inc(v_levelParams_1219_);
lean_dec_ref(v_toConstantVal_1165_);
v___x_1220_ = l_Array_toSubarray___redArg(v___x_1170_, v_lower_1217_, v_upper_1218_);
v___x_1221_ = l_List_lengthTR___redArg(v_levelParams_1219_);
lean_dec(v_levelParams_1219_);
v___x_1222_ = l_List_lengthTR___redArg(v_us_1116_);
v___x_1223_ = lean_nat_dec_eq(v___x_1221_, v___x_1222_);
lean_dec(v___x_1222_);
lean_dec(v___x_1221_);
if (v___x_1223_ == 0)
{
lean_object* v___x_1224_; 
v___x_1224_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___closed__2));
v___y_1190_ = v___x_1220_;
v___y_1191_ = v___x_1224_;
goto v___jp_1189_;
}
else
{
v___y_1190_ = v___x_1220_;
v___y_1191_ = v___x_1186_;
goto v___jp_1189_;
}
}
}
}
}
else
{
lean_object* v___x_1227_; uint8_t v_tag_1228_; 
lean_dec(v___y_1159_);
lean_dec(v_us_1116_);
lean_dec(v_declName_1115_);
v___x_1227_ = lean_box(0);
v_tag_1228_ = 0;
struct lean_results_1 _res = {v___x_1227_, v_tag_1228_};
return _res;
}
}
else
{
uint8_t v_tag_1229_; 
lean_dec(v_us_1116_);
lean_dec(v_declName_1115_);
v_tag_1229_ = 1;
struct lean_results_1 _res = {v___y_1159_, v_tag_1229_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1114_);
goto v___jp_1108_;
}
}
v___jp_1108_:
{
lean_object* v___x_1109_; uint8_t v_tag_1110_; 
v___x_1109_ = lean_box(0);
v_tag_1110_ = 0;
struct lean_results_1 _res = {v___x_1109_, v_tag_1110_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13___boxed(lean_object* v_e_1230_, lean_object* v_alsoCasesOn_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
uint8_t v_alsoCasesOn_boxed_1241_; lean_object* v_res_1242_; 
v_alsoCasesOn_boxed_1241_ = lean_unbox(v_alsoCasesOn_1231_);
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13(v_e_1230_, v_alsoCasesOn_boxed_1241_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
v_res_1242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1242_, 0, _res.v0);
}
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec(v___y_1232_);
lean_dec_ref(v_e_1230_);
return v_res_1242_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg___lam__0(lean_object* v_k_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v_b_1248_, lean_object* v_c_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
lean_object* v___x_1255_; 
lean_inc(v___y_1253_);
lean_inc_ref(v___y_1252_);
lean_inc(v___y_1251_);
lean_inc_ref(v___y_1250_);
lean_inc(v___y_1247_);
lean_inc_ref(v___y_1246_);
lean_inc(v___y_1245_);
lean_inc(v___y_1244_);
v___x_1255_ = lean_apply_11(v_k_1243_, v_b_1248_, v_c_1249_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1255_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1255_);
lean_dec_ref(v___x_1255_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg___lam__0___boxed(lean_object* v_k_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v_b_1261_, lean_object* v_c_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_){
_start:
{
lean_object* v_res_1268_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg___lam__0(v_k_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v_b_1261_, v_c_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_);
v_res_1268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1268_, 0, _res.v0);
}
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
lean_dec(v___y_1258_);
lean_dec(v___y_1257_);
return v_res_1268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg(lean_object* v_e_1269_, lean_object* v_maxFVars_1270_, lean_object* v_k_1271_, uint8_t v_cleanupAnnotations_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
lean_object* v___f_1282_; uint8_t v___x_1283_; uint8_t v___x_1284_; lean_object* v___x_1285_; lean_object* v___y_1286_; uint8_t v___y_1287_; 
lean_inc(v___y_1276_);
lean_inc_ref(v___y_1275_);
lean_inc(v___y_1274_);
lean_inc(v___y_1273_);
v___f_1282_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg___lam__0___boxed), 12, 5);
lean_closure_set(v___f_1282_, 0, v_k_1271_);
lean_closure_set(v___f_1282_, 1, v___y_1273_);
lean_closure_set(v___f_1282_, 2, v___y_1274_);
lean_closure_set(v___f_1282_, 3, v___y_1275_);
lean_closure_set(v___f_1282_, 4, v___y_1276_);
v___x_1283_ = 1;
v___x_1284_ = 0;
v___x_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1285_, 0, v_maxFVars_1270_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_1269_, v___x_1283_, v___x_1284_, v___x_1283_, v___x_1284_, v___x_1285_, v___f_1282_, v_cleanupAnnotations_1272_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v___y_1286_ = _res.v0;
v___y_1287_ = _res.v1;
}
lean_dec_ref_known(v___x_1285_, 1);
if (v___y_1287_ == 0)
{
struct lean_results_1 _res = {v___y_1286_, v___y_1287_};
return _res;
}
else
{
uint8_t v_tag_1288_; 
v_tag_1288_ = 1;
struct lean_results_1 _res = {v___y_1286_, v_tag_1288_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg___boxed(lean_object* v_e_1289_, lean_object* v_maxFVars_1290_, lean_object* v_k_1291_, lean_object* v_cleanupAnnotations_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1302_; lean_object* v_res_1303_; 
v_cleanupAnnotations_boxed_1302_ = lean_unbox(v_cleanupAnnotations_1292_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg(v_e_1289_, v_maxFVars_1290_, v_k_1291_, v_cleanupAnnotations_boxed_1302_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec(v___y_1293_);
return v_res_1303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___lam__0(lean_object* v_k_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v_b_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v___x_1315_; 
lean_inc(v___y_1313_);
lean_inc_ref(v___y_1312_);
lean_inc(v___y_1311_);
lean_inc_ref(v___y_1310_);
lean_inc(v___y_1308_);
lean_inc_ref(v___y_1307_);
lean_inc(v___y_1306_);
lean_inc(v___y_1305_);
v___x_1315_ = lean_apply_10(v_k_1304_, v_b_1309_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1315_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1315_);
lean_dec_ref(v___x_1315_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___lam__0___boxed(lean_object* v_k_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v_b_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___lam__0(v_k_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v_b_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
lean_dec(v___y_1318_);
lean_dec(v___y_1317_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___redArg(lean_object* v_name_1328_, lean_object* v_type_1329_, lean_object* v_val_1330_, lean_object* v_k_1331_, uint8_t v_nondep_1332_, uint8_t v_kind_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_){
_start:
{
lean_object* v___f_1343_; lean_object* v___y_1344_; uint8_t v___y_1345_; 
lean_inc(v___y_1337_);
lean_inc_ref(v___y_1336_);
lean_inc(v___y_1335_);
lean_inc(v___y_1334_);
v___f_1343_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_1343_, 0, v_k_1331_);
lean_closure_set(v___f_1343_, 1, v___y_1334_);
lean_closure_set(v___f_1343_, 2, v___y_1335_);
lean_closure_set(v___f_1343_, 3, v___y_1336_);
lean_closure_set(v___f_1343_, 4, v___y_1337_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1328_, v_type_1329_, v_val_1330_, v___f_1343_, v_nondep_1332_, v_kind_1333_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
struct lean_results_1 _res = {v___y_1344_, v___y_1345_};
return _res;
}
else
{
uint8_t v_tag_1346_; 
v_tag_1346_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1346_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___redArg___boxed(lean_object* v_name_1347_, lean_object* v_type_1348_, lean_object* v_val_1349_, lean_object* v_k_1350_, lean_object* v_nondep_1351_, lean_object* v_kind_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
uint8_t v_nondep_boxed_1362_; uint8_t v_kind_boxed_1363_; lean_object* v_res_1364_; 
v_nondep_boxed_1362_ = lean_unbox(v_nondep_1351_);
v_kind_boxed_1363_ = lean_unbox(v_kind_1352_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___redArg(v_name_1347_, v_type_1348_, v_val_1349_, v_k_1350_, v_nondep_boxed_1362_, v_kind_boxed_1363_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v_res_1364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1364_, 0, _res.v0);
}
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec(v___y_1353_);
return v_res_1364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11___lam__0(lean_object* v_k_1365_, uint8_t v_usedLetOnly_1366_, lean_object* v_x_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_){
_start:
{
lean_object* v___x_1377_; 
lean_inc(v___y_1375_);
lean_inc_ref(v___y_1374_);
lean_inc(v___y_1373_);
lean_inc_ref(v___y_1372_);
lean_inc(v___y_1371_);
lean_inc_ref(v___y_1370_);
lean_inc(v___y_1369_);
lean_inc(v___y_1368_);
lean_inc_ref(v_x_1367_);
v___x_1377_ = lean_apply_10(v_k_1365_, v_x_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, lean_box(0));
if (lean_ptr_tag(v___x_1377_) == 0)
{
lean_object* v_a_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; uint8_t v___x_1382_; uint8_t v___x_1383_; lean_object* v___y_1384_; uint8_t v___y_1385_; 
v_a_1378_ = lean_ctor_get(v___x_1377_, 0);
lean_inc(v_a_1378_);
lean_dec_ref_known(v___x_1377_, 1);
v___x_1379_ = lean_unsigned_to_nat(1u);
v___x_1380_ = lean_mk_empty_array_with_capacity(v___x_1379_);
v___x_1381_ = lean_array_push(v___x_1380_, v_x_1367_);
v___x_1382_ = 0;
v___x_1383_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v___x_1381_, v_a_1378_, v_usedLetOnly_1366_, v___x_1382_, v___x_1383_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
v___y_1384_ = _res.v0;
v___y_1385_ = _res.v1;
}
lean_dec_ref(v___x_1381_);
struct lean_results_1 _res = {v___y_1384_, v___y_1385_};
return _res;
}
else
{
lean_dec_ref(v_x_1367_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1377_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1377_);
lean_dec_ref(v___x_1377_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11___lam__0___boxed(lean_object* v_k_1386_, lean_object* v_usedLetOnly_1387_, lean_object* v_x_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
uint8_t v_usedLetOnly_boxed_1398_; lean_object* v_res_1399_; 
v_usedLetOnly_boxed_1398_ = lean_unbox(v_usedLetOnly_1387_);
{
struct lean_results_1 _res = l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11___lam__0(v_k_1386_, v_usedLetOnly_boxed_1398_, v_x_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_);
v_res_1399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1399_, 0, _res.v0);
}
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
lean_dec(v___y_1389_);
return v_res_1399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11(lean_object* v_name_1400_, lean_object* v_type_1401_, lean_object* v_val_1402_, lean_object* v_k_1403_, uint8_t v_nondep_1404_, uint8_t v_kind_1405_, uint8_t v_usedLetOnly_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_){
_start:
{
lean_object* v___x_1416_; lean_object* v___f_1417_; 
v___x_1416_ = lean_box(v_usedLetOnly_1406_);
v___f_1417_ = lean_alloc_closure((void*)(l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11___lam__0___boxed), 12, 2);
lean_closure_set(v___f_1417_, 0, v_k_1403_);
lean_closure_set(v___f_1417_, 1, v___x_1416_);
return l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___redArg(v_name_1400_, v_type_1401_, v_val_1402_, v___f_1417_, v_nondep_1404_, v_kind_1405_, v___y_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11___boxed(lean_object* v_name_1420_, lean_object* v_type_1421_, lean_object* v_val_1422_, lean_object* v_k_1423_, lean_object* v_nondep_1424_, lean_object* v_kind_1425_, lean_object* v_usedLetOnly_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
uint8_t v_nondep_boxed_1436_; uint8_t v_kind_boxed_1437_; uint8_t v_usedLetOnly_boxed_1438_; lean_object* v_res_1439_; 
v_nondep_boxed_1436_ = lean_unbox(v_nondep_1424_);
v_kind_boxed_1437_ = lean_unbox(v_kind_1425_);
v_usedLetOnly_boxed_1438_ = lean_unbox(v_usedLetOnly_1426_);
{
struct lean_results_1 _res = l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11(v_name_1420_, v_type_1421_, v_val_1422_, v_k_1423_, v_nondep_boxed_1436_, v_kind_boxed_1437_, v_usedLetOnly_boxed_1438_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
v_res_1439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1439_, 0, _res.v0);
}
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
lean_dec(v___y_1430_);
lean_dec_ref(v___y_1429_);
lean_dec(v___y_1428_);
lean_dec(v___y_1427_);
return v_res_1439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg(lean_object* v_name_1440_, uint8_t v_bi_1441_, lean_object* v_type_1442_, lean_object* v_k_1443_, uint8_t v_kind_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
lean_object* v___f_1454_; lean_object* v___y_1455_; uint8_t v___y_1456_; 
lean_inc(v___y_1448_);
lean_inc_ref(v___y_1447_);
lean_inc(v___y_1446_);
lean_inc(v___y_1445_);
v___f_1454_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_1454_, 0, v_k_1443_);
lean_closure_set(v___f_1454_, 1, v___y_1445_);
lean_closure_set(v___f_1454_, 2, v___y_1446_);
lean_closure_set(v___f_1454_, 3, v___y_1447_);
lean_closure_set(v___f_1454_, 4, v___y_1448_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1440_, v_bi_1441_, v_type_1442_, v___f_1454_, v_kind_1444_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
v___y_1455_ = _res.v0;
v___y_1456_ = _res.v1;
}
if (v___y_1456_ == 0)
{
struct lean_results_1 _res = {v___y_1455_, v___y_1456_};
return _res;
}
else
{
uint8_t v_tag_1457_; 
v_tag_1457_ = 1;
struct lean_results_1 _res = {v___y_1455_, v_tag_1457_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg___boxed(lean_object* v_name_1458_, lean_object* v_bi_1459_, lean_object* v_type_1460_, lean_object* v_k_1461_, lean_object* v_kind_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
uint8_t v_bi_boxed_1472_; uint8_t v_kind_boxed_1473_; lean_object* v_res_1474_; 
v_bi_boxed_1472_ = lean_unbox(v_bi_1459_);
v_kind_boxed_1473_ = lean_unbox(v_kind_1462_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg(v_name_1458_, v_bi_boxed_1472_, v_type_1460_, v_k_1461_, v_kind_boxed_1473_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
v_res_1474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1474_, 0, _res.v0);
}
lean_dec(v___y_1470_);
lean_dec_ref(v___y_1469_);
lean_dec(v___y_1468_);
lean_dec_ref(v___y_1467_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v___y_1464_);
lean_dec(v___y_1463_);
return v_res_1474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg___lam__0(lean_object* v_k_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v___x_1485_; 
lean_inc(v___y_1479_);
lean_inc_ref(v___y_1478_);
lean_inc(v___y_1477_);
lean_inc(v___y_1476_);
v___x_1485_ = lean_apply_9(v_k_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1485_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1485_);
lean_dec_ref(v___x_1485_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg___lam__0___boxed(lean_object* v_k_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_){
_start:
{
lean_object* v_res_1496_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg___lam__0(v_k_1486_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_);
v_res_1496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1496_, 0, _res.v0);
}
lean_dec(v___y_1490_);
lean_dec_ref(v___y_1489_);
lean_dec(v___y_1488_);
lean_dec(v___y_1487_);
return v_res_1496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg(lean_object* v_k_1497_, uint8_t v_allowLevelAssignments_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_){
_start:
{
lean_object* v___f_1508_; lean_object* v___y_1509_; uint8_t v___y_1510_; 
lean_inc(v___y_1502_);
lean_inc_ref(v___y_1501_);
lean_inc(v___y_1500_);
lean_inc(v___y_1499_);
v___f_1508_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_1508_, 0, v_k_1497_);
lean_closure_set(v___f_1508_, 1, v___y_1499_);
lean_closure_set(v___f_1508_, 2, v___y_1500_);
lean_closure_set(v___f_1508_, 3, v___y_1501_);
lean_closure_set(v___f_1508_, 4, v___y_1502_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_1498_, v___f_1508_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
v___y_1509_ = _res.v0;
v___y_1510_ = _res.v1;
}
if (v___y_1510_ == 0)
{
struct lean_results_1 _res = {v___y_1509_, v___y_1510_};
return _res;
}
else
{
uint8_t v_tag_1511_; 
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___y_1509_, v_tag_1511_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg___boxed(lean_object* v_k_1512_, lean_object* v_allowLevelAssignments_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1523_; lean_object* v_res_1524_; 
v_allowLevelAssignments_boxed_1523_ = lean_unbox(v_allowLevelAssignments_1513_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg(v_k_1512_, v_allowLevelAssignments_boxed_1523_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v_res_1524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1524_, 0, _res.v0);
}
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1515_);
lean_dec(v___y_1514_);
return v_res_1524_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___redArg(lean_object* v_a_1525_, lean_object* v_x_1526_){
_start:
{
if (!lean_is_scalar(v_x_1526_))
{
lean_object* v_key_1528_; lean_object* v_value_1529_; lean_object* v_tail_1530_; uint8_t v___x_1531_; 
v_key_1528_ = lean_ctor_get(v_x_1526_, 0);
v_value_1529_ = lean_ctor_get(v_x_1526_, 1);
v_tail_1530_ = lean_ctor_get(v_x_1526_, 2);
v___x_1531_ = lean_expr_eqv(v_key_1528_, v_a_1525_);
if (v___x_1531_ == 0)
{
v_x_1526_ = v_tail_1530_;
goto _start;
}
else
{
lean_object* v___x_1533_; 
lean_inc(v_value_1529_);
v___x_1533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1533_, 0, v_value_1529_);
return v___x_1533_;
}
}
else
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_box(0);
return v___x_1527_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___redArg___boxed(lean_object* v_a_1534_, lean_object* v_x_1535_){
_start:
{
lean_object* v_res_1536_; 
v_res_1536_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___redArg(v_a_1534_, v_x_1535_);
lean_dec(v_x_1535_);
lean_dec_ref(v_a_1534_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___redArg(lean_object* v_m_1537_, lean_object* v_a_1538_){
_start:
{
lean_object* v_buckets_1539_; lean_object* v___x_1540_; uint64_t v___x_1541_; uint64_t v___x_1542_; uint64_t v___x_1543_; uint64_t v_fold_1544_; uint64_t v___x_1545_; uint64_t v___x_1546_; uint64_t v___x_1547_; size_t v___x_1548_; size_t v___x_1549_; size_t v___x_1550_; size_t v___x_1551_; size_t v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; 
v_buckets_1539_ = lean_ctor_get(v_m_1537_, 1);
v___x_1540_ = lean_array_get_size(v_buckets_1539_);
v___x_1541_ = l_Lean_Expr_hash(v_a_1538_);
v___x_1542_ = 32ULL;
v___x_1543_ = lean_uint64_shift_right(v___x_1541_, v___x_1542_);
v_fold_1544_ = lean_uint64_xor(v___x_1541_, v___x_1543_);
v___x_1545_ = 16ULL;
v___x_1546_ = lean_uint64_shift_right(v_fold_1544_, v___x_1545_);
v___x_1547_ = lean_uint64_xor(v_fold_1544_, v___x_1546_);
v___x_1548_ = lean_uint64_to_usize(v___x_1547_);
v___x_1549_ = lean_usize_of_nat(v___x_1540_);
v___x_1550_ = ((size_t)1ULL);
v___x_1551_ = lean_usize_sub(v___x_1549_, v___x_1550_);
v___x_1552_ = lean_usize_land(v___x_1548_, v___x_1551_);
v___x_1553_ = lean_array_uget_borrowed(v_buckets_1539_, v___x_1552_);
v___x_1554_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___redArg(v_a_1538_, v___x_1553_);
return v___x_1554_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___redArg___boxed(lean_object* v_m_1555_, lean_object* v_a_1556_){
_start:
{
lean_object* v_res_1557_; 
v_res_1557_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___redArg(v_m_1555_, v_a_1556_);
lean_dec_ref(v_a_1556_);
lean_dec_ref(v_m_1555_);
return v_res_1557_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__5(lean_object* v_opts_1558_, lean_object* v_opt_1559_){
_start:
{
lean_object* v_name_1560_; lean_object* v_defValue_1561_; lean_object* v_map_1562_; lean_object* v___x_1563_; 
v_name_1560_ = lean_ctor_get(v_opt_1559_, 0);
v_defValue_1561_ = lean_ctor_get(v_opt_1559_, 1);
v_map_1562_ = lean_ctor_get(v_opts_1558_, 0);
v___x_1563_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1562_, v_name_1560_);
if (!lean_is_scalar(v___x_1563_))
{
lean_object* v_val_1565_; 
v_val_1565_ = lean_ctor_get(v___x_1563_, 0);
lean_inc(v_val_1565_);
lean_dec_ref_known(v___x_1563_, 1);
if (lean_obj_tag(v_val_1565_) == 1)
{
uint8_t v_v_1566_; 
v_v_1566_ = lean_ctor_get_uint8(v_val_1565_, 0);
lean_dec_ref_known(v_val_1565_, 0);
return v_v_1566_;
}
else
{
uint8_t v___x_1567_; 
lean_dec(v_val_1565_);
v___x_1567_ = lean_unbox(v_defValue_1561_);
return v___x_1567_;
}
}
else
{
uint8_t v___x_1564_; 
v___x_1564_ = lean_unbox(v_defValue_1561_);
return v___x_1564_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__5___boxed(lean_object* v_opts_1568_, lean_object* v_opt_1569_){
_start:
{
uint8_t v_res_1570_; lean_object* v_r_1571_; 
v_res_1570_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__5(v_opts_1568_, v_opt_1569_);
lean_dec_ref(v_opt_1569_);
lean_dec_ref(v_opts_1568_);
v_r_1571_ = lean_box(v_res_1570_);
return v_r_1571_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__0___redArg(lean_object* v_a_1572_, lean_object* v_b_1573_){
_start:
{
lean_object* v_array_1574_; lean_object* v_start_1575_; lean_object* v_stop_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1589_; 
v_array_1574_ = lean_ctor_get(v_a_1572_, 0);
v_start_1575_ = lean_ctor_get(v_a_1572_, 1);
v_stop_1576_ = lean_ctor_get(v_a_1572_, 2);
v_isSharedCheck_1589_ = !lean_is_exclusive(v_a_1572_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1578_ = v_a_1572_;
v_isShared_1579_ = v_isSharedCheck_1589_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_stop_1576_);
lean_inc(v_start_1575_);
lean_inc(v_array_1574_);
lean_dec(v_a_1572_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1589_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
uint8_t v___x_1580_; 
v___x_1580_ = lean_nat_dec_lt(v_start_1575_, v_stop_1576_);
if (v___x_1580_ == 0)
{
lean_del_object(v___x_1578_);
lean_dec(v_stop_1576_);
lean_dec(v_start_1575_);
lean_dec_ref(v_array_1574_);
return v_b_1573_;
}
else
{
lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1584_; 
v___x_1581_ = lean_unsigned_to_nat(1u);
v___x_1582_ = lean_nat_add(v_start_1575_, v___x_1581_);
lean_inc_ref(v_array_1574_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 1, v___x_1582_);
v___x_1584_ = v___x_1578_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v_array_1574_);
lean_ctor_set(v_reuseFailAlloc_1588_, 1, v___x_1582_);
lean_ctor_set(v_reuseFailAlloc_1588_, 2, v_stop_1576_);
v___x_1584_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; 
v___x_1585_ = lean_array_fget(v_array_1574_, v_start_1575_);
lean_dec(v_start_1575_);
lean_dec_ref(v_array_1574_);
v___x_1586_ = lean_array_push(v_b_1573_, v___x_1585_);
v_a_1572_ = v___x_1584_;
v_b_1573_ = v___x_1586_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__0(lean_object* v_body_1590_, lean_object* v_recFnName_1591_, lean_object* v_fixedPrefixSize_1592_, lean_object* v_F_1593_, lean_object* v_x_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_){
_start:
{
lean_object* v___x_1604_; lean_object* v___y_1605_; uint8_t v___y_1606_; 
v___x_1604_ = lean_expr_instantiate1(v_body_1590_, v_x_1594_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1591_, v_fixedPrefixSize_1592_, v_F_1593_, v___x_1604_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_);
v___y_1605_ = _res.v0;
v___y_1606_ = _res.v1;
}
if (v___y_1606_ == 0)
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; uint8_t v___x_1610_; uint8_t v___x_1611_; uint8_t v___x_1612_; lean_object* v___y_1613_; uint8_t v___y_1614_; 
v___x_1607_ = lean_unsigned_to_nat(1u);
v___x_1608_ = lean_mk_empty_array_with_capacity(v___x_1607_);
v___x_1609_ = lean_array_push(v___x_1608_, v_x_1594_);
v___x_1610_ = 0;
v___x_1611_ = 1;
v___x_1612_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1609_, v___y_1605_, v___x_1610_, v___x_1611_, v___x_1610_, v___x_1611_, v___x_1612_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
lean_dec_ref(v___x_1609_);
struct lean_results_1 _res = {v___y_1613_, v___y_1614_};
return _res;
}
else
{
lean_dec_ref(v_x_1594_);
struct lean_results_1 _res = {v___y_1605_, v___y_1606_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__0___boxed(lean_object* v_body_1615_, lean_object* v_recFnName_1616_, lean_object* v_fixedPrefixSize_1617_, lean_object* v_F_1618_, lean_object* v_x_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_){
_start:
{
lean_object* v_res_1629_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__0(v_body_1615_, v_recFnName_1616_, v_fixedPrefixSize_1617_, v_F_1618_, v_x_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_);
v_res_1629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1629_, 0, _res.v0);
}
lean_dec(v___y_1627_);
lean_dec_ref(v___y_1626_);
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
lean_dec(v___y_1623_);
lean_dec_ref(v___y_1622_);
lean_dec(v___y_1621_);
lean_dec(v___y_1620_);
lean_dec_ref(v_body_1615_);
return v_res_1629_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__1(lean_object* v_body_1630_, lean_object* v_recFnName_1631_, lean_object* v_fixedPrefixSize_1632_, lean_object* v_F_1633_, lean_object* v_x_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_){
_start:
{
lean_object* v___x_1644_; lean_object* v___y_1645_; uint8_t v___y_1646_; 
v___x_1644_ = lean_expr_instantiate1(v_body_1630_, v_x_1634_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1631_, v_fixedPrefixSize_1632_, v_F_1633_, v___x_1644_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_);
v___y_1645_ = _res.v0;
v___y_1646_ = _res.v1;
}
if (v___y_1646_ == 0)
{
lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; uint8_t v___x_1651_; uint8_t v___x_1652_; lean_object* v___y_1653_; uint8_t v___y_1654_; 
v___x_1647_ = lean_unsigned_to_nat(1u);
v___x_1648_ = lean_mk_empty_array_with_capacity(v___x_1647_);
v___x_1649_ = lean_array_push(v___x_1648_, v_x_1634_);
v___x_1650_ = 0;
v___x_1651_ = 1;
v___x_1652_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1649_, v___y_1645_, v___x_1650_, v___x_1651_, v___x_1651_, v___x_1652_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_);
v___y_1653_ = _res.v0;
v___y_1654_ = _res.v1;
}
lean_dec_ref(v___x_1649_);
struct lean_results_1 _res = {v___y_1653_, v___y_1654_};
return _res;
}
else
{
lean_dec_ref(v_x_1634_);
struct lean_results_1 _res = {v___y_1645_, v___y_1646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__1___boxed(lean_object* v_body_1655_, lean_object* v_recFnName_1656_, lean_object* v_fixedPrefixSize_1657_, lean_object* v_F_1658_, lean_object* v_x_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_){
_start:
{
lean_object* v_res_1669_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__1(v_body_1655_, v_recFnName_1656_, v_fixedPrefixSize_1657_, v_F_1658_, v_x_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
v_res_1669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1669_, 0, _res.v0);
}
lean_dec(v___y_1667_);
lean_dec_ref(v___y_1666_);
lean_dec(v___y_1665_);
lean_dec_ref(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
lean_dec(v___y_1661_);
lean_dec(v___y_1660_);
lean_dec_ref(v_body_1655_);
return v_res_1669_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__2___boxed(lean_object* v_body_1670_, lean_object* v_recFnName_1671_, lean_object* v_fixedPrefixSize_1672_, lean_object* v_F_1673_, lean_object* v_x_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v_res_1684_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__2(v_body_1670_, v_recFnName_1671_, v_fixedPrefixSize_1672_, v_F_1673_, v_x_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v_res_1684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1684_, 0, _res.v0);
}
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v_x_1674_);
lean_dec_ref(v_body_1670_);
return v_res_1684_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__1(lean_object* v_recFnName_1687_, lean_object* v_fixedPrefixSize_1688_, lean_object* v_F_1689_, size_t v_sz_1690_, size_t v_i_1691_, lean_object* v_bs_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
uint8_t v___x_1702_; 
v___x_1702_ = lean_usize_dec_lt(v_i_1691_, v_sz_1690_);
if (v___x_1702_ == 0)
{
uint8_t v_tag_1703_; 
lean_dec_ref(v_F_1689_);
lean_dec(v_fixedPrefixSize_1688_);
lean_dec(v_recFnName_1687_);
v_tag_1703_ = 0;
struct lean_results_1 _res = {v_bs_1692_, v_tag_1703_};
return _res;
}
else
{
lean_object* v_v_1704_; lean_object* v___x_1705_; lean_object* v_bs_x27_1706_; lean_object* v___y_1707_; uint8_t v___y_1708_; 
v_v_1704_ = lean_array_uget(v_bs_1692_, v_i_1691_);
v___x_1705_ = lean_unsigned_to_nat(0u);
v_bs_x27_1706_ = lean_array_uset(v_bs_1692_, v_i_1691_, v___x_1705_);
lean_inc_ref(v_F_1689_);
lean_inc(v_fixedPrefixSize_1688_);
lean_inc(v_recFnName_1687_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1687_, v_fixedPrefixSize_1688_, v_F_1689_, v_v_1704_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_);
v___y_1707_ = _res.v0;
v___y_1708_ = _res.v1;
}
if (v___y_1708_ == 0)
{
size_t v___x_1709_; size_t v___x_1710_; lean_object* v___x_1711_; 
v___x_1709_ = ((size_t)1ULL);
v___x_1710_ = lean_usize_add(v_i_1691_, v___x_1709_);
v___x_1711_ = lean_array_uset(v_bs_x27_1706_, v_i_1691_, v___y_1707_);
v_i_1691_ = v___x_1710_;
v_bs_1692_ = v___x_1711_;
goto _start;
}
else
{
uint8_t v_tag_1714_; 
lean_dec_ref(v_bs_x27_1706_);
lean_dec_ref(v_F_1689_);
lean_dec(v_fixedPrefixSize_1688_);
lean_dec(v_recFnName_1687_);
v_tag_1714_ = 1;
struct lean_results_1 _res = {v___y_1707_, v_tag_1714_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3(void){
_start:
{
lean_object* v_cls_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v_cls_1722_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0));
v___x_1723_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__2));
v___x_1724_ = l_Lean_Name_append(v___x_1723_, v_cls_1722_);
return v___x_1724_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__5(void){
_start:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1726_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__4));
v___x_1727_ = l_Lean_stringToMessageData(v___x_1726_);
return v___x_1727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec(lean_object* v_recFnName_1728_, lean_object* v_fixedPrefixSize_1729_, lean_object* v_F_1730_, lean_object* v_e_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_){
_start:
{
lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v_lower_1744_; lean_object* v_upper_1745_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v___y_1759_; lean_object* v___y_1760_; lean_object* v___y_1761_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v___y_1764_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; uint8_t v___x_1772_; 
v___x_1769_ = l_Lean_Expr_getAppNumArgs(v_e_1731_);
v___x_1770_ = lean_unsigned_to_nat(1u);
v___x_1771_ = lean_nat_add(v_fixedPrefixSize_1729_, v___x_1770_);
v___x_1772_ = lean_nat_dec_lt(v___x_1769_, v___x_1771_);
if (v___x_1772_ == 0)
{
lean_object* v___x_1773_; lean_object* v___y_1775_; uint8_t v___x_1791_; 
v___x_1773_ = l_Lean_instInhabitedExpr;
v___x_1791_ = l_Lean_Expr_isApp(v_e_1731_);
if (v___x_1791_ == 0)
{
lean_object* v___x_1792_; 
lean_dec(v___x_1769_);
lean_dec_ref(v_e_1731_);
v___x_1792_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0));
v___y_1775_ = v___x_1792_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1793_; 
v___x_1793_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1769_, v_e_1731_);
lean_dec_ref(v_e_1731_);
lean_dec(v___x_1769_);
v___y_1775_ = v___x_1793_;
goto v___jp_1774_;
}
v___jp_1774_:
{
lean_object* v___x_1776_; lean_object* v___y_1777_; uint8_t v___y_1778_; 
v___x_1776_ = lean_array_get_borrowed(v___x_1773_, v___y_1775_, v_fixedPrefixSize_1729_);
lean_inc(v___x_1776_);
lean_inc_ref(v_F_1730_);
lean_inc(v_fixedPrefixSize_1729_);
lean_inc(v_recFnName_1728_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1728_, v_fixedPrefixSize_1729_, v_F_1730_, v___x_1776_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
v___y_1777_ = _res.v0;
v___y_1778_ = _res.v1;
}
if (v___y_1778_ == 0)
{
lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_inc_ref(v_F_1730_);
v___x_1779_ = l_Lean_Expr_app___override(v_F_1730_, v___y_1777_);
lean_inc_ref(v___x_1779_);
v___x_1780_ = lean_infer_type(v___x_1779_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
if (lean_ptr_tag(v___x_1780_) == 0)
{
lean_object* v_a_1781_; lean_object* v___x_1782_; 
v_a_1781_ = lean_ctor_get(v___x_1780_, 0);
lean_inc(v_a_1781_);
lean_dec_ref_known(v___x_1780_, 1);
v___x_1782_ = lean_whnf(v_a_1781_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
if (lean_ptr_tag(v___x_1782_) == 0)
{
lean_object* v_a_1783_; lean_object* v___x_1784_; lean_object* v___y_1785_; uint8_t v___y_1786_; 
v_a_1783_ = lean_ctor_get(v___x_1782_, 0);
lean_inc(v_a_1783_);
lean_dec_ref_known(v___x_1782_, 1);
v___x_1784_ = l_Lean_Expr_bindingDomain_x21(v_a_1783_);
lean_dec(v_a_1783_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg(v___x_1784_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
if (v___y_1786_ == 0)
{
lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; uint8_t v___x_1790_; 
v___x_1787_ = l_Lean_Expr_app___override(v___x_1779_, v___y_1785_);
v___x_1788_ = lean_unsigned_to_nat(0u);
v___x_1789_ = lean_array_get_size(v___y_1775_);
v___x_1790_ = lean_nat_dec_lt(v_fixedPrefixSize_1729_, v___x_1788_);
if (v___x_1790_ == 0)
{
v___y_1742_ = v___x_1787_;
v___y_1743_ = v___y_1775_;
v_lower_1744_ = v___x_1771_;
v_upper_1745_ = v___x_1789_;
goto v___jp_1741_;
}
else
{
lean_dec(v___x_1771_);
v___y_1742_ = v___x_1787_;
v___y_1743_ = v___y_1775_;
v_lower_1744_ = v___x_1788_;
v_upper_1745_ = v___x_1789_;
goto v___jp_1741_;
}
}
else
{
lean_dec_ref(v___x_1779_);
lean_dec_ref(v___y_1775_);
lean_dec(v___x_1771_);
lean_dec_ref(v_F_1730_);
lean_dec(v_fixedPrefixSize_1729_);
lean_dec(v_recFnName_1728_);
struct lean_results_1 _res = {v___y_1785_, v___y_1786_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1779_);
lean_dec_ref(v___y_1775_);
lean_dec(v___x_1771_);
lean_dec_ref(v_F_1730_);
lean_dec(v_fixedPrefixSize_1729_);
lean_dec(v_recFnName_1728_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1782_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1782_);
lean_dec_ref(v___x_1782_);
return _res;
}
}
else
{
lean_dec_ref(v___x_1779_);
lean_dec_ref(v___y_1775_);
lean_dec(v___x_1771_);
lean_dec_ref(v_F_1730_);
lean_dec(v_fixedPrefixSize_1729_);
lean_dec(v_recFnName_1728_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1780_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1780_);
lean_dec_ref(v___x_1780_);
return _res;
}
}
else
{
lean_dec_ref(v___y_1775_);
lean_dec(v___x_1771_);
lean_dec_ref(v_F_1730_);
lean_dec(v_fixedPrefixSize_1729_);
lean_dec(v_recFnName_1728_);
struct lean_results_1 _res = {v___y_1777_, v___y_1778_};
return _res;
}
}
}
else
{
lean_object* v_toCold_1794_; lean_object* v_options_1795_; uint8_t v_hasTrace_1796_; 
lean_dec(v___x_1771_);
lean_dec(v___x_1769_);
v_toCold_1794_ = lean_ctor_get(v_a_1738_, 0);
v_options_1795_ = lean_ctor_get(v_toCold_1794_, 2);
v_hasTrace_1796_ = lean_ctor_get_uint8(v_options_1795_, sizeof(void*)*1);
if (v_hasTrace_1796_ == 0)
{
v___y_1757_ = v_a_1732_;
v___y_1758_ = v_a_1733_;
v___y_1759_ = v_a_1734_;
v___y_1760_ = v_a_1735_;
v___y_1761_ = v_a_1736_;
v___y_1762_ = v_a_1737_;
v___y_1763_ = v_a_1738_;
v___y_1764_ = v_a_1739_;
goto v___jp_1756_;
}
else
{
lean_object* v_inheritedTraceOptions_1797_; lean_object* v_cls_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v_inheritedTraceOptions_1797_ = lean_ctor_get(v_toCold_1794_, 11);
v_cls_1798_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0));
v___x_1799_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3);
v___x_1800_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1797_, v_options_1795_, v___x_1799_);
if (v___x_1800_ == 0)
{
v___y_1757_ = v_a_1732_;
v___y_1758_ = v_a_1733_;
v___y_1759_ = v_a_1734_;
v___y_1760_ = v_a_1735_;
v___y_1761_ = v_a_1736_;
v___y_1762_ = v_a_1737_;
v___y_1763_ = v_a_1738_;
v___y_1764_ = v_a_1739_;
goto v___jp_1756_;
}
else
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___y_1804_; uint8_t v___y_1805_; 
v___x_1801_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__5, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__5);
lean_inc_ref(v_e_1731_);
v___x_1802_ = l_Lean_indentExpr(v_e_1731_);
v___x_1803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1801_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg(v_cls_1798_, v___x_1803_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
v___y_1804_ = _res.v0;
v___y_1805_ = _res.v1;
}
if (v___y_1805_ == 0)
{
lean_dec(v___y_1804_);
v___y_1757_ = v_a_1732_;
v___y_1758_ = v_a_1733_;
v___y_1759_ = v_a_1734_;
v___y_1760_ = v_a_1735_;
v___y_1761_ = v_a_1736_;
v___y_1762_ = v_a_1737_;
v___y_1763_ = v_a_1738_;
v___y_1764_ = v_a_1739_;
goto v___jp_1756_;
}
else
{
uint8_t v_tag_1806_; 
lean_dec_ref(v_e_1731_);
lean_dec_ref(v_F_1730_);
lean_dec(v_fixedPrefixSize_1729_);
lean_dec(v_recFnName_1728_);
v_tag_1806_ = 1;
struct lean_results_1 _res = {v___y_1804_, v_tag_1806_};
return _res;
}
}
}
}
v___jp_1741_:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; size_t v_sz_1749_; size_t v___x_1750_; lean_object* v___y_1751_; uint8_t v___y_1752_; 
v___x_1746_ = l_Array_toSubarray___redArg(v___y_1743_, v_lower_1744_, v_upper_1745_);
v___x_1747_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0));
v___x_1748_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__0___redArg(v___x_1746_, v___x_1747_);
v_sz_1749_ = lean_array_size(v___x_1748_);
v___x_1750_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__1(v_recFnName_1728_, v_fixedPrefixSize_1729_, v_F_1730_, v_sz_1749_, v___x_1750_, v___x_1748_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
v___y_1751_ = _res.v0;
v___y_1752_ = _res.v1;
}
if (v___y_1752_ == 0)
{
lean_object* v___x_1753_; uint8_t v_tag_1754_; 
v___x_1753_ = l_Lean_mkAppN(v___y_1742_, v___y_1751_);
lean_dec(v___y_1751_);
v_tag_1754_ = 0;
struct lean_results_1 _res = {v___x_1753_, v_tag_1754_};
return _res;
}
else
{
uint8_t v_tag_1755_; 
lean_dec_ref(v___y_1742_);
v_tag_1755_ = 1;
struct lean_results_1 _res = {v___y_1751_, v_tag_1755_};
return _res;
}
}
v___jp_1756_:
{
lean_object* v___y_1765_; uint8_t v___y_1766_; 
{
struct lean_results_1 _res = l_Lean_Meta_etaExpand(v_e_1731_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
if (v___y_1766_ == 0)
{
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1728_, v_fixedPrefixSize_1729_, v_F_1730_, v___y_1765_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
}
else
{
lean_dec_ref(v_F_1730_);
lean_dec(v_fixedPrefixSize_1729_);
lean_dec(v_recFnName_1728_);
struct lean_results_1 _res = {v___y_1765_, v___y_1766_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp(lean_object* v_recFnName_1807_, lean_object* v_fixedPrefixSize_1808_, lean_object* v_F_1809_, lean_object* v_e_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_f_1821_; lean_object* v_args_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___y_1830_; uint8_t v___x_1840_; 
v___x_1840_ = l_Lean_Expr_isAppOf(v_e_1810_, v_recFnName_1807_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1841_; uint8_t v___x_1842_; 
v___x_1841_ = l_Lean_Expr_getAppFn(v_e_1810_);
v___x_1842_ = l_Lean_Expr_isApp(v_e_1810_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; 
lean_dec_ref(v_e_1810_);
v___x_1843_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0));
v_f_1821_ = v___x_1841_;
v_args_1822_ = v___x_1843_;
v___y_1823_ = v_a_1811_;
v___y_1824_ = v_a_1812_;
v___y_1825_ = v_a_1813_;
v___y_1826_ = v_a_1814_;
v___y_1827_ = v_a_1815_;
v___y_1828_ = v_a_1816_;
v___y_1829_ = v_a_1817_;
v___y_1830_ = v_a_1818_;
goto v___jp_1820_;
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
v___x_1844_ = l_Lean_Expr_getAppNumArgs(v_e_1810_);
v___x_1845_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1844_, v_e_1810_);
lean_dec_ref(v_e_1810_);
lean_dec(v___x_1844_);
v_f_1821_ = v___x_1841_;
v_args_1822_ = v___x_1845_;
v___y_1823_ = v_a_1811_;
v___y_1824_ = v_a_1812_;
v___y_1825_ = v_a_1813_;
v___y_1826_ = v_a_1814_;
v___y_1827_ = v_a_1815_;
v___y_1828_ = v_a_1816_;
v___y_1829_ = v_a_1817_;
v___y_1830_ = v_a_1818_;
goto v___jp_1820_;
}
}
else
{
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec(v_recFnName_1807_, v_fixedPrefixSize_1808_, v_F_1809_, v_e_1810_, v_a_1811_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_);
}
v___jp_1820_:
{
lean_object* v___y_1831_; uint8_t v___y_1832_; 
lean_inc_ref(v_F_1809_);
lean_inc(v_fixedPrefixSize_1808_);
lean_inc(v_recFnName_1807_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1807_, v_fixedPrefixSize_1808_, v_F_1809_, v_f_1821_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_);
v___y_1831_ = _res.v0;
v___y_1832_ = _res.v1;
}
if (v___y_1832_ == 0)
{
size_t v_sz_1833_; size_t v___x_1834_; lean_object* v___y_1835_; uint8_t v___y_1836_; 
v_sz_1833_ = lean_array_size(v_args_1822_);
v___x_1834_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__1(v_recFnName_1807_, v_fixedPrefixSize_1808_, v_F_1809_, v_sz_1833_, v___x_1834_, v_args_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_);
v___y_1835_ = _res.v0;
v___y_1836_ = _res.v1;
}
if (v___y_1836_ == 0)
{
lean_object* v___x_1837_; uint8_t v_tag_1838_; 
v___x_1837_ = l_Lean_mkAppN(v___y_1831_, v___y_1835_);
lean_dec(v___y_1835_);
v_tag_1838_ = 0;
struct lean_results_1 _res = {v___x_1837_, v_tag_1838_};
return _res;
}
else
{
uint8_t v_tag_1839_; 
lean_dec(v___y_1831_);
v_tag_1839_ = 1;
struct lean_results_1 _res = {v___y_1835_, v_tag_1839_};
return _res;
}
}
else
{
lean_dec_ref(v_args_1822_);
lean_dec_ref(v_F_1809_);
lean_dec(v_fixedPrefixSize_1808_);
lean_dec(v_recFnName_1807_);
struct lean_results_1 _res = {v___y_1831_, v___y_1832_};
return _res;
}
}
}
}
static lean_object* _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1849_ = ((lean_object*)(l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__0));
v___x_1850_ = l_Lean_stringToMessageData(v___x_1849_);
return v___x_1850_;
}
}
static lean_object* _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1852_; lean_object* v___x_1853_; 
v___x_1852_ = ((lean_object*)(l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__2));
v___x_1853_ = l_Lean_stringToMessageData(v___x_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0(lean_object* v___x_1854_, lean_object* v_b_1855_, lean_object* v_recFnName_1856_, lean_object* v_fixedPrefixSize_1857_, uint8_t v___x_1858_, lean_object* v___x_1859_, lean_object* v_a_1860_, lean_object* v_e_1861_, lean_object* v_xs_1862_, lean_object* v_altBody_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
lean_object* v___x_1881_; uint8_t v___x_1882_; 
v___x_1881_ = lean_array_get_size(v_xs_1862_);
v___x_1882_ = lean_nat_dec_eq(v___x_1881_, v___x_1859_);
if (v___x_1882_ == 0)
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___y_1890_; uint8_t v___y_1891_; uint8_t v_tag_1892_; 
lean_dec_ref(v_altBody_1863_);
lean_dec(v_fixedPrefixSize_1857_);
lean_dec(v_recFnName_1856_);
v___x_1883_ = lean_obj_once(&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__1, &l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__1_once, _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__1);
v___x_1884_ = l_Lean_indentExpr(v_a_1860_);
v___x_1885_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1885_, 0, v___x_1883_);
lean_ctor_set(v___x_1885_, 1, v___x_1884_);
v___x_1886_ = lean_obj_once(&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__3, &l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__3_once, _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___closed__3);
v___x_1887_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1885_);
lean_ctor_set(v___x_1887_, 1, v___x_1886_);
v___x_1888_ = l_Lean_indentExpr(v_e_1861_);
v___x_1889_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1887_);
lean_ctor_set(v___x_1889_, 1, v___x_1888_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg(v___x_1889_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
v_tag_1892_ = 1;
struct lean_results_1 _res = {v___y_1890_, v_tag_1892_};
return _res;
}
else
{
lean_dec_ref(v_e_1861_);
lean_dec_ref(v_a_1860_);
goto v___jp_1873_;
}
v___jp_1873_:
{
lean_object* v___x_1874_; lean_object* v___y_1875_; uint8_t v___y_1876_; 
v___x_1874_ = lean_array_get_borrowed(v___x_1854_, v_xs_1862_, v_b_1855_);
lean_inc(v___x_1874_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1856_, v_fixedPrefixSize_1857_, v___x_1874_, v_altBody_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_);
v___y_1875_ = _res.v0;
v___y_1876_ = _res.v1;
}
if (v___y_1876_ == 0)
{
uint8_t v___x_1877_; uint8_t v___x_1878_; 
v___x_1877_ = 0;
v___x_1878_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_xs_1862_, v___y_1875_, v___x_1877_, v___x_1858_, v___x_1877_, v___x_1858_, v___x_1878_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_);
}
else
{
struct lean_results_1 _res = {v___y_1875_, v___y_1876_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___boxed(lean_object** _args){
lean_object* v___x_1893_ = _args[0];
lean_object* v_b_1894_ = _args[1];
lean_object* v_recFnName_1895_ = _args[2];
lean_object* v_fixedPrefixSize_1896_ = _args[3];
lean_object* v___x_1897_ = _args[4];
lean_object* v___x_1898_ = _args[5];
lean_object* v_a_1899_ = _args[6];
lean_object* v_e_1900_ = _args[7];
lean_object* v_xs_1901_ = _args[8];
lean_object* v_altBody_1902_ = _args[9];
lean_object* v___y_1903_ = _args[10];
lean_object* v___y_1904_ = _args[11];
lean_object* v___y_1905_ = _args[12];
lean_object* v___y_1906_ = _args[13];
lean_object* v___y_1907_ = _args[14];
lean_object* v___y_1908_ = _args[15];
lean_object* v___y_1909_ = _args[16];
lean_object* v___y_1910_ = _args[17];
lean_object* v___y_1911_ = _args[18];
_start:
{
uint8_t v___x_50682__boxed_1912_; lean_object* v_res_1913_; 
v___x_50682__boxed_1912_ = lean_unbox(v___x_1897_);
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0(v___x_1893_, v_b_1894_, v_recFnName_1895_, v_fixedPrefixSize_1896_, v___x_50682__boxed_1912_, v___x_1898_, v_a_1899_, v_e_1900_, v_xs_1901_, v_altBody_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_);
v_res_1913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1913_, 0, _res.v0);
}
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1908_);
lean_dec_ref(v___y_1907_);
lean_dec(v___y_1906_);
lean_dec_ref(v___y_1905_);
lean_dec(v___y_1904_);
lean_dec(v___y_1903_);
lean_dec_ref(v_xs_1901_);
lean_dec(v___x_1898_);
lean_dec(v_b_1894_);
lean_dec_ref(v___x_1893_);
return v_res_1913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14(lean_object* v_recFnName_1914_, lean_object* v_fixedPrefixSize_1915_, lean_object* v_e_1916_, lean_object* v_as_1917_, lean_object* v_bs_1918_, lean_object* v_i_1919_, lean_object* v_cs_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_){
_start:
{
lean_object* v___x_1930_; uint8_t v___x_1931_; 
v___x_1930_ = lean_array_get_size(v_as_1917_);
v___x_1931_ = lean_nat_dec_lt(v_i_1919_, v___x_1930_);
if (v___x_1931_ == 0)
{
uint8_t v_tag_1932_; 
lean_dec(v_i_1919_);
lean_dec_ref(v_e_1916_);
lean_dec(v_fixedPrefixSize_1915_);
lean_dec(v_recFnName_1914_);
v_tag_1932_ = 0;
struct lean_results_1 _res = {v_cs_1920_, v_tag_1932_};
return _res;
}
else
{
lean_object* v___x_1933_; uint8_t v___x_1934_; 
v___x_1933_ = lean_array_get_size(v_bs_1918_);
v___x_1934_ = lean_nat_dec_lt(v_i_1919_, v___x_1933_);
if (v___x_1934_ == 0)
{
uint8_t v_tag_1935_; 
lean_dec(v_i_1919_);
lean_dec_ref(v_e_1916_);
lean_dec(v_fixedPrefixSize_1915_);
lean_dec(v_recFnName_1914_);
v_tag_1935_ = 0;
struct lean_results_1 _res = {v_cs_1920_, v_tag_1935_};
return _res;
}
else
{
lean_object* v___x_1936_; lean_object* v_a_1937_; lean_object* v_b_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___f_1942_; uint8_t v___x_1943_; lean_object* v___y_1944_; uint8_t v___y_1945_; 
v___x_1936_ = l_Lean_instInhabitedExpr;
v_a_1937_ = lean_array_fget_borrowed(v_as_1917_, v_i_1919_);
v_b_1938_ = lean_array_fget_borrowed(v_bs_1918_, v_i_1919_);
v___x_1939_ = lean_unsigned_to_nat(1u);
v___x_1940_ = lean_nat_add(v_b_1938_, v___x_1939_);
v___x_1941_ = lean_box(v___x_1934_);
lean_inc_ref(v_e_1916_);
lean_inc_n(v_a_1937_, 2);
lean_inc(v___x_1940_);
lean_inc(v_fixedPrefixSize_1915_);
lean_inc(v_recFnName_1914_);
lean_inc(v_b_1938_);
v___f_1942_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___lam__0___boxed), 19, 8);
lean_closure_set(v___f_1942_, 0, v___x_1936_);
lean_closure_set(v___f_1942_, 1, v_b_1938_);
lean_closure_set(v___f_1942_, 2, v_recFnName_1914_);
lean_closure_set(v___f_1942_, 3, v_fixedPrefixSize_1915_);
lean_closure_set(v___f_1942_, 4, v___x_1941_);
lean_closure_set(v___f_1942_, 5, v___x_1940_);
lean_closure_set(v___f_1942_, 6, v_a_1937_);
lean_closure_set(v___f_1942_, 7, v_e_1916_);
v___x_1943_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg(v_a_1937_, v___x_1940_, v___f_1942_, v___x_1943_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
v___y_1944_ = _res.v0;
v___y_1945_ = _res.v1;
}
if (v___y_1945_ == 0)
{
lean_object* v___x_1946_; lean_object* v___x_1947_; 
v___x_1946_ = lean_nat_add(v_i_1919_, v___x_1939_);
lean_dec(v_i_1919_);
v___x_1947_ = lean_array_push(v_cs_1920_, v___y_1944_);
v_i_1919_ = v___x_1946_;
v_cs_1920_ = v___x_1947_;
goto _start;
}
else
{
uint8_t v_tag_1950_; 
lean_dec_ref(v_cs_1920_);
lean_dec(v_i_1919_);
lean_dec_ref(v_e_1916_);
lean_dec(v_fixedPrefixSize_1915_);
lean_dec(v_recFnName_1914_);
v_tag_1950_ = 1;
struct lean_results_1 _res = {v___y_1944_, v_tag_1950_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo(lean_object* v_recFnName_1951_, lean_object* v_fixedPrefixSize_1952_, lean_object* v_F_1953_, lean_object* v_e_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_){
_start:
{
switch(lean_ptr_tag(v_e_1954_))
{
case 6:
{
lean_object* v_binderName_1964_; lean_object* v_binderType_1965_; lean_object* v_body_1966_; uint8_t v_binderInfo_1967_; lean_object* v___f_1968_; lean_object* v___y_1969_; uint8_t v___y_1970_; 
v_binderName_1964_ = lean_ctor_get(v_e_1954_, 0);
lean_inc(v_binderName_1964_);
v_binderType_1965_ = lean_ctor_get(v_e_1954_, 1);
lean_inc_ref(v_binderType_1965_);
v_body_1966_ = lean_ctor_get(v_e_1954_, 2);
lean_inc_ref(v_body_1966_);
v_binderInfo_1967_ = lean_ctor_get_uint8(v_e_1954_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1954_, 3);
lean_inc_ref(v_F_1953_);
lean_inc(v_fixedPrefixSize_1952_);
lean_inc(v_recFnName_1951_);
v___f_1968_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__0___boxed), 14, 4);
lean_closure_set(v___f_1968_, 0, v_body_1966_);
lean_closure_set(v___f_1968_, 1, v_recFnName_1951_);
lean_closure_set(v___f_1968_, 2, v_fixedPrefixSize_1952_);
lean_closure_set(v___f_1968_, 3, v_F_1953_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_binderType_1965_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_1969_ = _res.v0;
v___y_1970_ = _res.v1;
}
if (v___y_1970_ == 0)
{
uint8_t v___x_1971_; 
v___x_1971_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg(v_binderName_1964_, v_binderInfo_1967_, v___y_1969_, v___f_1968_, v___x_1971_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
}
else
{
lean_dec_ref(v___f_1968_);
lean_dec(v_binderName_1964_);
struct lean_results_1 _res = {v___y_1969_, v___y_1970_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_1974_; lean_object* v_binderType_1975_; lean_object* v_body_1976_; uint8_t v_binderInfo_1977_; lean_object* v___f_1978_; lean_object* v___y_1979_; uint8_t v___y_1980_; 
v_binderName_1974_ = lean_ctor_get(v_e_1954_, 0);
lean_inc(v_binderName_1974_);
v_binderType_1975_ = lean_ctor_get(v_e_1954_, 1);
lean_inc_ref(v_binderType_1975_);
v_body_1976_ = lean_ctor_get(v_e_1954_, 2);
lean_inc_ref(v_body_1976_);
v_binderInfo_1977_ = lean_ctor_get_uint8(v_e_1954_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1954_, 3);
lean_inc_ref(v_F_1953_);
lean_inc(v_fixedPrefixSize_1952_);
lean_inc(v_recFnName_1951_);
v___f_1978_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__1___boxed), 14, 4);
lean_closure_set(v___f_1978_, 0, v_body_1976_);
lean_closure_set(v___f_1978_, 1, v_recFnName_1951_);
lean_closure_set(v___f_1978_, 2, v_fixedPrefixSize_1952_);
lean_closure_set(v___f_1978_, 3, v_F_1953_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_binderType_1975_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_1979_ = _res.v0;
v___y_1980_ = _res.v1;
}
if (v___y_1980_ == 0)
{
uint8_t v___x_1981_; 
v___x_1981_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg(v_binderName_1974_, v_binderInfo_1977_, v___y_1979_, v___f_1978_, v___x_1981_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
}
else
{
lean_dec_ref(v___f_1978_);
lean_dec(v_binderName_1974_);
struct lean_results_1 _res = {v___y_1979_, v___y_1980_};
return _res;
}
}
case 8:
{
lean_object* v_declName_1984_; lean_object* v_type_1985_; lean_object* v_value_1986_; lean_object* v_body_1987_; uint8_t v_nondep_1988_; lean_object* v___f_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; 
v_declName_1984_ = lean_ctor_get(v_e_1954_, 0);
lean_inc(v_declName_1984_);
v_type_1985_ = lean_ctor_get(v_e_1954_, 1);
lean_inc_ref(v_type_1985_);
v_value_1986_ = lean_ctor_get(v_e_1954_, 2);
lean_inc_ref(v_value_1986_);
v_body_1987_ = lean_ctor_get(v_e_1954_, 3);
lean_inc_ref(v_body_1987_);
v_nondep_1988_ = lean_ctor_get_uint8(v_e_1954_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1954_, 4);
lean_inc_ref_n(v_F_1953_, 2);
lean_inc_n(v_fixedPrefixSize_1952_, 2);
lean_inc_n(v_recFnName_1951_, 2);
v___f_1989_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__2___boxed), 14, 4);
lean_closure_set(v___f_1989_, 0, v_body_1987_);
lean_closure_set(v___f_1989_, 1, v_recFnName_1951_);
lean_closure_set(v___f_1989_, 2, v_fixedPrefixSize_1952_);
lean_closure_set(v___f_1989_, 3, v_F_1953_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_type_1985_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
if (v___y_1991_ == 0)
{
lean_object* v___y_1992_; uint8_t v___y_1993_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_value_1986_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_1992_ = _res.v0;
v___y_1993_ = _res.v1;
}
if (v___y_1993_ == 0)
{
uint8_t v___x_1994_; uint8_t v___x_1995_; 
v___x_1994_ = 0;
v___x_1995_ = 0;
return l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11(v_declName_1984_, v___y_1990_, v___y_1992_, v___f_1989_, v_nondep_1988_, v___x_1994_, v___x_1995_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
}
else
{
lean_dec(v___y_1990_);
lean_dec_ref(v___f_1989_);
lean_dec(v_declName_1984_);
struct lean_results_1 _res = {v___y_1992_, v___y_1993_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1989_);
lean_dec_ref(v_value_1986_);
lean_dec(v_declName_1984_);
lean_dec_ref(v_F_1953_);
lean_dec(v_fixedPrefixSize_1952_);
lean_dec(v_recFnName_1951_);
struct lean_results_1 _res = {v___y_1990_, v___y_1991_};
return _res;
}
}
case 10:
{
lean_object* v_data_1998_; lean_object* v_expr_1999_; lean_object* v___x_2000_; 
v_data_1998_ = lean_ctor_get(v_e_1954_, 0);
lean_inc(v_data_1998_);
v_expr_1999_ = lean_ctor_get(v_e_1954_, 1);
lean_inc_ref(v_expr_1999_);
v___x_2000_ = l_Lean_getRecAppSyntax_x3f(v_e_1954_);
lean_dec_ref_known(v_e_1954_, 2);
if (lean_obj_tag(v___x_2000_) == 1)
{
lean_object* v_val_2001_; lean_object* v_toCold_2002_; lean_object* v_currRecDepth_2003_; lean_object* v_ref_2004_; uint16_t v_optionFlags_2005_; uint8_t v_suppressElabErrors_2006_; uint8_t v_checkDeprecated_2007_; uint8_t v_isRecordingDeps_2008_; lean_object* v_ref_2009_; lean_object* v___x_2010_; lean_object* v___y_2011_; uint8_t v___y_2012_; 
lean_dec(v_data_1998_);
v_val_2001_ = lean_ctor_get(v___x_2000_, 0);
lean_inc(v_val_2001_);
lean_dec_ref_known(v___x_2000_, 1);
v_toCold_2002_ = lean_ctor_get(v_a_1961_, 0);
v_currRecDepth_2003_ = lean_ctor_get(v_a_1961_, 1);
v_ref_2004_ = lean_ctor_get(v_a_1961_, 2);
v_optionFlags_2005_ = lean_ctor_get_uint16(v_a_1961_, sizeof(void*)*3);
v_suppressElabErrors_2006_ = lean_ctor_get_uint8(v_a_1961_, sizeof(void*)*3 + 2);
v_checkDeprecated_2007_ = lean_ctor_get_uint8(v_a_1961_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2008_ = lean_ctor_get_uint8(v_a_1961_, sizeof(void*)*3 + 4);
v_ref_2009_ = l_Lean_replaceRef(v_val_2001_, v_ref_2004_);
lean_dec(v_val_2001_);
lean_inc(v_currRecDepth_2003_);
lean_inc_ref(v_toCold_2002_);
v___x_2010_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2010_, 0, v_toCold_2002_);
lean_ctor_set(v___x_2010_, 1, v_currRecDepth_2003_);
lean_ctor_set(v___x_2010_, 2, v_ref_2009_);
lean_ctor_set_uint16(v___x_2010_, sizeof(void*)*3, v_optionFlags_2005_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*3 + 2, v_suppressElabErrors_2006_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*3 + 3, v_checkDeprecated_2007_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*3 + 4, v_isRecordingDeps_2008_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_expr_1999_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v___x_2010_, v_a_1962_);
v___y_2011_ = _res.v0;
v___y_2012_ = _res.v1;
}
lean_dec_ref_known(v___x_2010_, 3);
struct lean_results_1 _res = {v___y_2011_, v___y_2012_};
return _res;
}
else
{
lean_object* v___y_2013_; uint8_t v___y_2014_; 
lean_dec(v___x_2000_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_expr_1999_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_2013_ = _res.v0;
v___y_2014_ = _res.v1;
}
if (v___y_2014_ == 0)
{
lean_object* v___x_2015_; uint8_t v_tag_2016_; 
v___x_2015_ = l_Lean_mkMData(v_data_1998_, v___y_2013_);
v_tag_2016_ = 0;
struct lean_results_1 _res = {v___x_2015_, v_tag_2016_};
return _res;
}
else
{
lean_dec(v_data_1998_);
struct lean_results_1 _res = {v___y_2013_, v___y_2014_};
return _res;
}
}
}
case 11:
{
lean_object* v_typeName_2017_; lean_object* v_idx_2018_; lean_object* v_struct_2019_; lean_object* v___y_2020_; uint8_t v___y_2021_; 
v_typeName_2017_ = lean_ctor_get(v_e_1954_, 0);
lean_inc(v_typeName_2017_);
v_idx_2018_ = lean_ctor_get(v_e_1954_, 1);
lean_inc(v_idx_2018_);
v_struct_2019_ = lean_ctor_get(v_e_1954_, 2);
lean_inc_ref(v_struct_2019_);
lean_dec_ref_known(v_e_1954_, 3);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_struct_2019_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_2020_ = _res.v0;
v___y_2021_ = _res.v1;
}
if (v___y_2021_ == 0)
{
lean_object* v___x_2022_; uint8_t v_tag_2023_; 
v___x_2022_ = l_Lean_mkProj(v_typeName_2017_, v_idx_2018_, v___y_2020_);
v_tag_2023_ = 0;
struct lean_results_1 _res = {v___x_2022_, v_tag_2023_};
return _res;
}
else
{
lean_dec(v_idx_2018_);
lean_dec(v_typeName_2017_);
struct lean_results_1 _res = {v___y_2020_, v___y_2021_};
return _res;
}
}
case 4:
{
uint8_t v___x_2024_; 
v___x_2024_ = l_Lean_Expr_isConstOf(v_e_1954_, v_recFnName_1951_);
if (v___x_2024_ == 0)
{
uint8_t v_tag_2025_; 
lean_dec_ref(v_F_1953_);
lean_dec(v_fixedPrefixSize_1952_);
lean_dec(v_recFnName_1951_);
v_tag_2025_ = 0;
struct lean_results_1 _res = {v_e_1954_, v_tag_2025_};
return _res;
}
else
{
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_e_1954_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
}
}
case 5:
{
uint8_t v___x_2028_; lean_object* v___y_2029_; uint8_t v___y_2030_; 
v___x_2028_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13(v_e_1954_, v___x_2028_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_2029_ = _res.v0;
v___y_2030_ = _res.v1;
}
if (v___y_2030_ == 0)
{
if (!lean_is_scalar(v___y_2029_))
{
lean_object* v_val_2033_; lean_object* v___y_2034_; uint8_t v___y_2035_; 
v_val_2033_ = lean_ctor_get(v___y_2029_, 0);
lean_inc(v_val_2033_);
lean_dec_ref_known(v___y_2029_, 1);
lean_inc_ref(v_F_1953_);
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_addArg_x3f(v_val_2033_, v_F_1953_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_2034_ = _res.v0;
v___y_2035_ = _res.v1;
}
if (v___y_2035_ == 0)
{
if (lean_obj_tag(v___y_2034_) == 1)
{
lean_object* v_val_2036_; lean_object* v_toMatcherInfo_2037_; lean_object* v_matcherName_2038_; lean_object* v_matcherLevels_2039_; lean_object* v_params_2040_; lean_object* v_motive_2041_; lean_object* v_discrs_2042_; lean_object* v_alts_2043_; lean_object* v_remaining_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___y_2048_; uint8_t v___y_2049_; 
v_val_2036_ = lean_ctor_get(v___y_2034_, 0);
lean_inc(v_val_2036_);
lean_dec_ref_known(v___y_2034_, 1);
v_toMatcherInfo_2037_ = lean_ctor_get(v_val_2036_, 0);
lean_inc_ref(v_toMatcherInfo_2037_);
v_matcherName_2038_ = lean_ctor_get(v_val_2036_, 1);
lean_inc(v_matcherName_2038_);
v_matcherLevels_2039_ = lean_ctor_get(v_val_2036_, 2);
lean_inc_ref(v_matcherLevels_2039_);
v_params_2040_ = lean_ctor_get(v_val_2036_, 3);
lean_inc_ref(v_params_2040_);
v_motive_2041_ = lean_ctor_get(v_val_2036_, 4);
lean_inc_ref(v_motive_2041_);
v_discrs_2042_ = lean_ctor_get(v_val_2036_, 5);
lean_inc_ref(v_discrs_2042_);
v_alts_2043_ = lean_ctor_get(v_val_2036_, 6);
lean_inc_ref(v_alts_2043_);
v_remaining_2044_ = lean_ctor_get(v_val_2036_, 7);
lean_inc_ref(v_remaining_2044_);
v___x_2045_ = l_Lean_Meta_MatcherApp_altNumParams(v_val_2036_);
v___x_2046_ = lean_unsigned_to_nat(0u);
v___x_2047_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0));
lean_inc(v_fixedPrefixSize_1952_);
lean_inc(v_recFnName_1951_);
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_e_1954_, v_alts_2043_, v___x_2045_, v___x_2046_, v___x_2047_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_2048_ = _res.v0;
v___y_2049_ = _res.v1;
}
lean_dec_ref(v___x_2045_);
lean_dec_ref(v_alts_2043_);
if (v___y_2049_ == 0)
{
size_t v_sz_2050_; size_t v___x_2051_; lean_object* v___y_2052_; uint8_t v___y_2053_; 
v_sz_2050_ = lean_array_size(v_discrs_2042_);
v___x_2051_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__1(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_sz_2050_, v___x_2051_, v_discrs_2042_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_2052_ = _res.v0;
v___y_2053_ = _res.v1;
}
if (v___y_2053_ == 0)
{
lean_object* v___x_2054_; lean_object* v___x_2055_; uint8_t v_tag_2056_; 
v___x_2054_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2054_, 0, v_toMatcherInfo_2037_);
lean_ctor_set(v___x_2054_, 1, v_matcherName_2038_);
lean_ctor_set(v___x_2054_, 2, v_matcherLevels_2039_);
lean_ctor_set(v___x_2054_, 3, v_params_2040_);
lean_ctor_set(v___x_2054_, 4, v_motive_2041_);
lean_ctor_set(v___x_2054_, 5, v___y_2052_);
lean_ctor_set(v___x_2054_, 6, v___y_2048_);
lean_ctor_set(v___x_2054_, 7, v_remaining_2044_);
v___x_2055_ = l_Lean_Meta_MatcherApp_toExpr(v___x_2054_);
v_tag_2056_ = 0;
struct lean_results_1 _res = {v___x_2055_, v_tag_2056_};
return _res;
}
else
{
uint8_t v_tag_2057_; 
lean_dec(v___y_2048_);
lean_dec_ref(v_remaining_2044_);
lean_dec_ref(v_motive_2041_);
lean_dec_ref(v_params_2040_);
lean_dec_ref(v_matcherLevels_2039_);
lean_dec(v_matcherName_2038_);
lean_dec_ref(v_toMatcherInfo_2037_);
v_tag_2057_ = 1;
struct lean_results_1 _res = {v___y_2052_, v_tag_2057_};
return _res;
}
}
else
{
uint8_t v_tag_2058_; 
lean_dec_ref(v_remaining_2044_);
lean_dec_ref(v_discrs_2042_);
lean_dec_ref(v_motive_2041_);
lean_dec_ref(v_params_2040_);
lean_dec_ref(v_matcherLevels_2039_);
lean_dec(v_matcherName_2038_);
lean_dec_ref(v_toMatcherInfo_2037_);
lean_dec_ref(v_F_1953_);
lean_dec(v_fixedPrefixSize_1952_);
lean_dec(v_recFnName_1951_);
v_tag_2058_ = 1;
struct lean_results_1 _res = {v___y_2048_, v_tag_2058_};
return _res;
}
}
else
{
lean_dec(v___y_2034_);
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_e_1954_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
}
}
else
{
uint8_t v_tag_2061_; 
lean_dec_ref_known(v_e_1954_, 2);
lean_dec_ref(v_F_1953_);
lean_dec(v_fixedPrefixSize_1952_);
lean_dec(v_recFnName_1951_);
v_tag_2061_ = 1;
struct lean_results_1 _res = {v___y_2034_, v_tag_2061_};
return _res;
}
}
else
{
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp(v_recFnName_1951_, v_fixedPrefixSize_1952_, v_F_1953_, v_e_1954_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
}
}
else
{
uint8_t v_tag_2062_; 
lean_dec_ref_known(v_e_1954_, 2);
lean_dec_ref(v_F_1953_);
lean_dec(v_fixedPrefixSize_1952_);
lean_dec(v_recFnName_1951_);
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___y_2029_, v_tag_2062_};
return _res;
}
}
default: 
{
lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___y_2066_; uint8_t v___y_2067_; 
lean_dec_ref(v_F_1953_);
lean_dec(v_fixedPrefixSize_1952_);
v___x_2063_ = lean_unsigned_to_nat(1u);
v___x_2064_ = lean_mk_empty_array_with_capacity(v___x_2063_);
v___x_2065_ = lean_array_push(v___x_2064_, v_recFnName_1951_);
lean_inc_ref(v_e_1954_);
{
struct lean_results_1 _res = l_Lean_Elab_ensureNoRecFn(v___x_2065_, v_e_1954_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
v___y_2066_ = _res.v0;
v___y_2067_ = _res.v1;
}
if (v___y_2067_ == 0)
{
uint8_t v_tag_2068_; 
lean_dec(v___y_2066_);
v_tag_2068_ = 0;
struct lean_results_1 _res = {v_e_1954_, v_tag_2068_};
return _res;
}
else
{
uint8_t v_tag_2069_; 
lean_dec_ref(v_e_1954_);
v_tag_2069_ = 1;
struct lean_results_1 _res = {v___y_2066_, v_tag_2069_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(lean_object* v_recFnName_2070_, lean_object* v_fixedPrefixSize_2071_, lean_object* v_F_2072_, lean_object* v_e_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_){
_start:
{
lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2089_; uint8_t v___y_2090_; 
lean_inc_ref(v_e_2073_);
lean_inc(v_recFnName_2070_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_containsRecFn___redArg(v_recFnName_2070_, v_e_2073_, v_a_2074_);
v___y_2089_ = _res.v0;
v___y_2090_ = _res.v1;
}
if (v___y_2090_ == 0)
{
uint8_t v___x_2091_; 
v___x_2091_ = lean_unbox(v___y_2089_);
lean_dec(v___y_2089_);
if (v___x_2091_ == 0)
{
uint8_t v_tag_2092_; 
lean_dec_ref(v_F_2072_);
lean_dec(v_fixedPrefixSize_2071_);
lean_dec(v_recFnName_2070_);
v_tag_2092_ = 0;
struct lean_results_1 _res = {v_e_2073_, v_tag_2092_};
return _res;
}
else
{
uint8_t v___x_2093_; lean_object* v___y_2095_; lean_object* v___y_2096_; lean_object* v___y_2097_; lean_object* v___y_2098_; lean_object* v___y_2099_; lean_object* v___y_2100_; lean_object* v___y_2101_; lean_object* v___y_2102_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v___x_2093_ = 0;
v___x_2136_ = lean_st_ref_get(v_a_2075_);
v___x_2137_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___redArg(v___x_2136_, v_e_2073_);
lean_dec(v___x_2136_);
if (lean_obj_tag(v___x_2137_) == 1)
{
lean_object* v_val_2138_; lean_object* v_fst_2139_; lean_object* v_snd_2140_; lean_object* v___y_2141_; uint8_t v___y_2142_; 
v_val_2138_ = lean_ctor_get(v___x_2137_, 0);
lean_inc(v_val_2138_);
lean_dec_ref_known(v___x_2137_, 1);
v_fst_2139_ = lean_ctor_get(v_val_2138_, 0);
lean_inc(v_fst_2139_);
v_snd_2140_ = lean_ctor_get(v_val_2138_, 1);
lean_inc(v_snd_2140_);
lean_dec(v_val_2138_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_LCtxId_isValid___redArg(v_snd_2140_, v_a_2078_);
v___y_2141_ = _res.v0;
v___y_2142_ = _res.v1;
}
lean_dec(v_snd_2140_);
if (v___y_2142_ == 0)
{
uint8_t v___x_2143_; 
v___x_2143_ = lean_unbox(v___y_2141_);
lean_dec(v___y_2141_);
if (v___x_2143_ == 0)
{
lean_dec(v_fst_2139_);
v___y_2095_ = v_a_2074_;
v___y_2096_ = v_a_2075_;
v___y_2097_ = v_a_2076_;
v___y_2098_ = v_a_2077_;
v___y_2099_ = v_a_2078_;
v___y_2100_ = v_a_2079_;
v___y_2101_ = v_a_2080_;
v___y_2102_ = v_a_2081_;
goto v___jp_2094_;
}
else
{
uint8_t v_tag_2144_; 
lean_dec_ref(v_e_2073_);
lean_dec_ref(v_F_2072_);
lean_dec(v_fixedPrefixSize_2071_);
lean_dec(v_recFnName_2070_);
v_tag_2144_ = 0;
struct lean_results_1 _res = {v_fst_2139_, v_tag_2144_};
return _res;
}
}
else
{
uint8_t v_tag_2145_; 
lean_dec(v_fst_2139_);
lean_dec_ref(v_e_2073_);
lean_dec_ref(v_F_2072_);
lean_dec(v_fixedPrefixSize_2071_);
lean_dec(v_recFnName_2070_);
v_tag_2145_ = 1;
struct lean_results_1 _res = {v___y_2141_, v_tag_2145_};
return _res;
}
}
else
{
lean_dec(v___x_2137_);
v___y_2095_ = v_a_2074_;
v___y_2096_ = v_a_2075_;
v___y_2097_ = v_a_2076_;
v___y_2098_ = v_a_2077_;
v___y_2099_ = v_a_2078_;
v___y_2100_ = v_a_2079_;
v___y_2101_ = v_a_2080_;
v___y_2102_ = v_a_2081_;
goto v___jp_2094_;
}
v___jp_2094_:
{
lean_object* v___y_2103_; uint8_t v___y_2104_; 
lean_inc_ref(v_e_2073_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo(v_recFnName_2070_, v_fixedPrefixSize_2071_, v_F_2072_, v_e_2073_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
v___y_2103_ = _res.v0;
v___y_2104_ = _res.v1;
}
if (v___y_2104_ == 0)
{
lean_object* v___f_2105_; lean_object* v___y_2106_; uint8_t v___y_2107_; 
lean_inc(v___y_2103_);
lean_inc_ref(v_e_2073_);
v___f_2105_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___lam__0___boxed), 11, 2);
lean_closure_set(v___f_2105_, 0, v_e_2073_);
lean_closure_set(v___f_2105_, 1, v___y_2103_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId(v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
v___y_2106_ = _res.v0;
v___y_2107_ = _res.v1;
}
if (v___y_2107_ == 0)
{
lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; uint8_t v___x_2114_; 
v___x_2108_ = lean_st_ref_take(v___y_2096_);
lean_inc(v___y_2103_);
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___y_2103_);
lean_ctor_set(v___x_2109_, 1, v___y_2106_);
v___x_2110_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4___redArg(v___x_2108_, v_e_2073_, v___x_2109_);
v___x_2111_ = lean_st_ref_put(v___y_2096_, v___x_2110_);
v___x_2112_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2101_);
v___x_2113_ = l_Lean_Elab_WF_debug_definition_wf_replaceRecApps;
v___x_2114_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__5(v___x_2112_, v___x_2113_);
lean_dec_ref(v___x_2112_);
if (v___x_2114_ == 0)
{
uint8_t v_tag_2115_; 
lean_dec_ref(v___f_2105_);
v_tag_2115_ = 0;
struct lean_results_1 _res = {v___y_2103_, v_tag_2115_};
return _res;
}
else
{
lean_object* v___x_2116_; uint8_t v_transparency_2117_; uint8_t v___x_2118_; uint8_t v___x_2119_; 
v___x_2116_ = l_Lean_Meta_Context_config(v___y_2099_);
v_transparency_2117_ = lean_ctor_get_uint8(v___x_2116_, 9);
lean_dec_ref(v___x_2116_);
v___x_2118_ = 0;
v___x_2119_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2117_, v___x_2118_);
if (v___x_2119_ == 0)
{
lean_object* v_keyedConfig_2120_; uint8_t v_trackZetaDelta_2121_; lean_object* v_zetaDeltaSet_2122_; lean_object* v_lctx_2123_; lean_object* v_localInstances_2124_; lean_object* v_defEqCtx_x3f_2125_; lean_object* v_synthPendingDepth_2126_; lean_object* v_customCanUnfoldPredicate_x3f_2127_; uint8_t v_univApprox_2128_; uint8_t v_inTypeClassResolution_2129_; uint8_t v_cacheInferType_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; 
v_keyedConfig_2120_ = lean_ctor_get(v___y_2099_, 0);
v_trackZetaDelta_2121_ = lean_ctor_get_uint8(v___y_2099_, sizeof(void*)*7);
v_zetaDeltaSet_2122_ = lean_ctor_get(v___y_2099_, 1);
v_lctx_2123_ = lean_ctor_get(v___y_2099_, 2);
v_localInstances_2124_ = lean_ctor_get(v___y_2099_, 3);
v_defEqCtx_x3f_2125_ = lean_ctor_get(v___y_2099_, 4);
v_synthPendingDepth_2126_ = lean_ctor_get(v___y_2099_, 5);
v_customCanUnfoldPredicate_x3f_2127_ = lean_ctor_get(v___y_2099_, 6);
v_univApprox_2128_ = lean_ctor_get_uint8(v___y_2099_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2129_ = lean_ctor_get_uint8(v___y_2099_, sizeof(void*)*7 + 2);
v_cacheInferType_2130_ = lean_ctor_get_uint8(v___y_2099_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2120_);
v___x_2131_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2118_, v_keyedConfig_2120_);
lean_inc(v_customCanUnfoldPredicate_x3f_2127_);
lean_inc(v_synthPendingDepth_2126_);
lean_inc(v_defEqCtx_x3f_2125_);
lean_inc_ref(v_localInstances_2124_);
lean_inc_ref(v_lctx_2123_);
lean_inc(v_zetaDeltaSet_2122_);
v___x_2132_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2132_, 0, v___x_2131_);
lean_ctor_set(v___x_2132_, 1, v_zetaDeltaSet_2122_);
lean_ctor_set(v___x_2132_, 2, v_lctx_2123_);
lean_ctor_set(v___x_2132_, 3, v_localInstances_2124_);
lean_ctor_set(v___x_2132_, 4, v_defEqCtx_x3f_2125_);
lean_ctor_set(v___x_2132_, 5, v_synthPendingDepth_2126_);
lean_ctor_set(v___x_2132_, 6, v_customCanUnfoldPredicate_x3f_2127_);
lean_ctor_set_uint8(v___x_2132_, sizeof(void*)*7, v_trackZetaDelta_2121_);
lean_ctor_set_uint8(v___x_2132_, sizeof(void*)*7 + 1, v_univApprox_2128_);
lean_ctor_set_uint8(v___x_2132_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2129_);
lean_ctor_set_uint8(v___x_2132_, sizeof(void*)*7 + 3, v_cacheInferType_2130_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg(v___f_2105_, v___x_2093_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___x_2132_, v___y_2100_, v___y_2101_, v___y_2102_);
v___x_2133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2133_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2132_, 7);
v___y_2084_ = v___y_2103_;
v___y_2085_ = v___x_2133_;
goto v___jp_2083_;
}
else
{
lean_object* v___x_2134_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg(v___f_2105_, v___x_2093_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
v___x_2134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2134_, 0, _res.v0);
}
v___y_2084_ = v___y_2103_;
v___y_2085_ = v___x_2134_;
goto v___jp_2083_;
}
}
}
else
{
uint8_t v_tag_2135_; 
lean_dec_ref(v___f_2105_);
lean_dec(v___y_2103_);
lean_dec_ref(v_e_2073_);
v_tag_2135_ = 1;
struct lean_results_1 _res = {v___y_2106_, v_tag_2135_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2073_);
struct lean_results_1 _res = {v___y_2103_, v___y_2104_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2146_; 
lean_dec_ref(v_e_2073_);
lean_dec_ref(v_F_2072_);
lean_dec(v_fixedPrefixSize_2071_);
lean_dec(v_recFnName_2070_);
v_tag_2146_ = 1;
struct lean_results_1 _res = {v___y_2089_, v_tag_2146_};
return _res;
}
v___jp_2083_:
{
if (lean_ptr_tag(v___y_2085_) == 0)
{
uint8_t v_tag_2086_; 
lean_dec_ref_known(v___y_2085_, 1);
v_tag_2086_ = 0;
struct lean_results_1 _res = {v___y_2084_, v_tag_2086_};
return _res;
}
else
{
lean_object* v_a_2087_; uint8_t v_tag_2088_; 
lean_dec_ref(v___y_2084_);
v_a_2087_ = lean_ctor_get(v___y_2085_, 0);
lean_inc(v_a_2087_);
lean_dec_ref_known(v___y_2085_, 1);
v_tag_2088_ = 1;
struct lean_results_1 _res = {v_a_2087_, v_tag_2088_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___lam__2(lean_object* v_body_2147_, lean_object* v_recFnName_2148_, lean_object* v_fixedPrefixSize_2149_, lean_object* v_F_2150_, lean_object* v_x_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_){
_start:
{
lean_object* v___x_2161_; 
v___x_2161_ = lean_expr_instantiate1(v_body_2147_, v_x_2151_);
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_2148_, v_fixedPrefixSize_2149_, v_F_2150_, v___x_2161_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__1___boxed(lean_object* v_recFnName_2164_, lean_object* v_fixedPrefixSize_2165_, lean_object* v_F_2166_, lean_object* v_sz_2167_, lean_object* v_i_2168_, lean_object* v_bs_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
size_t v_sz_boxed_2179_; size_t v_i_boxed_2180_; lean_object* v_res_2181_; 
v_sz_boxed_2179_ = lean_unbox_usize(v_sz_2167_);
lean_dec(v_sz_2167_);
v_i_boxed_2180_ = lean_unbox_usize(v_i_2168_);
lean_dec(v_i_2168_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__1(v_recFnName_2164_, v_fixedPrefixSize_2165_, v_F_2166_, v_sz_boxed_2179_, v_i_boxed_2180_, v_bs_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
v_res_2181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2181_, 0, _res.v0);
}
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec(v___y_2173_);
lean_dec_ref(v___y_2172_);
lean_dec(v___y_2171_);
lean_dec(v___y_2170_);
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14___boxed(lean_object* v_recFnName_2182_, lean_object* v_fixedPrefixSize_2183_, lean_object* v_e_2184_, lean_object* v_as_2185_, lean_object* v_bs_2186_, lean_object* v_i_2187_, lean_object* v_cs_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_){
_start:
{
lean_object* v_res_2198_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__14(v_recFnName_2182_, v_fixedPrefixSize_2183_, v_e_2184_, v_as_2185_, v_bs_2186_, v_i_2187_, v_cs_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_);
v_res_2198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2198_, 0, _res.v0);
}
lean_dec(v___y_2196_);
lean_dec_ref(v___y_2195_);
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
lean_dec(v___y_2192_);
lean_dec_ref(v___y_2191_);
lean_dec(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v_bs_2186_);
lean_dec_ref(v_as_2185_);
return v_res_2198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___boxed(lean_object* v_recFnName_2199_, lean_object* v_fixedPrefixSize_2200_, lean_object* v_F_2201_, lean_object* v_e_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_){
_start:
{
lean_object* v_res_2212_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp(v_recFnName_2199_, v_fixedPrefixSize_2200_, v_F_2201_, v_e_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_);
v_res_2212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2212_, 0, _res.v0);
}
lean_dec(v_a_2210_);
lean_dec_ref(v_a_2209_);
lean_dec(v_a_2208_);
lean_dec_ref(v_a_2207_);
lean_dec(v_a_2206_);
lean_dec_ref(v_a_2205_);
lean_dec(v_a_2204_);
lean_dec(v_a_2203_);
return v_res_2212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop___boxed(lean_object* v_recFnName_2213_, lean_object* v_fixedPrefixSize_2214_, lean_object* v_F_2215_, lean_object* v_e_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_){
_start:
{
lean_object* v_res_2226_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_2213_, v_fixedPrefixSize_2214_, v_F_2215_, v_e_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_, v_a_2224_);
v_res_2226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2226_, 0, _res.v0);
}
lean_dec(v_a_2224_);
lean_dec_ref(v_a_2223_);
lean_dec(v_a_2222_);
lean_dec_ref(v_a_2221_);
lean_dec(v_a_2220_);
lean_dec_ref(v_a_2219_);
lean_dec(v_a_2218_);
lean_dec(v_a_2217_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___boxed(lean_object* v_recFnName_2227_, lean_object* v_fixedPrefixSize_2228_, lean_object* v_F_2229_, lean_object* v_e_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_){
_start:
{
lean_object* v_res_2240_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec(v_recFnName_2227_, v_fixedPrefixSize_2228_, v_F_2229_, v_e_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
v_res_2240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2240_, 0, _res.v0);
}
lean_dec(v_a_2238_);
lean_dec_ref(v_a_2237_);
lean_dec(v_a_2236_);
lean_dec_ref(v_a_2235_);
lean_dec(v_a_2234_);
lean_dec_ref(v_a_2233_);
lean_dec(v_a_2232_);
lean_dec(v_a_2231_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo___boxed(lean_object* v_recFnName_2241_, lean_object* v_fixedPrefixSize_2242_, lean_object* v_F_2243_, lean_object* v_e_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_){
_start:
{
lean_object* v_res_2254_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo(v_recFnName_2241_, v_fixedPrefixSize_2242_, v_F_2243_, v_e_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_);
v_res_2254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2254_, 0, _res.v0);
}
lean_dec(v_a_2252_);
lean_dec_ref(v_a_2251_);
lean_dec(v_a_2250_);
lean_dec_ref(v_a_2249_);
lean_dec(v_a_2248_);
lean_dec_ref(v_a_2247_);
lean_dec(v_a_2246_);
lean_dec(v_a_2245_);
return v_res_2254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7(lean_object* v_00_u03b1_2255_, lean_object* v_k_2256_, uint8_t v_allowLevelAssignments_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___redArg(v_k_2256_, v_allowLevelAssignments_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7___boxed(lean_object* v_00_u03b1_2269_, lean_object* v_k_2270_, lean_object* v_allowLevelAssignments_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2281_; lean_object* v_res_2282_; 
v_allowLevelAssignments_boxed_2281_ = lean_unbox(v_allowLevelAssignments_2271_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__7(v_00_u03b1_2269_, v_k_2270_, v_allowLevelAssignments_boxed_2281_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_);
v_res_2282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2282_, 0, _res.v0);
}
lean_dec(v___y_2279_);
lean_dec_ref(v___y_2278_);
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec(v___y_2275_);
lean_dec_ref(v___y_2274_);
lean_dec(v___y_2273_);
lean_dec(v___y_2272_);
return v_res_2282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10(lean_object* v_00_u03b1_2283_, lean_object* v_name_2284_, uint8_t v_bi_2285_, lean_object* v_type_2286_, lean_object* v_k_2287_, uint8_t v_kind_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___redArg(v_name_2284_, v_bi_2285_, v_type_2286_, v_k_2287_, v_kind_2288_, v___y_2289_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10___boxed(lean_object* v_00_u03b1_2300_, lean_object* v_name_2301_, lean_object* v_bi_2302_, lean_object* v_type_2303_, lean_object* v_k_2304_, lean_object* v_kind_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_){
_start:
{
uint8_t v_bi_boxed_2315_; uint8_t v_kind_boxed_2316_; lean_object* v_res_2317_; 
v_bi_boxed_2315_ = lean_unbox(v_bi_2302_);
v_kind_boxed_2316_ = lean_unbox(v_kind_2305_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__10(v_00_u03b1_2300_, v_name_2301_, v_bi_boxed_2315_, v_type_2303_, v_k_2304_, v_kind_boxed_2316_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_);
v_res_2317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2317_, 0, _res.v0);
}
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
lean_dec(v___y_2311_);
lean_dec_ref(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec_ref(v___y_2308_);
lean_dec(v___y_2307_);
lean_dec(v___y_2306_);
return v_res_2317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12(lean_object* v_00_u03b1_2318_, lean_object* v_e_2319_, lean_object* v_maxFVars_2320_, lean_object* v_k_2321_, uint8_t v_cleanupAnnotations_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_){
_start:
{
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___redArg(v_e_2319_, v_maxFVars_2320_, v_k_2321_, v_cleanupAnnotations_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12___boxed(lean_object* v_00_u03b1_2334_, lean_object* v_e_2335_, lean_object* v_maxFVars_2336_, lean_object* v_k_2337_, lean_object* v_cleanupAnnotations_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2348_; lean_object* v_res_2349_; 
v_cleanupAnnotations_boxed_2348_ = lean_unbox(v_cleanupAnnotations_2338_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__12(v_00_u03b1_2334_, v_e_2335_, v_maxFVars_2336_, v_k_2337_, v_cleanupAnnotations_boxed_2348_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_);
v_res_2349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2349_, 0, _res.v0);
}
lean_dec(v___y_2346_);
lean_dec_ref(v___y_2345_);
lean_dec(v___y_2344_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2342_);
lean_dec_ref(v___y_2341_);
lean_dec(v___y_2340_);
lean_dec(v___y_2339_);
return v_res_2349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__0(lean_object* v_inst_2350_, lean_object* v_R_2351_, lean_object* v_a_2352_, lean_object* v_b_2353_){
_start:
{
lean_object* v___x_2354_; 
v___x_2354_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__0___redArg(v_a_2352_, v_b_2353_);
return v___x_2354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2(lean_object* v_cls_2355_, lean_object* v_msg_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg(v_cls_2355_, v_msg_2356_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___boxed(lean_object* v_cls_2368_, lean_object* v_msg_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_){
_start:
{
lean_object* v_res_2379_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2(v_cls_2368_, v_msg_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_);
v_res_2379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2379_, 0, _res.v0);
}
lean_dec(v___y_2377_);
lean_dec_ref(v___y_2376_);
lean_dec(v___y_2375_);
lean_dec_ref(v___y_2374_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec(v___y_2370_);
return v_res_2379_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4(lean_object* v_00_u03b2_2380_, lean_object* v_m_2381_, lean_object* v_a_2382_, lean_object* v_b_2383_){
_start:
{
lean_object* v___x_2384_; 
v___x_2384_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4___redArg(v_m_2381_, v_a_2382_, v_b_2383_);
return v___x_2384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6(lean_object* v_00_u03b1_2385_, lean_object* v_msg_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___redArg(v_msg_2386_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6___boxed(lean_object* v_00_u03b1_2398_, lean_object* v_msg_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_){
_start:
{
lean_object* v_res_2409_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__6(v_00_u03b1_2398_, v_msg_2399_, v___y_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v_res_2409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2409_, 0, _res.v0);
}
lean_dec(v___y_2407_);
lean_dec_ref(v___y_2406_);
lean_dec(v___y_2405_);
lean_dec_ref(v___y_2404_);
lean_dec(v___y_2403_);
lean_dec_ref(v___y_2402_);
lean_dec(v___y_2401_);
lean_dec(v___y_2400_);
return v_res_2409_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8(lean_object* v_00_u03b2_2410_, lean_object* v_m_2411_, lean_object* v_a_2412_){
_start:
{
lean_object* v___x_2413_; 
v___x_2413_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___redArg(v_m_2411_, v_a_2412_);
return v___x_2413_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8___boxed(lean_object* v_00_u03b2_2414_, lean_object* v_m_2415_, lean_object* v_a_2416_){
_start:
{
lean_object* v_res_2417_; 
v_res_2417_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8(v_00_u03b2_2414_, v_m_2415_, v_a_2416_);
lean_dec_ref(v_a_2416_);
lean_dec_ref(v_m_2415_);
return v_res_2417_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15(lean_object* v_00_u03b1_2418_, lean_object* v_name_2419_, lean_object* v_type_2420_, lean_object* v_val_2421_, lean_object* v_k_2422_, uint8_t v_nondep_2423_, uint8_t v_kind_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___redArg(v_name_2419_, v_type_2420_, v_val_2421_, v_k_2422_, v_nondep_2423_, v_kind_2424_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15___boxed(lean_object* v_00_u03b1_2436_, lean_object* v_name_2437_, lean_object* v_type_2438_, lean_object* v_val_2439_, lean_object* v_k_2440_, lean_object* v_nondep_2441_, lean_object* v_kind_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_){
_start:
{
uint8_t v_nondep_boxed_2452_; uint8_t v_kind_boxed_2453_; lean_object* v_res_2454_; 
v_nondep_boxed_2452_ = lean_unbox(v_nondep_2441_);
v_kind_boxed_2453_ = lean_unbox(v_kind_2442_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__11_spec__15(v_00_u03b1_2436_, v_name_2437_, v_type_2438_, v_val_2439_, v_k_2440_, v_nondep_boxed_2452_, v_kind_boxed_2453_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_);
v_res_2454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2454_, 0, _res.v0);
}
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2449_);
lean_dec(v___y_2448_);
lean_dec_ref(v___y_2447_);
lean_dec(v___y_2446_);
lean_dec_ref(v___y_2445_);
lean_dec(v___y_2444_);
lean_dec(v___y_2443_);
return v_res_2454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20(lean_object* v_declName_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___redArg(v_declName_2455_, v___y_2463_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20___boxed(lean_object* v_declName_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_){
_start:
{
lean_object* v_res_2477_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__20(v_declName_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_);
v_res_2477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2477_, 0, _res.v0);
}
lean_dec(v___y_2475_);
lean_dec_ref(v___y_2474_);
lean_dec(v___y_2473_);
lean_dec_ref(v___y_2472_);
lean_dec(v___y_2471_);
lean_dec_ref(v___y_2470_);
lean_dec(v___y_2469_);
lean_dec(v___y_2468_);
return v_res_2477_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4(lean_object* v_00_u03b2_2478_, lean_object* v_a_2479_, lean_object* v_x_2480_){
_start:
{
uint8_t v___x_2481_; 
v___x_2481_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___redArg(v_a_2479_, v_x_2480_);
return v___x_2481_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4___boxed(lean_object* v_00_u03b2_2482_, lean_object* v_a_2483_, lean_object* v_x_2484_){
_start:
{
uint8_t v_res_2485_; lean_object* v_r_2486_; 
v_res_2485_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__4(v_00_u03b2_2482_, v_a_2483_, v_x_2484_);
lean_dec(v_x_2484_);
lean_dec_ref(v_a_2483_);
v_r_2486_ = lean_box(v_res_2485_);
return v_r_2486_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5(lean_object* v_00_u03b2_2487_, lean_object* v_data_2488_){
_start:
{
lean_object* v___x_2489_; 
v___x_2489_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5___redArg(v_data_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__6(lean_object* v_00_u03b2_2490_, lean_object* v_a_2491_, lean_object* v_b_2492_, lean_object* v_x_2493_){
_start:
{
lean_object* v___x_2494_; 
v___x_2494_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__6___redArg(v_a_2491_, v_b_2492_, v_x_2493_);
return v___x_2494_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11(lean_object* v_00_u03b2_2495_, lean_object* v_a_2496_, lean_object* v_x_2497_){
_start:
{
lean_object* v___x_2498_; 
v___x_2498_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___redArg(v_a_2496_, v_x_2497_);
return v___x_2498_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11___boxed(lean_object* v_00_u03b2_2499_, lean_object* v_a_2500_, lean_object* v_x_2501_){
_start:
{
lean_object* v_res_2502_; 
v_res_2502_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__8_spec__11(v_00_u03b2_2499_, v_a_2500_, v_x_2501_);
lean_dec(v_x_2501_);
lean_dec_ref(v_a_2500_);
return v_res_2502_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12(lean_object* v_00_u03b2_2503_, lean_object* v_i_2504_, lean_object* v_source_2505_, lean_object* v_target_2506_){
_start:
{
lean_object* v___x_2507_; 
v___x_2507_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12___redArg(v_i_2504_, v_source_2505_, v_target_2506_);
return v___x_2507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21(lean_object* v_00_u03b1_2508_, lean_object* v_constName_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___redArg(v_constName_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_, v___y_2517_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21___boxed(lean_object* v_00_u03b1_2521_, lean_object* v_constName_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_){
_start:
{
lean_object* v_res_2532_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21(v_00_u03b1_2521_, v_constName_2522_, v___y_2523_, v___y_2524_, v___y_2525_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_, v___y_2530_);
v_res_2532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2532_, 0, _res.v0);
}
lean_dec(v___y_2530_);
lean_dec_ref(v___y_2529_);
lean_dec(v___y_2528_);
lean_dec_ref(v___y_2527_);
lean_dec(v___y_2526_);
lean_dec_ref(v___y_2525_);
lean_dec(v___y_2524_);
lean_dec(v___y_2523_);
return v_res_2532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12_spec__21(lean_object* v_00_u03b2_2533_, lean_object* v_x_2534_, lean_object* v_x_2535_){
_start:
{
lean_object* v___x_2536_; 
v___x_2536_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__4_spec__5_spec__12_spec__21___redArg(v_x_2534_, v_x_2535_);
return v___x_2536_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26(lean_object* v_00_u03b1_2537_, lean_object* v_ref_2538_, lean_object* v_constName_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___redArg(v_ref_2538_, v_constName_2539_, v___y_2540_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26___boxed(lean_object* v_00_u03b1_2551_, lean_object* v_ref_2552_, lean_object* v_constName_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
lean_object* v_res_2563_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26(v_00_u03b1_2551_, v_ref_2552_, v_constName_2553_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_);
v_res_2563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2563_, 0, _res.v0);
}
lean_dec(v___y_2561_);
lean_dec_ref(v___y_2560_);
lean_dec(v___y_2559_);
lean_dec_ref(v___y_2558_);
lean_dec(v___y_2557_);
lean_dec_ref(v___y_2556_);
lean_dec(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec(v_ref_2552_);
return v_res_2563_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28(lean_object* v_00_u03b1_2564_, lean_object* v_ref_2565_, lean_object* v_msg_2566_, lean_object* v_declHint_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___redArg(v_ref_2565_, v_msg_2566_, v_declHint_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28___boxed(lean_object* v_00_u03b1_2579_, lean_object* v_ref_2580_, lean_object* v_msg_2581_, lean_object* v_declHint_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_){
_start:
{
lean_object* v_res_2592_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28(v_00_u03b1_2579_, v_ref_2580_, v_msg_2581_, v_declHint_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_);
v_res_2592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2592_, 0, _res.v0);
}
lean_dec(v___y_2590_);
lean_dec_ref(v___y_2589_);
lean_dec(v___y_2588_);
lean_dec_ref(v___y_2587_);
lean_dec(v___y_2586_);
lean_dec_ref(v___y_2585_);
lean_dec(v___y_2584_);
lean_dec(v___y_2583_);
lean_dec(v_ref_2580_);
return v_res_2592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30(lean_object* v_msg_2593_, lean_object* v_declHint_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg(v_msg_2593_, v_declHint_2594_, v___y_2602_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___boxed(lean_object* v_msg_2606_, lean_object* v_declHint_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_){
_start:
{
lean_object* v_res_2617_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30(v_msg_2606_, v_declHint_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_, v___y_2613_, v___y_2614_, v___y_2615_);
v_res_2617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2617_, 0, _res.v0);
}
lean_dec(v___y_2615_);
lean_dec_ref(v___y_2614_);
lean_dec(v___y_2613_);
lean_dec_ref(v___y_2612_);
lean_dec(v___y_2611_);
lean_dec_ref(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec(v___y_2608_);
return v_res_2617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30(lean_object* v_00_u03b1_2618_, lean_object* v_ref_2619_, lean_object* v_msg_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___redArg(v_ref_2619_, v_msg_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_, v___y_2628_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30___boxed(lean_object* v_00_u03b1_2632_, lean_object* v_ref_2633_, lean_object* v_msg_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_){
_start:
{
lean_object* v_res_2644_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__30(v_00_u03b1_2632_, v_ref_2633_, v_msg_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
v_res_2644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2644_, 0, _res.v0);
}
lean_dec(v___y_2642_);
lean_dec_ref(v___y_2641_);
lean_dec(v___y_2640_);
lean_dec_ref(v___y_2639_);
lean_dec(v___y_2638_);
lean_dec_ref(v___y_2637_);
lean_dec(v___y_2636_);
lean_dec(v___y_2635_);
lean_dec(v_ref_2633_);
return v_res_2644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___redArg(lean_object* v_cls_2645_, lean_object* v_msg_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
lean_object* v_ref_2652_; lean_object* v___y_2653_; uint8_t v___y_2654_; lean_object* v___x_2655_; lean_object* v_traceState_2656_; lean_object* v_env_2657_; lean_object* v_nextMacroScope_2658_; lean_object* v_ngen_2659_; lean_object* v_auxDeclNGen_2660_; lean_object* v_cache_2661_; lean_object* v_recordedDeps_2662_; lean_object* v_messages_2663_; lean_object* v_infoState_2664_; lean_object* v_snapshotTasks_2665_; lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2693_; 
v_ref_2652_ = lean_ctor_get(v___y_2649_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1(v_msg_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_);
v___y_2653_ = _res.v0;
v___y_2654_ = _res.v1;
}
v___x_2655_ = lean_st_ref_take(v___y_2650_);
v_traceState_2656_ = lean_ctor_get(v___x_2655_, 4);
v_env_2657_ = lean_ctor_get(v___x_2655_, 0);
v_nextMacroScope_2658_ = lean_ctor_get(v___x_2655_, 1);
v_ngen_2659_ = lean_ctor_get(v___x_2655_, 2);
v_auxDeclNGen_2660_ = lean_ctor_get(v___x_2655_, 3);
v_cache_2661_ = lean_ctor_get(v___x_2655_, 5);
v_recordedDeps_2662_ = lean_ctor_get(v___x_2655_, 6);
v_messages_2663_ = lean_ctor_get(v___x_2655_, 7);
v_infoState_2664_ = lean_ctor_get(v___x_2655_, 8);
v_snapshotTasks_2665_ = lean_ctor_get(v___x_2655_, 9);
v_isSharedCheck_2693_ = !lean_is_exclusive(v___x_2655_);
if (v_isSharedCheck_2693_ == 0)
{
v___x_2667_ = v___x_2655_;
v_isShared_2668_ = v_isSharedCheck_2693_;
goto v_resetjp_2666_;
}
else
{
lean_inc(v_snapshotTasks_2665_);
lean_inc(v_infoState_2664_);
lean_inc(v_messages_2663_);
lean_inc(v_recordedDeps_2662_);
lean_inc(v_cache_2661_);
lean_inc(v_traceState_2656_);
lean_inc(v_auxDeclNGen_2660_);
lean_inc(v_ngen_2659_);
lean_inc(v_nextMacroScope_2658_);
lean_inc(v_env_2657_);
lean_dec(v___x_2655_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2693_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
uint64_t v_tid_2669_; lean_object* v_traces_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2692_; 
v_tid_2669_ = lean_ctor_get_uint64(v_traceState_2656_, sizeof(void*)*1);
v_traces_2670_ = lean_ctor_get(v_traceState_2656_, 0);
v_isSharedCheck_2692_ = !lean_is_exclusive(v_traceState_2656_);
if (v_isSharedCheck_2692_ == 0)
{
v___x_2672_ = v_traceState_2656_;
v_isShared_2673_ = v_isSharedCheck_2692_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_traces_2670_);
lean_dec(v_traceState_2656_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2692_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v___x_2674_; lean_object* v___x_2675_; double v___x_2676_; uint8_t v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2685_; 
v___x_2674_ = lean_box(0);
v___x_2675_ = lean_box(0);
v___x_2676_ = lean_float_of_bits(0ULL);
v___x_2677_ = 0;
v___x_2678_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__0));
v___x_2679_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2679_, 0, v_cls_2645_);
lean_ctor_set(v___x_2679_, 1, v___x_2675_);
lean_ctor_set(v___x_2679_, 2, v___x_2678_);
lean_ctor_set_float(v___x_2679_, sizeof(void*)*3, v___x_2676_);
lean_ctor_set_float(v___x_2679_, sizeof(void*)*3 + 8, v___x_2676_);
lean_ctor_set_uint8(v___x_2679_, sizeof(void*)*3 + 16, v___x_2677_);
v___x_2680_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec_spec__2___redArg___closed__1));
v___x_2681_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2681_, 0, v___x_2679_);
lean_ctor_set(v___x_2681_, 1, v___y_2653_);
lean_ctor_set(v___x_2681_, 2, v___x_2680_);
lean_inc(v_ref_2652_);
v___x_2682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2682_, 0, v_ref_2652_);
lean_ctor_set(v___x_2682_, 1, v___x_2681_);
v___x_2683_ = l_Lean_PersistentArray_push___redArg(v_traces_2670_, v___x_2682_);
if (v_isShared_2673_ == 0)
{
lean_ctor_set(v___x_2672_, 0, v___x_2683_);
v___x_2685_ = v___x_2672_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v___x_2683_);
lean_ctor_set_uint64(v_reuseFailAlloc_2691_, sizeof(void*)*1, v_tid_2669_);
v___x_2685_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
lean_object* v___x_2687_; 
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 4, v___x_2685_);
v___x_2687_ = v___x_2667_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v_env_2657_);
lean_ctor_set(v_reuseFailAlloc_2690_, 1, v_nextMacroScope_2658_);
lean_ctor_set(v_reuseFailAlloc_2690_, 2, v_ngen_2659_);
lean_ctor_set(v_reuseFailAlloc_2690_, 3, v_auxDeclNGen_2660_);
lean_ctor_set(v_reuseFailAlloc_2690_, 4, v___x_2685_);
lean_ctor_set(v_reuseFailAlloc_2690_, 5, v_cache_2661_);
lean_ctor_set(v_reuseFailAlloc_2690_, 6, v_recordedDeps_2662_);
lean_ctor_set(v_reuseFailAlloc_2690_, 7, v_messages_2663_);
lean_ctor_set(v_reuseFailAlloc_2690_, 8, v_infoState_2664_);
lean_ctor_set(v_reuseFailAlloc_2690_, 9, v_snapshotTasks_2665_);
v___x_2687_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
lean_object* v___x_2688_; uint8_t v_tag_2689_; 
v___x_2688_ = lean_st_ref_put(v___y_2650_, v___x_2687_);
v_tag_2689_ = 0;
struct lean_results_1 _res = {v___x_2674_, v_tag_2689_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___redArg___boxed(lean_object* v_cls_2694_, lean_object* v_msg_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_){
_start:
{
lean_object* v_res_2701_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___redArg(v_cls_2694_, v_msg_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_);
v_res_2701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2701_, 0, _res.v0);
}
lean_dec(v___y_2699_);
lean_dec_ref(v___y_2698_);
lean_dec(v___y_2697_);
lean_dec_ref(v___y_2696_);
return v_res_2701_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__0(void){
_start:
{
lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2702_ = lean_box(0);
v___x_2703_ = lean_unsigned_to_nat(16u);
v___x_2704_ = lean_mk_array(v___x_2703_, v___x_2702_);
return v___x_2704_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__1(void){
_start:
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2705_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__0, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__0);
v___x_2706_ = lean_unsigned_to_nat(0u);
v___x_2707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2707_, 0, v___x_2706_);
lean_ctor_set(v___x_2707_, 1, v___x_2705_);
return v___x_2707_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__3(void){
_start:
{
lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2709_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__2));
v___x_2710_ = l_Lean_stringToMessageData(v___x_2709_);
return v___x_2710_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__5(void){
_start:
{
lean_object* v___x_2712_; lean_object* v___x_2713_; 
v___x_2712_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__4));
v___x_2713_ = l_Lean_stringToMessageData(v___x_2712_);
return v___x_2713_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__7(void){
_start:
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2715_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__6));
v___x_2716_ = l_Lean_stringToMessageData(v___x_2715_);
return v___x_2716_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps(lean_object* v_recFnName_2717_, lean_object* v_fixedPrefixSize_2718_, lean_object* v_F_2719_, lean_object* v_e_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_){
_start:
{
lean_object* v___y_2729_; lean_object* v___y_2730_; lean_object* v___y_2731_; lean_object* v___y_2732_; lean_object* v___y_2733_; lean_object* v___y_2734_; lean_object* v_toCold_2743_; lean_object* v_options_2744_; uint8_t v_hasTrace_2745_; 
v_toCold_2743_ = lean_ctor_get(v_a_2725_, 0);
v_options_2744_ = lean_ctor_get(v_toCold_2743_, 2);
v_hasTrace_2745_ = lean_ctor_get_uint8(v_options_2744_, sizeof(void*)*1);
if (v_hasTrace_2745_ == 0)
{
v___y_2729_ = v_a_2721_;
v___y_2730_ = v_a_2722_;
v___y_2731_ = v_a_2723_;
v___y_2732_ = v_a_2724_;
v___y_2733_ = v_a_2725_;
v___y_2734_ = v_a_2726_;
goto v___jp_2728_;
}
else
{
lean_object* v_inheritedTraceOptions_2746_; lean_object* v_cls_2747_; lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v_options_2754_; lean_object* v_inheritedTraceOptions_2755_; lean_object* v___y_2756_; lean_object* v___x_2771_; uint8_t v___x_2772_; 
v_inheritedTraceOptions_2746_ = lean_ctor_get(v_toCold_2743_, 11);
v_cls_2747_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__0));
v___x_2771_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3);
v___x_2772_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2746_, v_options_2744_, v___x_2771_);
if (v___x_2772_ == 0)
{
v___y_2749_ = v_a_2721_;
v___y_2750_ = v_a_2722_;
v___y_2751_ = v_a_2723_;
v___y_2752_ = v_a_2724_;
v___y_2753_ = v_a_2725_;
v_options_2754_ = v_options_2744_;
v_inheritedTraceOptions_2755_ = v_inheritedTraceOptions_2746_;
v___y_2756_ = v_a_2726_;
goto v___jp_2748_;
}
else
{
lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___y_2776_; uint8_t v___y_2777_; 
v___x_2773_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__7, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__7_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__7);
lean_inc_ref(v_e_2720_);
v___x_2774_ = l_Lean_indentExpr(v_e_2720_);
v___x_2775_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2775_, 0, v___x_2773_);
lean_ctor_set(v___x_2775_, 1, v___x_2774_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___redArg(v_cls_2747_, v___x_2775_, v_a_2723_, v_a_2724_, v_a_2725_, v_a_2726_);
v___y_2776_ = _res.v0;
v___y_2777_ = _res.v1;
}
if (v___y_2777_ == 0)
{
lean_dec(v___y_2776_);
v___y_2749_ = v_a_2721_;
v___y_2750_ = v_a_2722_;
v___y_2751_ = v_a_2723_;
v___y_2752_ = v_a_2724_;
v___y_2753_ = v_a_2725_;
v_options_2754_ = v_options_2744_;
v_inheritedTraceOptions_2755_ = v_inheritedTraceOptions_2746_;
v___y_2756_ = v_a_2726_;
goto v___jp_2748_;
}
else
{
uint8_t v_tag_2778_; 
lean_dec_ref(v_e_2720_);
lean_dec_ref(v_F_2719_);
lean_dec(v_fixedPrefixSize_2718_);
lean_dec(v_recFnName_2717_);
v_tag_2778_ = 1;
struct lean_results_1 _res = {v___y_2776_, v_tag_2778_};
return _res;
}
}
v___jp_2748_:
{
lean_object* v___x_2757_; uint8_t v___x_2758_; 
v___x_2757_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processRec___closed__3);
v___x_2758_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2755_, v_options_2754_, v___x_2757_);
if (v___x_2758_ == 0)
{
v___y_2729_ = v___y_2749_;
v___y_2730_ = v___y_2750_;
v___y_2731_ = v___y_2751_;
v___y_2732_ = v___y_2752_;
v___y_2733_ = v___y_2753_;
v___y_2734_ = v___y_2756_;
goto v___jp_2728_;
}
else
{
lean_object* v___x_2759_; 
lean_inc_ref(v_F_2719_);
v___x_2759_ = lean_infer_type(v_F_2719_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2756_);
if (lean_ptr_tag(v___x_2759_) == 0)
{
lean_object* v_a_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___y_2768_; uint8_t v___y_2769_; 
v_a_2760_ = lean_ctor_get(v___x_2759_, 0);
lean_inc(v_a_2760_);
lean_dec_ref_known(v___x_2759_, 1);
v___x_2761_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__3);
lean_inc_ref(v_F_2719_);
v___x_2762_ = l_Lean_MessageData_ofExpr(v_F_2719_);
v___x_2763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2763_, 0, v___x_2761_);
lean_ctor_set(v___x_2763_, 1, v___x_2762_);
v___x_2764_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__5, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__5);
v___x_2765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2765_, 0, v___x_2763_);
lean_ctor_set(v___x_2765_, 1, v___x_2764_);
v___x_2766_ = l_Lean_indentExpr(v_a_2760_);
v___x_2767_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2765_);
lean_ctor_set(v___x_2767_, 1, v___x_2766_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___redArg(v_cls_2747_, v___x_2767_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2756_);
v___y_2768_ = _res.v0;
v___y_2769_ = _res.v1;
}
if (v___y_2769_ == 0)
{
lean_dec(v___y_2768_);
v___y_2729_ = v___y_2749_;
v___y_2730_ = v___y_2750_;
v___y_2731_ = v___y_2751_;
v___y_2732_ = v___y_2752_;
v___y_2733_ = v___y_2753_;
v___y_2734_ = v___y_2756_;
goto v___jp_2728_;
}
else
{
uint8_t v_tag_2770_; 
lean_dec_ref(v_e_2720_);
lean_dec_ref(v_F_2719_);
lean_dec(v_fixedPrefixSize_2718_);
lean_dec(v_recFnName_2717_);
v_tag_2770_ = 1;
struct lean_results_1 _res = {v___y_2768_, v_tag_2770_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2720_);
lean_dec_ref(v_F_2719_);
lean_dec(v_fixedPrefixSize_2718_);
lean_dec(v_recFnName_2717_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2759_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2759_);
lean_dec_ref(v___x_2759_);
return _res;
}
}
}
}
v___jp_2728_:
{
lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___y_2738_; uint8_t v___y_2739_; 
v___x_2735_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__1, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___closed__1);
v___x_2736_ = lean_st_mk_ref(v___x_2735_);
v___x_2737_ = lean_st_mk_ref(v___x_2735_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop(v_recFnName_2717_, v_fixedPrefixSize_2718_, v_F_2719_, v_e_2720_, v___x_2737_, v___x_2736_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2738_ = _res.v0;
v___y_2739_ = _res.v1;
}
if (v___y_2739_ == 0)
{
lean_object* v___x_2740_; lean_object* v___x_2741_; uint8_t v_tag_2742_; 
v___x_2740_ = lean_st_ref_get(v___x_2737_);
lean_dec(v___x_2737_);
lean_dec(v___x_2740_);
v___x_2741_ = lean_st_ref_get(v___x_2736_);
lean_dec(v___x_2736_);
lean_dec(v___x_2741_);
v_tag_2742_ = 0;
struct lean_results_1 _res = {v___y_2738_, v_tag_2742_};
return _res;
}
else
{
lean_dec(v___x_2737_);
lean_dec(v___x_2736_);
struct lean_results_1 _res = {v___y_2738_, v___y_2739_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___boxed(lean_object* v_recFnName_2779_, lean_object* v_fixedPrefixSize_2780_, lean_object* v_F_2781_, lean_object* v_e_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_){
_start:
{
lean_object* v_res_2790_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps(v_recFnName_2779_, v_fixedPrefixSize_2780_, v_F_2781_, v_e_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_, v_a_2787_, v_a_2788_);
v_res_2790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2790_, 0, _res.v0);
}
lean_dec(v_a_2788_);
lean_dec_ref(v_a_2787_);
lean_dec(v_a_2786_);
lean_dec_ref(v_a_2785_);
lean_dec(v_a_2784_);
lean_dec_ref(v_a_2783_);
return v_res_2790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0(lean_object* v_cls_2791_, lean_object* v_msg_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___redArg(v_cls_2791_, v_msg_2792_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0___boxed(lean_object* v_cls_2802_, lean_object* v_msg_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_){
_start:
{
lean_object* v_res_2811_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_spec__0(v_cls_2802_, v_msg_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_);
v_res_2811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2811_, 0, _res.v0);
}
lean_dec(v___y_2809_);
lean_dec_ref(v___y_2808_);
lean_dec(v___y_2807_);
lean_dec_ref(v___y_2806_);
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
return v_res_2811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___lam__0(lean_object* v_k_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v_b_2815_, lean_object* v_c_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_){
_start:
{
lean_object* v___x_2822_; 
lean_inc(v___y_2820_);
lean_inc_ref(v___y_2819_);
lean_inc(v___y_2818_);
lean_inc_ref(v___y_2817_);
lean_inc(v___y_2814_);
lean_inc_ref(v___y_2813_);
v___x_2822_ = lean_apply_9(v_k_2812_, v_b_2815_, v_c_2816_, v___y_2813_, v___y_2814_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2822_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2822_);
lean_dec_ref(v___x_2822_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___lam__0___boxed(lean_object* v_k_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v_b_2826_, lean_object* v_c_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_){
_start:
{
lean_object* v_res_2833_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___lam__0(v_k_2823_, v___y_2824_, v___y_2825_, v_b_2826_, v_c_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
v_res_2833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2833_, 0, _res.v0);
}
lean_dec(v___y_2831_);
lean_dec_ref(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec_ref(v___y_2828_);
lean_dec(v___y_2825_);
lean_dec_ref(v___y_2824_);
return v_res_2833_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg(lean_object* v_e_2834_, lean_object* v_maxFVars_2835_, lean_object* v_k_2836_, uint8_t v_cleanupAnnotations_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_){
_start:
{
lean_object* v___f_2845_; uint8_t v___x_2846_; uint8_t v___x_2847_; lean_object* v___x_2848_; lean_object* v___y_2849_; uint8_t v___y_2850_; 
lean_inc(v___y_2839_);
lean_inc_ref(v___y_2838_);
v___f_2845_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_2845_, 0, v_k_2836_);
lean_closure_set(v___f_2845_, 1, v___y_2838_);
lean_closure_set(v___f_2845_, 2, v___y_2839_);
v___x_2846_ = 1;
v___x_2847_ = 0;
v___x_2848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2848_, 0, v_maxFVars_2835_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_2834_, v___x_2846_, v___x_2847_, v___x_2846_, v___x_2847_, v___x_2848_, v___f_2845_, v_cleanupAnnotations_2837_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_);
v___y_2849_ = _res.v0;
v___y_2850_ = _res.v1;
}
lean_dec_ref_known(v___x_2848_, 1);
if (v___y_2850_ == 0)
{
struct lean_results_1 _res = {v___y_2849_, v___y_2850_};
return _res;
}
else
{
uint8_t v_tag_2851_; 
v_tag_2851_ = 1;
struct lean_results_1 _res = {v___y_2849_, v_tag_2851_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___boxed(lean_object* v_e_2852_, lean_object* v_maxFVars_2853_, lean_object* v_k_2854_, lean_object* v_cleanupAnnotations_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2863_; lean_object* v_res_2864_; 
v_cleanupAnnotations_boxed_2863_ = lean_unbox(v_cleanupAnnotations_2855_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg(v_e_2852_, v_maxFVars_2853_, v_k_2854_, v_cleanupAnnotations_boxed_2863_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
v_res_2864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2864_, 0, _res.v0);
}
lean_dec(v___y_2861_);
lean_dec_ref(v___y_2860_);
lean_dec(v___y_2859_);
lean_dec_ref(v___y_2858_);
lean_dec(v___y_2857_);
lean_dec_ref(v___y_2856_);
return v_res_2864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1(lean_object* v_00_u03b1_2865_, lean_object* v_e_2866_, lean_object* v_maxFVars_2867_, lean_object* v_k_2868_, uint8_t v_cleanupAnnotations_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_){
_start:
{
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg(v_e_2866_, v_maxFVars_2867_, v_k_2868_, v_cleanupAnnotations_2869_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___boxed(lean_object* v_00_u03b1_2879_, lean_object* v_e_2880_, lean_object* v_maxFVars_2881_, lean_object* v_k_2882_, lean_object* v_cleanupAnnotations_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2891_; lean_object* v_res_2892_; 
v_cleanupAnnotations_boxed_2891_ = lean_unbox(v_cleanupAnnotations_2883_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1(v_00_u03b1_2879_, v_e_2880_, v_maxFVars_2881_, v_k_2882_, v_cleanupAnnotations_boxed_2891_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_);
v_res_2892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2892_, 0, _res.v0);
}
lean_dec(v___y_2889_);
lean_dec_ref(v___y_2888_);
lean_dec(v___y_2887_);
lean_dec_ref(v___y_2886_);
lean_dec(v___y_2885_);
lean_dec_ref(v___y_2884_);
return v_res_2892_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg(lean_object* v_e_2893_, lean_object* v_k_2894_, uint8_t v_cleanupAnnotations_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
lean_object* v___f_2903_; uint8_t v___x_2904_; uint8_t v___x_2905_; lean_object* v___x_2906_; lean_object* v___y_2907_; uint8_t v___y_2908_; 
lean_inc(v___y_2897_);
lean_inc_ref(v___y_2896_);
v___f_2903_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_2903_, 0, v_k_2894_);
lean_closure_set(v___f_2903_, 1, v___y_2896_);
lean_closure_set(v___f_2903_, 2, v___y_2897_);
v___x_2904_ = 1;
v___x_2905_ = 0;
v___x_2906_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_2893_, v___x_2904_, v___x_2905_, v___x_2904_, v___x_2905_, v___x_2906_, v___f_2903_, v_cleanupAnnotations_2895_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_);
v___y_2907_ = _res.v0;
v___y_2908_ = _res.v1;
}
if (v___y_2908_ == 0)
{
struct lean_results_1 _res = {v___y_2907_, v___y_2908_};
return _res;
}
else
{
uint8_t v_tag_2909_; 
v_tag_2909_ = 1;
struct lean_results_1 _res = {v___y_2907_, v_tag_2909_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg___boxed(lean_object* v_e_2910_, lean_object* v_k_2911_, lean_object* v_cleanupAnnotations_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2920_; lean_object* v_res_2921_; 
v_cleanupAnnotations_boxed_2920_ = lean_unbox(v_cleanupAnnotations_2912_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg(v_e_2910_, v_k_2911_, v_cleanupAnnotations_boxed_2920_, v___y_2913_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_);
v_res_2921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2921_, 0, _res.v0);
}
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2917_);
lean_dec(v___y_2916_);
lean_dec_ref(v___y_2915_);
lean_dec(v___y_2914_);
lean_dec_ref(v___y_2913_);
return v_res_2921_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2(lean_object* v_00_u03b1_2922_, lean_object* v_e_2923_, lean_object* v_k_2924_, uint8_t v_cleanupAnnotations_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg(v_e_2923_, v_k_2924_, v_cleanupAnnotations_2925_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___boxed(lean_object* v_00_u03b1_2935_, lean_object* v_e_2936_, lean_object* v_k_2937_, lean_object* v_cleanupAnnotations_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2946_; lean_object* v_res_2947_; 
v_cleanupAnnotations_boxed_2946_ = lean_unbox(v_cleanupAnnotations_2938_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2(v_00_u03b1_2935_, v_e_2936_, v_k_2937_, v_cleanupAnnotations_boxed_2946_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_, v___y_2944_);
v_res_2947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2947_, 0, _res.v0);
}
lean_dec(v___y_2944_);
lean_dec_ref(v___y_2943_);
lean_dec(v___y_2942_);
lean_dec_ref(v___y_2941_);
lean_dec(v___y_2940_);
lean_dec_ref(v___y_2939_);
return v_res_2947_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__0(lean_object* v_a_2948_, lean_object* v___x_2949_, lean_object* v___x_2950_, lean_object* v_x_2951_, uint8_t v___x_2952_, lean_object* v_xs_2953_, lean_object* v_type_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_){
_start:
{
lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
v___x_2962_ = l_Lean_LocalDecl_type(v_a_2948_);
v___x_2963_ = lean_array_get_borrowed(v___x_2949_, v_xs_2953_, v___x_2950_);
v___x_2964_ = l_Lean_Expr_replaceFVar(v___x_2962_, v_x_2951_, v___x_2963_);
lean_dec_ref(v___x_2962_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_2964_, v_type_2954_, v___y_2959_, v___y_2960_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
if (v___y_2966_ == 0)
{
uint8_t v___x_2967_; uint8_t v___x_2968_; lean_object* v___y_2969_; uint8_t v___y_2970_; 
v___x_2967_ = 0;
v___x_2968_ = 1;
lean_inc(v___y_2965_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2953_, v___y_2965_, v___x_2967_, v___x_2952_, v___x_2967_, v___x_2952_, v___x_2968_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v___y_2969_ = _res.v0;
v___y_2970_ = _res.v1;
}
if (v___y_2970_ == 0)
{
lean_object* v___y_2971_; uint8_t v___y_2972_; 
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_2965_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v___y_2971_ = _res.v0;
v___y_2972_ = _res.v1;
}
if (v___y_2972_ == 0)
{
lean_object* v___x_2973_; uint8_t v_tag_2974_; 
v___x_2973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2973_, 0, v___y_2969_);
lean_ctor_set(v___x_2973_, 1, v___y_2971_);
v_tag_2974_ = 0;
struct lean_results_1 _res = {v___x_2973_, v_tag_2974_};
return _res;
}
else
{
uint8_t v_tag_2975_; 
lean_dec(v___y_2969_);
v_tag_2975_ = 1;
struct lean_results_1 _res = {v___y_2971_, v_tag_2975_};
return _res;
}
}
else
{
uint8_t v_tag_2976_; 
lean_dec(v___y_2965_);
v_tag_2976_ = 1;
struct lean_results_1 _res = {v___y_2969_, v_tag_2976_};
return _res;
}
}
else
{
uint8_t v_tag_2977_; 
v_tag_2977_ = 1;
struct lean_results_1 _res = {v___y_2965_, v_tag_2977_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__0___boxed(lean_object* v_a_2978_, lean_object* v___x_2979_, lean_object* v___x_2980_, lean_object* v_x_2981_, lean_object* v___x_2982_, lean_object* v_xs_2983_, lean_object* v_type_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
uint8_t v___x_5806__boxed_2992_; lean_object* v_res_2993_; 
v___x_5806__boxed_2992_ = lean_unbox(v___x_2982_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__0(v_a_2978_, v___x_2979_, v___x_2980_, v_x_2981_, v___x_5806__boxed_2992_, v_xs_2983_, v_type_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_);
v_res_2993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2993_, 0, _res.v0);
}
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
lean_dec_ref(v___y_2985_);
lean_dec_ref(v_xs_2983_);
lean_dec(v___x_2980_);
lean_dec_ref(v___x_2979_);
lean_dec_ref(v_a_2978_);
return v_res_2993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg___lam__0(lean_object* v_k_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v_b_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_){
_start:
{
lean_object* v___x_3003_; 
lean_inc(v___y_3001_);
lean_inc_ref(v___y_3000_);
lean_inc(v___y_2999_);
lean_inc_ref(v___y_2998_);
lean_inc(v___y_2996_);
lean_inc_ref(v___y_2995_);
v___x_3003_ = lean_apply_8(v_k_2994_, v_b_2997_, v___y_2995_, v___y_2996_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3003_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3003_);
lean_dec_ref(v___x_3003_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v_b_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_){
_start:
{
lean_object* v_res_3013_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg___lam__0(v_k_3004_, v___y_3005_, v___y_3006_, v_b_3007_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_);
v_res_3013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3013_, 0, _res.v0);
}
lean_dec(v___y_3011_);
lean_dec_ref(v___y_3010_);
lean_dec(v___y_3009_);
lean_dec_ref(v___y_3008_);
lean_dec(v___y_3006_);
lean_dec_ref(v___y_3005_);
return v_res_3013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg(lean_object* v_name_3014_, uint8_t v_bi_3015_, lean_object* v_type_3016_, lean_object* v_k_3017_, uint8_t v_kind_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_){
_start:
{
lean_object* v___f_3026_; lean_object* v___y_3027_; uint8_t v___y_3028_; 
lean_inc(v___y_3020_);
lean_inc_ref(v___y_3019_);
v___f_3026_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_3026_, 0, v_k_3017_);
lean_closure_set(v___f_3026_, 1, v___y_3019_);
lean_closure_set(v___f_3026_, 2, v___y_3020_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3014_, v_bi_3015_, v_type_3016_, v___f_3026_, v_kind_3018_, v___y_3021_, v___y_3022_, v___y_3023_, v___y_3024_);
v___y_3027_ = _res.v0;
v___y_3028_ = _res.v1;
}
if (v___y_3028_ == 0)
{
struct lean_results_1 _res = {v___y_3027_, v___y_3028_};
return _res;
}
else
{
uint8_t v_tag_3029_; 
v_tag_3029_ = 1;
struct lean_results_1 _res = {v___y_3027_, v_tag_3029_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg___boxed(lean_object* v_name_3030_, lean_object* v_bi_3031_, lean_object* v_type_3032_, lean_object* v_k_3033_, lean_object* v_kind_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_){
_start:
{
uint8_t v_bi_boxed_3042_; uint8_t v_kind_boxed_3043_; lean_object* v_res_3044_; 
v_bi_boxed_3042_ = lean_unbox(v_bi_3031_);
v_kind_boxed_3043_ = lean_unbox(v_kind_3034_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg(v_name_3030_, v_bi_boxed_3042_, v_type_3032_, v_k_3033_, v_kind_boxed_3043_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_);
v_res_3044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3044_, 0, _res.v0);
}
lean_dec(v___y_3040_);
lean_dec_ref(v___y_3039_);
lean_dec(v___y_3038_);
lean_dec_ref(v___y_3037_);
lean_dec(v___y_3036_);
lean_dec_ref(v___y_3035_);
return v_res_3044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___redArg(lean_object* v_name_3045_, lean_object* v_type_3046_, lean_object* v_k_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_){
_start:
{
uint8_t v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = 0;
v___x_3056_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg(v_name_3045_, v___x_3055_, v_type_3046_, v_k_3047_, v___x_3056_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___redArg___boxed(lean_object* v_name_3059_, lean_object* v_type_3060_, lean_object* v_k_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_){
_start:
{
lean_object* v_res_3069_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___redArg(v_name_3059_, v_type_3060_, v_k_3061_, v___y_3062_, v___y_3063_, v___y_3064_, v___y_3065_, v___y_3066_, v___y_3067_);
v_res_3069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3069_, 0, _res.v0);
}
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3066_);
lean_dec(v___y_3065_);
lean_dec_ref(v___y_3064_);
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
return v_res_3069_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn(lean_object* v_x_3083_, lean_object* v_F_3084_, lean_object* v_val_3085_, lean_object* v_k_3086_, lean_object* v_a_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_){
_start:
{
uint8_t v___x_3094_; 
v___x_3094_ = l_Lean_Expr_isFVar(v_x_3083_);
if (v___x_3094_ == 0)
{
lean_object* v___x_3095_; 
lean_inc(v_a_3092_);
lean_inc_ref(v_a_3091_);
lean_inc(v_a_3090_);
lean_inc_ref(v_a_3089_);
lean_inc(v_a_3088_);
lean_inc_ref(v_a_3087_);
v___x_3095_ = lean_apply_10(v_k_3086_, v_x_3083_, v_F_3084_, v_val_3085_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3095_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3095_);
lean_dec_ref(v___x_3095_);
return _res;
}
else
{
lean_object* v___x_3096_; lean_object* v___x_3097_; uint8_t v___x_3098_; 
v___x_3096_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__2));
v___x_3097_ = lean_unsigned_to_nat(6u);
v___x_3098_ = l_Lean_Expr_isAppOfArity(v_val_3085_, v___x_3096_, v___x_3097_);
if (v___x_3098_ == 0)
{
lean_object* v___x_3099_; 
lean_inc(v_a_3092_);
lean_inc_ref(v_a_3091_);
lean_inc(v_a_3090_);
lean_inc_ref(v_a_3089_);
lean_inc(v_a_3088_);
lean_inc_ref(v_a_3087_);
v___x_3099_ = lean_apply_10(v_k_3086_, v_x_3083_, v_F_3084_, v_val_3085_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3099_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3099_);
lean_dec_ref(v___x_3099_);
return _res;
}
else
{
lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; uint8_t v___x_3106_; 
v___x_3100_ = lean_unsigned_to_nat(3u);
v___x_3101_ = l_Lean_Expr_getAppNumArgs(v_val_3085_);
v___x_3102_ = lean_nat_sub(v___x_3101_, v___x_3100_);
v___x_3103_ = lean_unsigned_to_nat(1u);
v___x_3104_ = lean_nat_sub(v___x_3102_, v___x_3103_);
lean_dec(v___x_3102_);
v___x_3105_ = l_Lean_Expr_getRevArg_x21(v_val_3085_, v___x_3104_);
v___x_3106_ = lean_expr_eqv(v___x_3105_, v_x_3083_);
lean_dec_ref(v___x_3105_);
if (v___x_3106_ == 0)
{
lean_object* v___x_3107_; 
lean_dec(v___x_3101_);
lean_inc(v_a_3092_);
lean_inc_ref(v_a_3091_);
lean_inc(v_a_3090_);
lean_inc_ref(v_a_3089_);
lean_inc(v_a_3088_);
lean_inc_ref(v_a_3087_);
v___x_3107_ = lean_apply_10(v_k_3086_, v_x_3083_, v_F_3084_, v_val_3085_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3107_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3107_);
lean_dec_ref(v___x_3107_);
return _res;
}
else
{
lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; uint8_t v___x_3112_; 
v___x_3108_ = lean_unsigned_to_nat(4u);
v___x_3109_ = lean_nat_sub(v___x_3101_, v___x_3108_);
v___x_3110_ = lean_nat_sub(v___x_3109_, v___x_3103_);
lean_dec(v___x_3109_);
v___x_3111_ = l_Lean_Expr_getRevArg_x21(v_val_3085_, v___x_3110_);
v___x_3112_ = l_Lean_Expr_isLambda(v___x_3111_);
lean_dec_ref(v___x_3111_);
if (v___x_3112_ == 0)
{
lean_object* v___x_3113_; 
lean_dec(v___x_3101_);
lean_inc(v_a_3092_);
lean_inc_ref(v_a_3091_);
lean_inc(v_a_3090_);
lean_inc_ref(v_a_3089_);
lean_inc(v_a_3088_);
lean_inc_ref(v_a_3087_);
v___x_3113_ = lean_apply_10(v_k_3086_, v_x_3083_, v_F_3084_, v_val_3085_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3113_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3113_);
lean_dec_ref(v___x_3113_);
return _res;
}
else
{
lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; uint8_t v___x_3118_; 
v___x_3114_ = lean_unsigned_to_nat(5u);
v___x_3115_ = lean_nat_sub(v___x_3101_, v___x_3114_);
v___x_3116_ = lean_nat_sub(v___x_3115_, v___x_3103_);
lean_dec(v___x_3115_);
v___x_3117_ = l_Lean_Expr_getRevArg_x21(v_val_3085_, v___x_3116_);
v___x_3118_ = l_Lean_Expr_isLambda(v___x_3117_);
lean_dec_ref(v___x_3117_);
if (v___x_3118_ == 0)
{
lean_object* v___x_3119_; 
lean_dec(v___x_3101_);
lean_inc(v_a_3092_);
lean_inc_ref(v_a_3091_);
lean_inc(v_a_3090_);
lean_inc_ref(v_a_3089_);
lean_inc(v_a_3088_);
lean_inc_ref(v_a_3087_);
v___x_3119_ = lean_apply_10(v_k_3086_, v_x_3083_, v_F_3084_, v_val_3085_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3119_);
lean_dec_ref(v___x_3119_);
return _res;
}
else
{
lean_object* v___x_3120_; lean_object* v___y_3122_; uint8_t v___x_3176_; 
v___x_3120_ = l_Lean_instInhabitedExpr;
v___x_3176_ = l_Lean_Expr_isApp(v_val_3085_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3177_; 
lean_dec(v___x_3101_);
lean_dec_ref(v_val_3085_);
v___x_3177_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0));
v___y_3122_ = v___x_3177_;
goto v___jp_3121_;
}
else
{
lean_object* v___x_3178_; 
v___x_3178_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3101_, v_val_3085_);
lean_dec_ref(v_val_3085_);
lean_dec(v___x_3101_);
v___y_3122_ = v___x_3178_;
goto v___jp_3121_;
}
v___jp_3121_:
{
lean_object* v___x_3123_; lean_object* v_00_u03b1_3124_; lean_object* v_00_u03b2_3125_; lean_object* v___x_3126_; lean_object* v___y_3127_; uint8_t v___y_3128_; 
v___x_3123_ = lean_unsigned_to_nat(0u);
v_00_u03b1_3124_ = lean_array_get(v___x_3120_, v___y_3122_, v___x_3123_);
v_00_u03b2_3125_ = lean_array_get(v___x_3120_, v___y_3122_, v___x_3103_);
v___x_3126_ = l_Lean_Expr_fvarId_x21(v_F_3084_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_3126_, v_a_3089_, v_a_3091_, v_a_3092_);
v___y_3127_ = _res.v0;
v___y_3128_ = _res.v1;
}
if (v___y_3128_ == 0)
{
lean_object* v___x_3129_; lean_object* v___f_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; uint8_t v___x_3133_; lean_object* v___y_3134_; uint8_t v___y_3135_; 
v___x_3129_ = lean_box(v___x_3112_);
lean_inc_ref(v_x_3083_);
lean_inc(v___y_3127_);
v___f_3130_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__0___boxed), 14, 5);
lean_closure_set(v___f_3130_, 0, v___y_3127_);
lean_closure_set(v___f_3130_, 1, v___x_3120_);
lean_closure_set(v___f_3130_, 2, v___x_3123_);
lean_closure_set(v___f_3130_, 3, v_x_3083_);
lean_closure_set(v___f_3130_, 4, v___x_3129_);
v___x_3131_ = lean_unsigned_to_nat(2u);
v___x_3132_ = lean_array_get_borrowed(v___x_3120_, v___y_3122_, v___x_3131_);
v___x_3133_ = 0;
lean_inc(v___x_3132_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg(v___x_3132_, v___f_3130_, v___x_3133_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_);
v___y_3134_ = _res.v0;
v___y_3135_ = _res.v1;
}
if (v___y_3135_ == 0)
{
lean_object* v_fst_3136_; lean_object* v_snd_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3173_; 
v_fst_3136_ = lean_ctor_get(v___y_3134_, 0);
v_snd_3137_ = lean_ctor_get(v___y_3134_, 1);
v_isSharedCheck_3173_ = !lean_is_exclusive(v___y_3134_);
if (v_isSharedCheck_3173_ == 0)
{
v___x_3139_ = v___y_3134_;
v_isShared_3140_ = v_isSharedCheck_3173_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_snd_3137_);
lean_inc(v_fst_3136_);
lean_dec(v___y_3134_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3173_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___y_3143_; uint8_t v___y_3144_; 
v___x_3141_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__4));
v___x_3142_ = lean_array_get_borrowed(v___x_3120_, v___y_3122_, v___x_3108_);
lean_inc(v___x_3142_);
lean_inc_ref(v_x_3083_);
lean_inc(v___y_3127_);
lean_inc(v_00_u03b2_3125_);
lean_inc(v_00_u03b1_3124_);
lean_inc_ref(v_k_3086_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__3(v___x_3120_, v___x_3123_, v_k_3086_, v___x_3131_, v___x_3133_, v___x_3112_, v_00_u03b1_3124_, v_00_u03b2_3125_, v___x_3100_, v___y_3127_, v_x_3083_, v___x_3103_, v___x_3141_, v___x_3142_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_);
v___y_3143_ = _res.v0;
v___y_3144_ = _res.v1;
}
if (v___y_3144_ == 0)
{
lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___y_3147_; uint8_t v___y_3148_; 
v___x_3145_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___closed__6));
v___x_3146_ = lean_array_get(v___x_3120_, v___y_3122_, v___x_3114_);
lean_dec_ref(v___y_3122_);
lean_inc_ref(v_x_3083_);
lean_inc(v_00_u03b2_3125_);
lean_inc(v_00_u03b1_3124_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__3(v___x_3120_, v___x_3123_, v_k_3086_, v___x_3131_, v___x_3133_, v___x_3112_, v_00_u03b1_3124_, v_00_u03b2_3125_, v___x_3100_, v___y_3127_, v_x_3083_, v___x_3103_, v___x_3145_, v___x_3146_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_);
v___y_3147_ = _res.v0;
v___y_3148_ = _res.v1;
}
if (v___y_3148_ == 0)
{
lean_object* v___y_3149_; uint8_t v___y_3150_; 
lean_inc(v_00_u03b1_3124_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_00_u03b1_3124_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_);
v___y_3149_ = _res.v0;
v___y_3150_ = _res.v1;
}
if (v___y_3150_ == 0)
{
lean_object* v___y_3151_; uint8_t v___y_3152_; 
lean_inc(v_00_u03b2_3125_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_00_u03b2_3125_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_);
v___y_3151_ = _res.v0;
v___y_3152_ = _res.v1;
}
if (v___y_3152_ == 0)
{
lean_object* v___x_3153_; lean_object* v___x_3155_; 
v___x_3153_ = lean_box(0);
if (v_isShared_3140_ == 0)
{
lean_ctor_set_tag(v___x_3139_, 1);
lean_ctor_set(v___x_3139_, 1, v___x_3153_);
lean_ctor_set(v___x_3139_, 0, v___y_3151_);
v___x_3155_ = v___x_3139_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3170_; 
v_reuseFailAlloc_3170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3170_, 0, v___y_3151_);
lean_ctor_set(v_reuseFailAlloc_3170_, 1, v___x_3153_);
v___x_3155_ = v_reuseFailAlloc_3170_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; uint8_t v_tag_3169_; 
v___x_3156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3156_, 0, v___y_3149_);
lean_ctor_set(v___x_3156_, 1, v___x_3155_);
v___x_3157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3157_, 0, v_snd_3137_);
lean_ctor_set(v___x_3157_, 1, v___x_3156_);
v___x_3158_ = l_Lean_mkConst(v___x_3096_, v___x_3157_);
v___x_3159_ = lean_unsigned_to_nat(7u);
v___x_3160_ = lean_mk_empty_array_with_capacity(v___x_3159_);
v___x_3161_ = lean_array_push(v___x_3160_, v_00_u03b1_3124_);
v___x_3162_ = lean_array_push(v___x_3161_, v_00_u03b2_3125_);
v___x_3163_ = lean_array_push(v___x_3162_, v_fst_3136_);
v___x_3164_ = lean_array_push(v___x_3163_, v_x_3083_);
v___x_3165_ = lean_array_push(v___x_3164_, v___y_3143_);
v___x_3166_ = lean_array_push(v___x_3165_, v___y_3147_);
v___x_3167_ = lean_array_push(v___x_3166_, v_F_3084_);
v___x_3168_ = l_Lean_mkAppN(v___x_3158_, v___x_3167_);
lean_dec_ref(v___x_3167_);
v_tag_3169_ = 0;
struct lean_results_1 _res = {v___x_3168_, v_tag_3169_};
return _res;
}
}
else
{
uint8_t v_tag_3171_; 
lean_dec(v___y_3149_);
lean_dec(v___y_3147_);
lean_dec(v___y_3143_);
lean_del_object(v___x_3139_);
lean_dec(v_snd_3137_);
lean_dec(v_fst_3136_);
lean_dec(v_00_u03b2_3125_);
lean_dec(v_00_u03b1_3124_);
lean_dec_ref(v_F_3084_);
lean_dec_ref(v_x_3083_);
v_tag_3171_ = 1;
struct lean_results_1 _res = {v___y_3151_, v_tag_3171_};
return _res;
}
}
else
{
uint8_t v_tag_3172_; 
lean_dec(v___y_3147_);
lean_dec(v___y_3143_);
lean_del_object(v___x_3139_);
lean_dec(v_snd_3137_);
lean_dec(v_fst_3136_);
lean_dec(v_00_u03b2_3125_);
lean_dec(v_00_u03b1_3124_);
lean_dec_ref(v_F_3084_);
lean_dec_ref(v_x_3083_);
v_tag_3172_ = 1;
struct lean_results_1 _res = {v___y_3149_, v_tag_3172_};
return _res;
}
}
else
{
lean_dec(v___y_3143_);
lean_del_object(v___x_3139_);
lean_dec(v_snd_3137_);
lean_dec(v_fst_3136_);
lean_dec(v_00_u03b2_3125_);
lean_dec(v_00_u03b1_3124_);
lean_dec_ref(v_F_3084_);
lean_dec_ref(v_x_3083_);
struct lean_results_1 _res = {v___y_3147_, v___y_3148_};
return _res;
}
}
else
{
lean_del_object(v___x_3139_);
lean_dec(v_snd_3137_);
lean_dec(v_fst_3136_);
lean_dec(v___y_3127_);
lean_dec(v_00_u03b2_3125_);
lean_dec(v_00_u03b1_3124_);
lean_dec_ref(v___y_3122_);
lean_dec_ref(v_k_3086_);
lean_dec_ref(v_F_3084_);
lean_dec_ref(v_x_3083_);
struct lean_results_1 _res = {v___y_3143_, v___y_3144_};
return _res;
}
}
}
else
{
uint8_t v_tag_3174_; 
lean_dec(v___y_3127_);
lean_dec(v_00_u03b2_3125_);
lean_dec(v_00_u03b1_3124_);
lean_dec_ref(v___y_3122_);
lean_dec_ref(v_k_3086_);
lean_dec_ref(v_F_3084_);
lean_dec_ref(v_x_3083_);
v_tag_3174_ = 1;
struct lean_results_1 _res = {v___y_3134_, v_tag_3174_};
return _res;
}
}
else
{
uint8_t v_tag_3175_; 
lean_dec(v_00_u03b2_3125_);
lean_dec(v_00_u03b1_3124_);
lean_dec_ref(v___y_3122_);
lean_dec_ref(v_k_3086_);
lean_dec_ref(v_F_3084_);
lean_dec_ref(v_x_3083_);
v_tag_3175_ = 1;
struct lean_results_1 _res = {v___y_3127_, v_tag_3175_};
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__1(lean_object* v___x_3179_, lean_object* v_body_3180_, lean_object* v_k_3181_, lean_object* v___x_3182_, uint8_t v___x_3183_, uint8_t v___x_3184_, lean_object* v_FNew_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v___y_3193_; uint8_t v___y_3194_; 
lean_inc_ref(v_FNew_3185_);
lean_inc_ref(v___x_3179_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn(v___x_3179_, v_FNew_3185_, v_body_3180_, v_k_3181_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
v___y_3193_ = _res.v0;
v___y_3194_ = _res.v1;
}
if (v___y_3194_ == 0)
{
lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; uint8_t v___x_3198_; lean_object* v___y_3199_; uint8_t v___y_3200_; 
v___x_3195_ = lean_mk_empty_array_with_capacity(v___x_3182_);
v___x_3196_ = lean_array_push(v___x_3195_, v___x_3179_);
v___x_3197_ = lean_array_push(v___x_3196_, v_FNew_3185_);
v___x_3198_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3197_, v___y_3193_, v___x_3183_, v___x_3184_, v___x_3183_, v___x_3184_, v___x_3198_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
v___y_3199_ = _res.v0;
v___y_3200_ = _res.v1;
}
lean_dec_ref(v___x_3197_);
struct lean_results_1 _res = {v___y_3199_, v___y_3200_};
return _res;
}
else
{
lean_dec_ref(v_FNew_3185_);
lean_dec_ref(v___x_3179_);
struct lean_results_1 _res = {v___y_3193_, v___y_3194_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__1___boxed(lean_object* v___x_3201_, lean_object* v_body_3202_, lean_object* v_k_3203_, lean_object* v___x_3204_, lean_object* v___x_3205_, lean_object* v___x_3206_, lean_object* v_FNew_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_){
_start:
{
uint8_t v___x_6016__boxed_3215_; uint8_t v___x_6017__boxed_3216_; lean_object* v_res_3217_; 
v___x_6016__boxed_3215_ = lean_unbox(v___x_3205_);
v___x_6017__boxed_3216_ = lean_unbox(v___x_3206_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__1(v___x_3201_, v_body_3202_, v_k_3203_, v___x_3204_, v___x_6016__boxed_3215_, v___x_6017__boxed_3216_, v_FNew_3207_, v___y_3208_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_, v___y_3213_);
v_res_3217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3217_, 0, _res.v0);
}
lean_dec(v___y_3213_);
lean_dec_ref(v___y_3212_);
lean_dec(v___y_3211_);
lean_dec_ref(v___y_3210_);
lean_dec(v___y_3209_);
lean_dec_ref(v___y_3208_);
lean_dec(v___x_3204_);
return v_res_3217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__2(lean_object* v___x_3218_, lean_object* v___x_3219_, lean_object* v_k_3220_, lean_object* v___x_3221_, uint8_t v___x_3222_, uint8_t v___x_3223_, lean_object* v_00_u03b1_3224_, lean_object* v_00_u03b2_3225_, lean_object* v___x_3226_, lean_object* v_ctorName_3227_, lean_object* v_a_3228_, lean_object* v_x_3229_, lean_object* v_xs_3230_, lean_object* v_body_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___f_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___y_3250_; uint8_t v___y_3251_; 
v___x_3239_ = lean_array_get_borrowed(v___x_3218_, v_xs_3230_, v___x_3219_);
v___x_3240_ = lean_box(v___x_3222_);
v___x_3241_ = lean_box(v___x_3223_);
lean_inc_n(v___x_3239_, 2);
v___f_3242_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__1___boxed), 14, 6);
lean_closure_set(v___f_3242_, 0, v___x_3239_);
lean_closure_set(v___f_3242_, 1, v_body_3231_);
lean_closure_set(v___f_3242_, 2, v_k_3220_);
lean_closure_set(v___f_3242_, 3, v___x_3221_);
lean_closure_set(v___f_3242_, 4, v___x_3240_);
lean_closure_set(v___f_3242_, 5, v___x_3241_);
v___x_3243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3243_, 0, v_00_u03b1_3224_);
v___x_3244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3244_, 0, v_00_u03b2_3225_);
v___x_3245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3245_, 0, v___x_3239_);
v___x_3246_ = lean_mk_empty_array_with_capacity(v___x_3226_);
v___x_3247_ = lean_array_push(v___x_3246_, v___x_3243_);
v___x_3248_ = lean_array_push(v___x_3247_, v___x_3244_);
v___x_3249_ = lean_array_push(v___x_3248_, v___x_3245_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v_ctorName_3227_, v___x_3249_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_);
v___y_3250_ = _res.v0;
v___y_3251_ = _res.v1;
}
if (v___y_3251_ == 0)
{
lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; 
v___x_3252_ = l_Lean_LocalDecl_type(v_a_3228_);
v___x_3253_ = l_Lean_Expr_replaceFVar(v___x_3252_, v_x_3229_, v___y_3250_);
lean_dec(v___y_3250_);
lean_dec_ref(v___x_3252_);
v___x_3254_ = l_Lean_LocalDecl_userName(v_a_3228_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___redArg(v___x_3254_, v___x_3253_, v___f_3242_, v___y_3232_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_);
}
else
{
lean_dec_ref(v___f_3242_);
lean_dec_ref(v_x_3229_);
struct lean_results_1 _res = {v___y_3250_, v___y_3251_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__2___boxed(lean_object** _args){
lean_object* v___x_3257_ = _args[0];
lean_object* v___x_3258_ = _args[1];
lean_object* v_k_3259_ = _args[2];
lean_object* v___x_3260_ = _args[3];
lean_object* v___x_3261_ = _args[4];
lean_object* v___x_3262_ = _args[5];
lean_object* v_00_u03b1_3263_ = _args[6];
lean_object* v_00_u03b2_3264_ = _args[7];
lean_object* v___x_3265_ = _args[8];
lean_object* v_ctorName_3266_ = _args[9];
lean_object* v_a_3267_ = _args[10];
lean_object* v_x_3268_ = _args[11];
lean_object* v_xs_3269_ = _args[12];
lean_object* v_body_3270_ = _args[13];
lean_object* v___y_3271_ = _args[14];
lean_object* v___y_3272_ = _args[15];
lean_object* v___y_3273_ = _args[16];
lean_object* v___y_3274_ = _args[17];
lean_object* v___y_3275_ = _args[18];
lean_object* v___y_3276_ = _args[19];
lean_object* v___y_3277_ = _args[20];
_start:
{
uint8_t v___x_6036__boxed_3278_; uint8_t v___x_6037__boxed_3279_; lean_object* v_res_3280_; 
v___x_6036__boxed_3278_ = lean_unbox(v___x_3261_);
v___x_6037__boxed_3279_ = lean_unbox(v___x_3262_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__2(v___x_3257_, v___x_3258_, v_k_3259_, v___x_3260_, v___x_6036__boxed_3278_, v___x_6037__boxed_3279_, v_00_u03b1_3263_, v_00_u03b2_3264_, v___x_3265_, v_ctorName_3266_, v_a_3267_, v_x_3268_, v_xs_3269_, v_body_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_);
v_res_3280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3280_, 0, _res.v0);
}
lean_dec(v___y_3276_);
lean_dec_ref(v___y_3275_);
lean_dec(v___y_3274_);
lean_dec_ref(v___y_3273_);
lean_dec(v___y_3272_);
lean_dec_ref(v___y_3271_);
lean_dec_ref(v_xs_3269_);
lean_dec_ref(v_a_3267_);
lean_dec(v___x_3265_);
lean_dec(v___x_3258_);
lean_dec_ref(v___x_3257_);
return v_res_3280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__3(lean_object* v___x_3281_, lean_object* v___x_3282_, lean_object* v_k_3283_, lean_object* v___x_3284_, uint8_t v___x_3285_, uint8_t v___x_3286_, lean_object* v_00_u03b1_3287_, lean_object* v_00_u03b2_3288_, lean_object* v___x_3289_, lean_object* v_a_3290_, lean_object* v_x_3291_, lean_object* v___x_3292_, lean_object* v_ctorName_3293_, lean_object* v_minor_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_){
_start:
{
lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___f_3304_; 
v___x_3302_ = lean_box(v___x_3285_);
v___x_3303_ = lean_box(v___x_3286_);
v___f_3304_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__2___boxed), 21, 12);
lean_closure_set(v___f_3304_, 0, v___x_3281_);
lean_closure_set(v___f_3304_, 1, v___x_3282_);
lean_closure_set(v___f_3304_, 2, v_k_3283_);
lean_closure_set(v___f_3304_, 3, v___x_3284_);
lean_closure_set(v___f_3304_, 4, v___x_3302_);
lean_closure_set(v___f_3304_, 5, v___x_3303_);
lean_closure_set(v___f_3304_, 6, v_00_u03b1_3287_);
lean_closure_set(v___f_3304_, 7, v_00_u03b2_3288_);
lean_closure_set(v___f_3304_, 8, v___x_3289_);
lean_closure_set(v___f_3304_, 9, v_ctorName_3293_);
lean_closure_set(v___f_3304_, 10, v_a_3290_);
lean_closure_set(v___f_3304_, 11, v_x_3291_);
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg(v_minor_3294_, v___x_3292_, v___f_3304_, v___x_3285_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__3___boxed(lean_object** _args){
lean_object* v___x_3307_ = _args[0];
lean_object* v___x_3308_ = _args[1];
lean_object* v_k_3309_ = _args[2];
lean_object* v___x_3310_ = _args[3];
lean_object* v___x_3311_ = _args[4];
lean_object* v___x_3312_ = _args[5];
lean_object* v_00_u03b1_3313_ = _args[6];
lean_object* v_00_u03b2_3314_ = _args[7];
lean_object* v___x_3315_ = _args[8];
lean_object* v_a_3316_ = _args[9];
lean_object* v_x_3317_ = _args[10];
lean_object* v___x_3318_ = _args[11];
lean_object* v_ctorName_3319_ = _args[12];
lean_object* v_minor_3320_ = _args[13];
lean_object* v___y_3321_ = _args[14];
lean_object* v___y_3322_ = _args[15];
lean_object* v___y_3323_ = _args[16];
lean_object* v___y_3324_ = _args[17];
lean_object* v___y_3325_ = _args[18];
lean_object* v___y_3326_ = _args[19];
lean_object* v___y_3327_ = _args[20];
_start:
{
uint8_t v___x_5999__boxed_3328_; uint8_t v___x_6000__boxed_3329_; lean_object* v_res_3330_; 
v___x_5999__boxed_3328_ = lean_unbox(v___x_3311_);
v___x_6000__boxed_3329_ = lean_unbox(v___x_3312_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__3(v___x_3307_, v___x_3308_, v_k_3309_, v___x_3310_, v___x_5999__boxed_3328_, v___x_6000__boxed_3329_, v_00_u03b1_3313_, v_00_u03b2_3314_, v___x_3315_, v_a_3316_, v_x_3317_, v___x_3318_, v_ctorName_3319_, v_minor_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_);
v_res_3330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3330_, 0, _res.v0);
}
lean_dec(v___y_3326_);
lean_dec_ref(v___y_3325_);
lean_dec(v___y_3324_);
lean_dec_ref(v___y_3323_);
lean_dec(v___y_3322_);
lean_dec_ref(v___y_3321_);
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___boxed(lean_object* v_x_3331_, lean_object* v_F_3332_, lean_object* v_val_3333_, lean_object* v_k_3334_, lean_object* v_a_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_, lean_object* v_a_3339_, lean_object* v_a_3340_, lean_object* v_a_3341_){
_start:
{
lean_object* v_res_3342_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn(v_x_3331_, v_F_3332_, v_val_3333_, v_k_3334_, v_a_3335_, v_a_3336_, v_a_3337_, v_a_3338_, v_a_3339_, v_a_3340_);
v_res_3342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3342_, 0, _res.v0);
}
lean_dec(v_a_3340_);
lean_dec_ref(v_a_3339_);
lean_dec(v_a_3338_);
lean_dec_ref(v_a_3337_);
lean_dec(v_a_3336_);
lean_dec_ref(v_a_3335_);
return v_res_3342_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0(lean_object* v_00_u03b1_3343_, lean_object* v_name_3344_, uint8_t v_bi_3345_, lean_object* v_type_3346_, lean_object* v_k_3347_, uint8_t v_kind_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___redArg(v_name_3344_, v_bi_3345_, v_type_3346_, v_k_3347_, v_kind_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3358_, lean_object* v_name_3359_, lean_object* v_bi_3360_, lean_object* v_type_3361_, lean_object* v_k_3362_, lean_object* v_kind_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_){
_start:
{
uint8_t v_bi_boxed_3371_; uint8_t v_kind_boxed_3372_; lean_object* v_res_3373_; 
v_bi_boxed_3371_ = lean_unbox(v_bi_3360_);
v_kind_boxed_3372_ = lean_unbox(v_kind_3363_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0_spec__0(v_00_u03b1_3358_, v_name_3359_, v_bi_boxed_3371_, v_type_3361_, v_k_3362_, v_kind_boxed_3372_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
v_res_3373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3373_, 0, _res.v0);
}
lean_dec(v___y_3369_);
lean_dec_ref(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec_ref(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec_ref(v___y_3364_);
return v_res_3373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0(lean_object* v_00_u03b1_3374_, lean_object* v_name_3375_, lean_object* v_type_3376_, lean_object* v_k_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___redArg(v_name_3375_, v_type_3376_, v_k_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___boxed(lean_object* v_00_u03b1_3387_, lean_object* v_name_3388_, lean_object* v_type_3389_, lean_object* v_k_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_){
_start:
{
lean_object* v_res_3398_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0(v_00_u03b1_3387_, v_name_3388_, v_type_3389_, v_k_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_);
v_res_3398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3398_, 0, _res.v0);
}
lean_dec(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec(v___y_3394_);
lean_dec_ref(v___y_3393_);
lean_dec(v___y_3392_);
lean_dec_ref(v___y_3391_);
return v_res_3398_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3399_; 
v___x_3399_ = l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
return v___x_3399_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0(lean_object* v_msg_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_){
_start:
{
lean_object* v___x_3408_; lean_object* v___x_3365__overap_3409_; lean_object* v___x_3410_; 
v___x_3408_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0___closed__0, &l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0___closed__0);
v___x_3365__overap_3409_ = lean_panic_fn_borrowed(v___x_3408_, v_msg_3400_);
lean_inc(v___y_3406_);
lean_inc_ref(v___y_3405_);
lean_inc(v___y_3404_);
lean_inc_ref(v___y_3403_);
lean_inc(v___y_3402_);
lean_inc_ref(v___y_3401_);
v___x_3410_ = lean_apply_7(v___x_3365__overap_3409_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3410_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3410_);
lean_dec_ref(v___x_3410_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0___boxed(lean_object* v_msg_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
lean_object* v_res_3419_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0(v_msg_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_);
v_res_3419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3419_, 0, _res.v0);
}
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
lean_dec(v___y_3415_);
lean_dec_ref(v___y_3414_);
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
return v_res_3419_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__3(void){
_start:
{
lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; 
v___x_3423_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__2));
v___x_3424_ = lean_unsigned_to_nat(49u);
v___x_3425_ = lean_unsigned_to_nat(186u);
v___x_3426_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__1));
v___x_3427_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__0));
v___x_3428_ = l_mkPanicMessageWithDecl(v___x_3427_, v___x_3426_, v___x_3425_, v___x_3424_, v___x_3423_);
return v___x_3428_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__1___boxed(lean_object* v___x_3433_, lean_object* v_a_3434_, lean_object* v_k_3435_, lean_object* v___x_3436_, lean_object* v___x_3437_, lean_object* v___x_3438_, lean_object* v___x_3439_, lean_object* v___x_3440_, lean_object* v_FNew_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_){
_start:
{
uint8_t v___x_3552__boxed_3449_; uint8_t v___x_3553__boxed_3450_; uint8_t v___x_3554__boxed_3451_; lean_object* v_res_3452_; 
v___x_3552__boxed_3449_ = lean_unbox(v___x_3438_);
v___x_3553__boxed_3450_ = lean_unbox(v___x_3439_);
v___x_3554__boxed_3451_ = lean_unbox(v___x_3440_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__1(v___x_3433_, v_a_3434_, v_k_3435_, v___x_3436_, v___x_3437_, v___x_3552__boxed_3449_, v___x_3553__boxed_3450_, v___x_3554__boxed_3451_, v_FNew_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_);
v_res_3452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3452_, 0, _res.v0);
}
lean_dec(v___y_3447_);
lean_dec_ref(v___y_3446_);
lean_dec(v___y_3445_);
lean_dec_ref(v___y_3444_);
lean_dec(v___y_3443_);
lean_dec_ref(v___y_3442_);
lean_dec(v___x_3436_);
return v_res_3452_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0(lean_object* v___x_3454_, lean_object* v___x_3455_, lean_object* v___x_3456_, lean_object* v___x_3457_, uint8_t v___x_3458_, uint8_t v___x_3459_, lean_object* v_k_3460_, lean_object* v___x_3461_, lean_object* v___x_3462_, lean_object* v_00_u03b1_3463_, lean_object* v_00_u03b2_3464_, lean_object* v___x_3465_, lean_object* v_a_3466_, lean_object* v_x_3467_, lean_object* v_xs_3468_, lean_object* v_body_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_){
_start:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; uint8_t v___x_3482_; lean_object* v___y_3483_; uint8_t v___y_3484_; 
v___x_3477_ = lean_array_get(v___x_3454_, v_xs_3468_, v___x_3455_);
v___x_3478_ = lean_array_get(v___x_3454_, v_xs_3468_, v___x_3456_);
v___x_3479_ = lean_array_get_size(v_xs_3468_);
v___x_3480_ = l_Array_toSubarray___redArg(v_xs_3468_, v___x_3457_, v___x_3479_);
v___x_3481_ = l_Subarray_copy___redArg(v___x_3480_);
v___x_3482_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3481_, v_body_3469_, v___x_3458_, v___x_3459_, v___x_3458_, v___x_3459_, v___x_3482_, v___y_3472_, v___y_3473_, v___y_3474_, v___y_3475_);
v___y_3483_ = _res.v0;
v___y_3484_ = _res.v1;
}
lean_dec_ref(v___x_3481_);
if (v___y_3484_ == 0)
{
lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___f_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___y_3500_; uint8_t v___y_3501_; 
v___x_3485_ = lean_box(v___x_3458_);
v___x_3486_ = lean_box(v___x_3459_);
v___x_3487_ = lean_box(v___x_3482_);
lean_inc(v___x_3477_);
lean_inc(v___x_3478_);
v___f_3488_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__1___boxed), 16, 8);
lean_closure_set(v___f_3488_, 0, v___x_3478_);
lean_closure_set(v___f_3488_, 1, v___y_3483_);
lean_closure_set(v___f_3488_, 2, v_k_3460_);
lean_closure_set(v___f_3488_, 3, v___x_3461_);
lean_closure_set(v___f_3488_, 4, v___x_3477_);
lean_closure_set(v___f_3488_, 5, v___x_3485_);
lean_closure_set(v___f_3488_, 6, v___x_3486_);
lean_closure_set(v___f_3488_, 7, v___x_3487_);
v___x_3489_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0___closed__0));
v___x_3490_ = l_Lean_Name_mkStr2(v___x_3462_, v___x_3489_);
v___x_3491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3491_, 0, v_00_u03b1_3463_);
v___x_3492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3492_, 0, v_00_u03b2_3464_);
v___x_3493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3493_, 0, v___x_3477_);
v___x_3494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3494_, 0, v___x_3478_);
v___x_3495_ = lean_mk_empty_array_with_capacity(v___x_3465_);
v___x_3496_ = lean_array_push(v___x_3495_, v___x_3491_);
v___x_3497_ = lean_array_push(v___x_3496_, v___x_3492_);
v___x_3498_ = lean_array_push(v___x_3497_, v___x_3493_);
v___x_3499_ = lean_array_push(v___x_3498_, v___x_3494_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_3490_, v___x_3499_, v___y_3472_, v___y_3473_, v___y_3474_, v___y_3475_);
v___y_3500_ = _res.v0;
v___y_3501_ = _res.v1;
}
if (v___y_3501_ == 0)
{
lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; 
v___x_3502_ = l_Lean_LocalDecl_type(v_a_3466_);
v___x_3503_ = l_Lean_Expr_replaceFVar(v___x_3502_, v_x_3467_, v___y_3500_);
lean_dec(v___y_3500_);
lean_dec_ref(v___x_3502_);
v___x_3504_ = l_Lean_LocalDecl_userName(v_a_3466_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__0___redArg(v___x_3504_, v___x_3503_, v___f_3488_, v___y_3470_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_, v___y_3475_);
}
else
{
lean_dec_ref(v___f_3488_);
lean_dec_ref(v_x_3467_);
struct lean_results_1 _res = {v___y_3500_, v___y_3501_};
return _res;
}
}
else
{
lean_dec(v___x_3478_);
lean_dec(v___x_3477_);
lean_dec_ref(v_x_3467_);
lean_dec_ref(v_00_u03b2_3464_);
lean_dec_ref(v_00_u03b1_3463_);
lean_dec_ref(v___x_3462_);
lean_dec(v___x_3461_);
lean_dec_ref(v_k_3460_);
struct lean_results_1 _res = {v___y_3483_, v___y_3484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0___boxed(lean_object** _args){
lean_object* v___x_3507_ = _args[0];
lean_object* v___x_3508_ = _args[1];
lean_object* v___x_3509_ = _args[2];
lean_object* v___x_3510_ = _args[3];
lean_object* v___x_3511_ = _args[4];
lean_object* v___x_3512_ = _args[5];
lean_object* v_k_3513_ = _args[6];
lean_object* v___x_3514_ = _args[7];
lean_object* v___x_3515_ = _args[8];
lean_object* v_00_u03b1_3516_ = _args[9];
lean_object* v_00_u03b2_3517_ = _args[10];
lean_object* v___x_3518_ = _args[11];
lean_object* v_a_3519_ = _args[12];
lean_object* v_x_3520_ = _args[13];
lean_object* v_xs_3521_ = _args[14];
lean_object* v_body_3522_ = _args[15];
lean_object* v___y_3523_ = _args[16];
lean_object* v___y_3524_ = _args[17];
lean_object* v___y_3525_ = _args[18];
lean_object* v___y_3526_ = _args[19];
lean_object* v___y_3527_ = _args[20];
lean_object* v___y_3528_ = _args[21];
lean_object* v___y_3529_ = _args[22];
_start:
{
uint8_t v___x_3575__boxed_3530_; uint8_t v___x_3576__boxed_3531_; lean_object* v_res_3532_; 
v___x_3575__boxed_3530_ = lean_unbox(v___x_3511_);
v___x_3576__boxed_3531_ = lean_unbox(v___x_3512_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0(v___x_3507_, v___x_3508_, v___x_3509_, v___x_3510_, v___x_3575__boxed_3530_, v___x_3576__boxed_3531_, v_k_3513_, v___x_3514_, v___x_3515_, v_00_u03b1_3516_, v_00_u03b2_3517_, v___x_3518_, v_a_3519_, v_x_3520_, v_xs_3521_, v_body_3522_, v___y_3523_, v___y_3524_, v___y_3525_, v___y_3526_, v___y_3527_, v___y_3528_);
v_res_3532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3532_, 0, _res.v0);
}
lean_dec(v___y_3528_);
lean_dec_ref(v___y_3527_);
lean_dec(v___y_3526_);
lean_dec_ref(v___y_3525_);
lean_dec(v___y_3524_);
lean_dec_ref(v___y_3523_);
lean_dec_ref(v_a_3519_);
lean_dec(v___x_3518_);
lean_dec(v___x_3509_);
lean_dec(v___x_3508_);
lean_dec_ref(v___x_3507_);
return v_res_3532_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn(lean_object* v_x_3533_, lean_object* v_F_3534_, lean_object* v_val_3535_, lean_object* v_k_3536_, lean_object* v_a_3537_, lean_object* v_a_3538_, lean_object* v_a_3539_, lean_object* v_a_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_){
_start:
{
lean_object* v___y_3545_; lean_object* v___y_3546_; lean_object* v___y_3547_; lean_object* v___y_3548_; lean_object* v___y_3549_; lean_object* v___y_3550_; uint8_t v___x_3554_; 
v___x_3554_ = l_Lean_Expr_isFVar(v_x_3533_);
if (v___x_3554_ == 0)
{
lean_object* v___x_3555_; 
lean_dec_ref(v_x_3533_);
lean_inc(v_a_3542_);
lean_inc_ref(v_a_3541_);
lean_inc(v_a_3540_);
lean_inc_ref(v_a_3539_);
lean_inc(v_a_3538_);
lean_inc_ref(v_a_3537_);
v___x_3555_ = lean_apply_9(v_k_3536_, v_F_3534_, v_val_3535_, v_a_3537_, v_a_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3555_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3555_);
lean_dec_ref(v___x_3555_);
return _res;
}
else
{
lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; uint8_t v___x_3559_; 
v___x_3556_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__4));
v___x_3557_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__5));
v___x_3558_ = lean_unsigned_to_nat(5u);
v___x_3559_ = l_Lean_Expr_isAppOfArity(v_val_3535_, v___x_3557_, v___x_3558_);
if (v___x_3559_ == 0)
{
lean_object* v___x_3560_; 
lean_dec_ref(v_x_3533_);
lean_inc(v_a_3542_);
lean_inc_ref(v_a_3541_);
lean_inc(v_a_3540_);
lean_inc_ref(v_a_3539_);
lean_inc(v_a_3538_);
lean_inc_ref(v_a_3537_);
v___x_3560_ = lean_apply_9(v_k_3536_, v_F_3534_, v_val_3535_, v_a_3537_, v_a_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3560_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3560_);
lean_dec_ref(v___x_3560_);
return _res;
}
else
{
lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; uint8_t v___x_3567_; 
v___x_3561_ = lean_unsigned_to_nat(3u);
v___x_3562_ = l_Lean_Expr_getAppNumArgs(v_val_3535_);
v___x_3563_ = lean_nat_sub(v___x_3562_, v___x_3561_);
v___x_3564_ = lean_unsigned_to_nat(1u);
v___x_3565_ = lean_nat_sub(v___x_3563_, v___x_3564_);
lean_dec(v___x_3563_);
v___x_3566_ = l_Lean_Expr_getRevArg_x21(v_val_3535_, v___x_3565_);
v___x_3567_ = lean_expr_eqv(v___x_3566_, v_x_3533_);
lean_dec_ref(v___x_3566_);
if (v___x_3567_ == 0)
{
lean_object* v___x_3568_; 
lean_dec(v___x_3562_);
lean_dec_ref(v_x_3533_);
lean_inc(v_a_3542_);
lean_inc_ref(v_a_3541_);
lean_inc(v_a_3540_);
lean_inc_ref(v_a_3539_);
lean_inc(v_a_3538_);
lean_inc_ref(v_a_3537_);
v___x_3568_ = lean_apply_9(v_k_3536_, v_F_3534_, v_val_3535_, v_a_3537_, v_a_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3568_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3568_);
lean_dec_ref(v___x_3568_);
return _res;
}
else
{
lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; uint8_t v___x_3573_; 
v___x_3569_ = lean_unsigned_to_nat(4u);
v___x_3570_ = lean_nat_sub(v___x_3562_, v___x_3569_);
v___x_3571_ = lean_nat_sub(v___x_3570_, v___x_3564_);
lean_dec(v___x_3570_);
v___x_3572_ = l_Lean_Expr_getRevArg_x21(v_val_3535_, v___x_3571_);
v___x_3573_ = l_Lean_Expr_isLambda(v___x_3572_);
if (v___x_3573_ == 0)
{
lean_object* v___x_3574_; 
lean_dec_ref(v___x_3572_);
lean_dec(v___x_3562_);
lean_dec_ref(v_x_3533_);
lean_inc(v_a_3542_);
lean_inc_ref(v_a_3541_);
lean_inc(v_a_3540_);
lean_inc_ref(v_a_3539_);
lean_inc(v_a_3538_);
lean_inc_ref(v_a_3537_);
v___x_3574_ = lean_apply_9(v_k_3536_, v_F_3534_, v_val_3535_, v_a_3537_, v_a_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3574_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3574_);
lean_dec_ref(v___x_3574_);
return _res;
}
else
{
lean_object* v___x_3575_; uint8_t v___x_3576_; 
v___x_3575_ = l_Lean_Expr_bindingBody_x21(v___x_3572_);
lean_dec_ref(v___x_3572_);
v___x_3576_ = l_Lean_Expr_isLambda(v___x_3575_);
lean_dec_ref(v___x_3575_);
if (v___x_3576_ == 0)
{
lean_object* v___x_3577_; 
lean_dec(v___x_3562_);
lean_dec_ref(v_x_3533_);
lean_inc(v_a_3542_);
lean_inc_ref(v_a_3541_);
lean_inc(v_a_3540_);
lean_inc_ref(v_a_3539_);
lean_inc(v_a_3538_);
lean_inc_ref(v_a_3537_);
v___x_3577_ = lean_apply_9(v_k_3536_, v_F_3534_, v_val_3535_, v_a_3537_, v_a_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3577_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3577_);
lean_dec_ref(v___x_3577_);
return _res;
}
else
{
lean_object* v___x_3578_; lean_object* v___y_3580_; uint8_t v___x_3628_; 
v___x_3578_ = l_Lean_instInhabitedExpr;
v___x_3628_ = l_Lean_Expr_isApp(v_val_3535_);
if (v___x_3628_ == 0)
{
lean_object* v___x_3629_; 
lean_dec(v___x_3562_);
v___x_3629_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0));
v___y_3580_ = v___x_3629_;
goto v___jp_3579_;
}
else
{
lean_object* v___x_3630_; 
v___x_3630_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3562_, v_val_3535_);
lean_dec(v___x_3562_);
v___y_3580_ = v___x_3630_;
goto v___jp_3579_;
}
v___jp_3579_:
{
lean_object* v___x_3581_; lean_object* v___x_3582_; 
v___x_3581_ = l_Lean_Expr_getAppFn(v_val_3535_);
lean_dec_ref(v_val_3535_);
v___x_3582_ = l_Lean_Expr_constLevels_x21(v___x_3581_);
lean_dec_ref(v___x_3581_);
if (lean_obj_tag(v___x_3582_) == 1)
{
lean_object* v_tail_3583_; 
v_tail_3583_ = lean_ctor_get(v___x_3582_, 1);
lean_inc(v_tail_3583_);
lean_dec_ref_known(v___x_3582_, 2);
if (lean_obj_tag(v_tail_3583_) == 1)
{
lean_object* v_tail_3584_; 
v_tail_3584_ = lean_ctor_get(v_tail_3583_, 1);
lean_inc(v_tail_3584_);
if (lean_obj_tag(v_tail_3584_) == 1)
{
lean_object* v_tail_3585_; lean_object* v___x_3587_; uint8_t v_isShared_3588_; uint8_t v_isSharedCheck_3626_; 
v_tail_3585_ = lean_ctor_get(v_tail_3584_, 1);
v_isSharedCheck_3626_ = !lean_is_exclusive(v_tail_3584_);
if (v_isSharedCheck_3626_ == 0)
{
lean_object* v_unused_3627_; 
v_unused_3627_ = lean_ctor_get(v_tail_3584_, 0);
lean_dec(v_unused_3627_);
v___x_3587_ = v_tail_3584_;
v_isShared_3588_ = v_isSharedCheck_3626_;
goto v_resetjp_3586_;
}
else
{
lean_inc(v_tail_3585_);
lean_dec(v_tail_3584_);
v___x_3587_ = lean_box(0);
v_isShared_3588_ = v_isSharedCheck_3626_;
goto v_resetjp_3586_;
}
v_resetjp_3586_:
{
if (lean_obj_tag(v_tail_3585_) == 0)
{
lean_object* v___x_3589_; lean_object* v_00_u03b1_3590_; lean_object* v_00_u03b2_3591_; lean_object* v___x_3592_; lean_object* v___y_3593_; uint8_t v___y_3594_; 
v___x_3589_ = lean_unsigned_to_nat(0u);
v_00_u03b1_3590_ = lean_array_get(v___x_3578_, v___y_3580_, v___x_3589_);
v_00_u03b2_3591_ = lean_array_get(v___x_3578_, v___y_3580_, v___x_3564_);
v___x_3592_ = l_Lean_Expr_fvarId_x21(v_F_3534_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_3592_, v_a_3539_, v_a_3541_, v_a_3542_);
v___y_3593_ = _res.v0;
v___y_3594_ = _res.v1;
}
if (v___y_3594_ == 0)
{
lean_object* v___x_3595_; lean_object* v___f_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; uint8_t v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___f_3602_; lean_object* v___y_3603_; uint8_t v___y_3604_; 
v___x_3595_ = lean_box(v___x_3573_);
lean_inc_ref_n(v_x_3533_, 2);
lean_inc(v___y_3593_);
v___f_3596_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn___lam__0___boxed), 14, 5);
lean_closure_set(v___f_3596_, 0, v___y_3593_);
lean_closure_set(v___f_3596_, 1, v___x_3578_);
lean_closure_set(v___f_3596_, 2, v___x_3589_);
lean_closure_set(v___f_3596_, 3, v_x_3533_);
lean_closure_set(v___f_3596_, 4, v___x_3595_);
v___x_3597_ = lean_unsigned_to_nat(2u);
v___x_3598_ = lean_array_get_borrowed(v___x_3578_, v___y_3580_, v___x_3597_);
v___x_3599_ = 0;
v___x_3600_ = lean_box(v___x_3599_);
v___x_3601_ = lean_box(v___x_3573_);
lean_inc(v_00_u03b2_3591_);
lean_inc(v_00_u03b1_3590_);
v___f_3602_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__0___boxed), 23, 14);
lean_closure_set(v___f_3602_, 0, v___x_3578_);
lean_closure_set(v___f_3602_, 1, v___x_3589_);
lean_closure_set(v___f_3602_, 2, v___x_3564_);
lean_closure_set(v___f_3602_, 3, v___x_3597_);
lean_closure_set(v___f_3602_, 4, v___x_3600_);
lean_closure_set(v___f_3602_, 5, v___x_3601_);
lean_closure_set(v___f_3602_, 6, v_k_3536_);
lean_closure_set(v___f_3602_, 7, v___x_3561_);
lean_closure_set(v___f_3602_, 8, v___x_3556_);
lean_closure_set(v___f_3602_, 9, v_00_u03b1_3590_);
lean_closure_set(v___f_3602_, 10, v_00_u03b2_3591_);
lean_closure_set(v___f_3602_, 11, v___x_3569_);
lean_closure_set(v___f_3602_, 12, v___y_3593_);
lean_closure_set(v___f_3602_, 13, v_x_3533_);
lean_inc(v___x_3598_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg(v___x_3598_, v___f_3596_, v___x_3599_, v_a_3537_, v_a_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_);
v___y_3603_ = _res.v0;
v___y_3604_ = _res.v1;
}
if (v___y_3604_ == 0)
{
lean_object* v_fst_3605_; lean_object* v_snd_3606_; lean_object* v___x_3607_; lean_object* v___y_3608_; uint8_t v___y_3609_; 
v_fst_3605_ = lean_ctor_get(v___y_3603_, 0);
lean_inc(v_fst_3605_);
v_snd_3606_ = lean_ctor_get(v___y_3603_, 1);
lean_inc(v_snd_3606_);
lean_dec(v___y_3603_);
v___x_3607_ = lean_array_get(v___x_3578_, v___y_3580_, v___x_3569_);
lean_dec_ref(v___y_3580_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__2___redArg(v___x_3607_, v___f_3602_, v___x_3599_, v_a_3537_, v_a_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_);
v___y_3608_ = _res.v0;
v___y_3609_ = _res.v1;
}
if (v___y_3609_ == 0)
{
lean_object* v___x_3611_; 
if (v_isShared_3588_ == 0)
{
lean_ctor_set(v___x_3587_, 1, v_tail_3583_);
lean_ctor_set(v___x_3587_, 0, v_snd_3606_);
v___x_3611_ = v___x_3587_;
goto v_reusejp_3610_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v_snd_3606_);
lean_ctor_set(v_reuseFailAlloc_3623_, 1, v_tail_3583_);
v___x_3611_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3610_;
}
v_reusejp_3610_:
{
lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; uint8_t v_tag_3622_; 
v___x_3612_ = l_Lean_mkConst(v___x_3557_, v___x_3611_);
v___x_3613_ = lean_unsigned_to_nat(6u);
v___x_3614_ = lean_mk_empty_array_with_capacity(v___x_3613_);
v___x_3615_ = lean_array_push(v___x_3614_, v_00_u03b1_3590_);
v___x_3616_ = lean_array_push(v___x_3615_, v_00_u03b2_3591_);
v___x_3617_ = lean_array_push(v___x_3616_, v_fst_3605_);
v___x_3618_ = lean_array_push(v___x_3617_, v_x_3533_);
v___x_3619_ = lean_array_push(v___x_3618_, v___y_3608_);
v___x_3620_ = lean_array_push(v___x_3619_, v_F_3534_);
v___x_3621_ = l_Lean_mkAppN(v___x_3612_, v___x_3620_);
lean_dec_ref(v___x_3620_);
v_tag_3622_ = 0;
struct lean_results_1 _res = {v___x_3621_, v_tag_3622_};
return _res;
}
}
else
{
lean_dec(v_snd_3606_);
lean_dec(v_fst_3605_);
lean_dec(v_00_u03b2_3591_);
lean_dec(v_00_u03b1_3590_);
lean_del_object(v___x_3587_);
lean_dec_ref_known(v_tail_3583_, 2);
lean_dec_ref(v_F_3534_);
lean_dec_ref(v_x_3533_);
struct lean_results_1 _res = {v___y_3608_, v___y_3609_};
return _res;
}
}
else
{
uint8_t v_tag_3624_; 
lean_dec_ref(v___f_3602_);
lean_dec(v_00_u03b2_3591_);
lean_dec(v_00_u03b1_3590_);
lean_del_object(v___x_3587_);
lean_dec_ref_known(v_tail_3583_, 2);
lean_dec_ref(v___y_3580_);
lean_dec_ref(v_F_3534_);
lean_dec_ref(v_x_3533_);
v_tag_3624_ = 1;
struct lean_results_1 _res = {v___y_3603_, v_tag_3624_};
return _res;
}
}
else
{
uint8_t v_tag_3625_; 
lean_dec(v_00_u03b2_3591_);
lean_dec(v_00_u03b1_3590_);
lean_del_object(v___x_3587_);
lean_dec_ref_known(v_tail_3583_, 2);
lean_dec_ref(v___y_3580_);
lean_dec_ref(v_k_3536_);
lean_dec_ref(v_F_3534_);
lean_dec_ref(v_x_3533_);
v_tag_3625_ = 1;
struct lean_results_1 _res = {v___y_3593_, v_tag_3625_};
return _res;
}
}
else
{
lean_del_object(v___x_3587_);
lean_dec(v_tail_3585_);
lean_dec_ref_known(v_tail_3583_, 2);
lean_dec_ref(v___y_3580_);
lean_dec_ref(v_k_3536_);
lean_dec_ref(v_F_3534_);
lean_dec_ref(v_x_3533_);
v___y_3545_ = v_a_3537_;
v___y_3546_ = v_a_3538_;
v___y_3547_ = v_a_3539_;
v___y_3548_ = v_a_3540_;
v___y_3549_ = v_a_3541_;
v___y_3550_ = v_a_3542_;
goto v___jp_3544_;
}
}
}
else
{
lean_dec(v_tail_3584_);
lean_dec_ref_known(v_tail_3583_, 2);
lean_dec_ref(v___y_3580_);
lean_dec_ref(v_k_3536_);
lean_dec_ref(v_F_3534_);
lean_dec_ref(v_x_3533_);
v___y_3545_ = v_a_3537_;
v___y_3546_ = v_a_3538_;
v___y_3547_ = v_a_3539_;
v___y_3548_ = v_a_3540_;
v___y_3549_ = v_a_3541_;
v___y_3550_ = v_a_3542_;
goto v___jp_3544_;
}
}
else
{
lean_dec(v_tail_3583_);
lean_dec_ref(v___y_3580_);
lean_dec_ref(v_k_3536_);
lean_dec_ref(v_F_3534_);
lean_dec_ref(v_x_3533_);
v___y_3545_ = v_a_3537_;
v___y_3546_ = v_a_3538_;
v___y_3547_ = v_a_3539_;
v___y_3548_ = v_a_3540_;
v___y_3549_ = v_a_3541_;
v___y_3550_ = v_a_3542_;
goto v___jp_3544_;
}
}
else
{
lean_dec(v___x_3582_);
lean_dec_ref(v___y_3580_);
lean_dec_ref(v_k_3536_);
lean_dec_ref(v_F_3534_);
lean_dec_ref(v_x_3533_);
v___y_3545_ = v_a_3537_;
v___y_3546_ = v_a_3538_;
v___y_3547_ = v_a_3539_;
v___y_3548_ = v_a_3540_;
v___y_3549_ = v_a_3541_;
v___y_3550_ = v_a_3542_;
goto v___jp_3544_;
}
}
}
}
}
}
}
v___jp_3544_:
{
lean_object* v___x_3551_; 
v___x_3551_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___closed__3);
return l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn_spec__0(v___x_3551_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, v___y_3549_, v___y_3550_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___lam__1(lean_object* v___x_3631_, lean_object* v_a_3632_, lean_object* v_k_3633_, lean_object* v___x_3634_, lean_object* v___x_3635_, uint8_t v___x_3636_, uint8_t v___x_3637_, uint8_t v___x_3638_, lean_object* v_FNew_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_){
_start:
{
lean_object* v___y_3647_; uint8_t v___y_3648_; 
lean_inc_ref(v_FNew_3639_);
lean_inc_ref(v___x_3631_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn(v___x_3631_, v_FNew_3639_, v_a_3632_, v_k_3633_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_);
v___y_3647_ = _res.v0;
v___y_3648_ = _res.v1;
}
if (v___y_3648_ == 0)
{
lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___y_3653_; uint8_t v___y_3654_; 
v___x_3649_ = lean_mk_empty_array_with_capacity(v___x_3634_);
v___x_3650_ = lean_array_push(v___x_3649_, v___x_3635_);
v___x_3651_ = lean_array_push(v___x_3650_, v___x_3631_);
v___x_3652_ = lean_array_push(v___x_3651_, v_FNew_3639_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3652_, v___y_3647_, v___x_3636_, v___x_3637_, v___x_3636_, v___x_3637_, v___x_3638_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_);
v___y_3653_ = _res.v0;
v___y_3654_ = _res.v1;
}
lean_dec_ref(v___x_3652_);
struct lean_results_1 _res = {v___y_3653_, v___y_3654_};
return _res;
}
else
{
lean_dec_ref(v_FNew_3639_);
lean_dec_ref(v___x_3635_);
lean_dec_ref(v___x_3631_);
struct lean_results_1 _res = {v___y_3647_, v___y_3648_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn___boxed(lean_object* v_x_3655_, lean_object* v_F_3656_, lean_object* v_val_3657_, lean_object* v_k_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_, lean_object* v_a_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_, lean_object* v_a_3665_){
_start:
{
lean_object* v_res_3666_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn(v_x_3655_, v_F_3656_, v_val_3657_, v_k_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_);
v_res_3666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3666_, 0, _res.v0);
}
lean_dec(v_a_3664_);
lean_dec_ref(v_a_3663_);
lean_dec(v_a_3662_);
lean_dec_ref(v_a_3661_);
lean_dec(v_a_3660_);
lean_dec_ref(v_a_3659_);
return v_res_3666_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0(lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_){
_start:
{
lean_object* v___y_3680_; uint8_t v___y_3681_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_applyCleanWfTactic(v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_);
v___y_3680_ = _res.v0;
v___y_3681_ = _res.v1;
}
if (v___y_3681_ == 0)
{
lean_object* v_ref_3682_; uint8_t v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
lean_dec(v___y_3680_);
v_ref_3682_ = lean_ctor_get(v___y_3677_, 2);
v___x_3683_ = 0;
v___x_3684_ = l_Lean_SourceInfo_fromRef(v_ref_3682_, v___x_3683_);
v___x_3685_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__1));
v___x_3686_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___closed__2));
lean_inc(v___x_3684_);
v___x_3687_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3687_, 0, v___x_3684_);
lean_ctor_set(v___x_3687_, 1, v___x_3686_);
v___x_3688_ = l_Lean_Syntax_node1(v___x_3684_, v___x_3685_, v___x_3687_);
return l_Lean_Elab_Tactic_evalTactic(v___x_3688_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_);
}
else
{
struct lean_results_1 _res = {v___y_3680_, v___y_3681_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0___boxed(lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_){
_start:
{
lean_object* v_res_3700_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___lam__0(v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_, v___y_3697_, v___y_3698_);
v_res_3700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3700_, 0, _res.v0);
}
lean_dec(v___y_3698_);
lean_dec_ref(v___y_3697_);
lean_dec(v___y_3696_);
lean_dec_ref(v___y_3695_);
lean_dec(v___y_3694_);
lean_dec_ref(v___y_3693_);
lean_dec(v___y_3692_);
lean_dec_ref(v___y_3691_);
return v_res_3700_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic(lean_object* v_mvarId_3702_, lean_object* v_a_3703_, lean_object* v_a_3704_, lean_object* v_a_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_){
_start:
{
lean_object* v___f_3710_; lean_object* v___y_3711_; uint8_t v___y_3712_; 
v___f_3710_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_run(v_mvarId_3702_, v___f_3710_, v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_, v_a_3707_, v_a_3708_);
v___y_3711_ = _res.v0;
v___y_3712_ = _res.v1;
}
if (v___y_3712_ == 0)
{
uint8_t v___x_3713_; 
v___x_3713_ = l_List_isEmpty___redArg(v___y_3711_);
if (v___x_3713_ == 0)
{
return l_Lean_Elab_Term_reportUnsolvedGoals(v___y_3711_, v_a_3705_, v_a_3706_, v_a_3707_, v_a_3708_);
}
else
{
lean_object* v___x_3716_; uint8_t v_tag_3717_; 
lean_dec(v___y_3711_);
v___x_3716_ = lean_box(0);
v_tag_3717_ = 0;
struct lean_results_1 _res = {v___x_3716_, v_tag_3717_};
return _res;
}
}
else
{
uint8_t v_tag_3718_; 
v_tag_3718_ = 1;
struct lean_results_1 _res = {v___y_3711_, v_tag_3718_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic___boxed(lean_object* v_mvarId_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_){
_start:
{
lean_object* v_res_3727_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic(v_mvarId_3719_, v_a_3720_, v_a_3721_, v_a_3722_, v_a_3723_, v_a_3724_, v_a_3725_);
v_res_3727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3727_, 0, _res.v0);
}
lean_dec(v_a_3725_);
lean_dec_ref(v_a_3724_);
lean_dec(v_a_3723_);
lean_dec_ref(v_a_3722_);
lean_dec(v_a_3721_);
lean_dec_ref(v_a_3720_);
return v_res_3727_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3_spec__7___redArg(lean_object* v_x_3728_, lean_object* v_x_3729_, lean_object* v_x_3730_, lean_object* v_x_3731_){
_start:
{
lean_object* v_ks_3732_; lean_object* v_vs_3733_; lean_object* v___x_3735_; uint8_t v_isShared_3736_; uint8_t v_isSharedCheck_3757_; 
v_ks_3732_ = lean_ctor_get(v_x_3728_, 0);
v_vs_3733_ = lean_ctor_get(v_x_3728_, 1);
v_isSharedCheck_3757_ = !lean_is_exclusive(v_x_3728_);
if (v_isSharedCheck_3757_ == 0)
{
v___x_3735_ = v_x_3728_;
v_isShared_3736_ = v_isSharedCheck_3757_;
goto v_resetjp_3734_;
}
else
{
lean_inc(v_vs_3733_);
lean_inc(v_ks_3732_);
lean_dec(v_x_3728_);
v___x_3735_ = lean_box(0);
v_isShared_3736_ = v_isSharedCheck_3757_;
goto v_resetjp_3734_;
}
v_resetjp_3734_:
{
lean_object* v___x_3737_; uint8_t v___x_3738_; 
v___x_3737_ = lean_array_get_size(v_ks_3732_);
v___x_3738_ = lean_nat_dec_lt(v_x_3729_, v___x_3737_);
if (v___x_3738_ == 0)
{
lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3742_; 
lean_dec(v_x_3729_);
v___x_3739_ = lean_array_push(v_ks_3732_, v_x_3730_);
v___x_3740_ = lean_array_push(v_vs_3733_, v_x_3731_);
if (v_isShared_3736_ == 0)
{
lean_ctor_set(v___x_3735_, 1, v___x_3740_);
lean_ctor_set(v___x_3735_, 0, v___x_3739_);
v___x_3742_ = v___x_3735_;
goto v_reusejp_3741_;
}
else
{
lean_object* v_reuseFailAlloc_3743_; 
v_reuseFailAlloc_3743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3743_, 0, v___x_3739_);
lean_ctor_set(v_reuseFailAlloc_3743_, 1, v___x_3740_);
v___x_3742_ = v_reuseFailAlloc_3743_;
goto v_reusejp_3741_;
}
v_reusejp_3741_:
{
return v___x_3742_;
}
}
else
{
lean_object* v_k_x27_3744_; uint8_t v___x_3745_; 
v_k_x27_3744_ = lean_array_fget_borrowed(v_ks_3732_, v_x_3729_);
v___x_3745_ = l_Lean_instBEqMVarId_beq(v_x_3730_, v_k_x27_3744_);
if (v___x_3745_ == 0)
{
lean_object* v___x_3747_; 
if (v_isShared_3736_ == 0)
{
v___x_3747_ = v___x_3735_;
goto v_reusejp_3746_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v_ks_3732_);
lean_ctor_set(v_reuseFailAlloc_3751_, 1, v_vs_3733_);
v___x_3747_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3746_;
}
v_reusejp_3746_:
{
lean_object* v___x_3748_; lean_object* v___x_3749_; 
v___x_3748_ = lean_unsigned_to_nat(1u);
v___x_3749_ = lean_nat_add(v_x_3729_, v___x_3748_);
lean_dec(v_x_3729_);
v_x_3728_ = v___x_3747_;
v_x_3729_ = v___x_3749_;
goto _start;
}
}
else
{
lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3755_; 
v___x_3752_ = lean_array_fset(v_ks_3732_, v_x_3729_, v_x_3730_);
v___x_3753_ = lean_array_fset(v_vs_3733_, v_x_3729_, v_x_3731_);
lean_dec(v_x_3729_);
if (v_isShared_3736_ == 0)
{
lean_ctor_set(v___x_3735_, 1, v___x_3753_);
lean_ctor_set(v___x_3735_, 0, v___x_3752_);
v___x_3755_ = v___x_3735_;
goto v_reusejp_3754_;
}
else
{
lean_object* v_reuseFailAlloc_3756_; 
v_reuseFailAlloc_3756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3756_, 0, v___x_3752_);
lean_ctor_set(v_reuseFailAlloc_3756_, 1, v___x_3753_);
v___x_3755_ = v_reuseFailAlloc_3756_;
goto v_reusejp_3754_;
}
v_reusejp_3754_:
{
return v___x_3755_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_n_3758_, lean_object* v_k_3759_, lean_object* v_v_3760_){
_start:
{
lean_object* v___x_3761_; lean_object* v___x_3762_; 
v___x_3761_ = lean_unsigned_to_nat(0u);
v___x_3762_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3_spec__7___redArg(v_n_3758_, v___x_3761_, v_k_3759_, v_v_3760_);
return v___x_3762_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3763_; 
v___x_3763_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3763_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg(lean_object* v_x_3764_, size_t v_x_3765_, size_t v_x_3766_, lean_object* v_x_3767_, lean_object* v_x_3768_){
_start:
{
if (lean_ptr_tag(v_x_3764_) == 0)
{
lean_object* v_es_3769_; size_t v___x_3770_; size_t v___x_3771_; lean_object* v_j_3772_; lean_object* v___x_3773_; uint8_t v___x_3774_; 
v_es_3769_ = lean_ctor_get(v_x_3764_, 0);
v___x_3770_ = ((size_t)31ULL);
v___x_3771_ = lean_usize_land(v_x_3765_, v___x_3770_);
v_j_3772_ = lean_usize_to_nat(v___x_3771_);
v___x_3773_ = lean_array_get_size(v_es_3769_);
v___x_3774_ = lean_nat_dec_lt(v_j_3772_, v___x_3773_);
if (v___x_3774_ == 0)
{
lean_dec(v_j_3772_);
lean_dec(v_x_3768_);
lean_dec(v_x_3767_);
return v_x_3764_;
}
else
{
lean_object* v___x_3776_; uint8_t v_isShared_3777_; uint8_t v_isSharedCheck_3814_; 
lean_inc_ref(v_es_3769_);
v_isSharedCheck_3814_ = !lean_is_exclusive(v_x_3764_);
if (v_isSharedCheck_3814_ == 0)
{
lean_object* v_unused_3815_; 
v_unused_3815_ = lean_ctor_get(v_x_3764_, 0);
lean_dec(v_unused_3815_);
v___x_3776_ = v_x_3764_;
v_isShared_3777_ = v_isSharedCheck_3814_;
goto v_resetjp_3775_;
}
else
{
lean_dec(v_x_3764_);
v___x_3776_ = lean_box(0);
v_isShared_3777_ = v_isSharedCheck_3814_;
goto v_resetjp_3775_;
}
v_resetjp_3775_:
{
lean_object* v_xs_3778_; lean_object* v_v_3779_; lean_object* v___x_3780_; lean_object* v_xs_x27_3781_; lean_object* v___y_3783_; 
v_xs_3778_ = lean_ensure_exclusive_array(v_es_3769_);
v_v_3779_ = lean_array_fget_borrowed(v_xs_3778_, v_j_3772_);
v___x_3780_ = lean_box(0);
v_xs_x27_3781_ = lean_array_fset_exclusive_no_dec(v_xs_3778_, v_j_3772_, v___x_3780_);
switch(lean_obj_tag(v_v_3779_))
{
case 0:
{
lean_object* v_key_3788_; lean_object* v_val_3789_; lean_object* v___x_3791_; uint8_t v_isShared_3792_; uint8_t v_isSharedCheck_3799_; 
v_key_3788_ = lean_ctor_get(v_v_3779_, 0);
v_val_3789_ = lean_ctor_get(v_v_3779_, 1);
v_isSharedCheck_3799_ = !lean_is_exclusive(v_v_3779_);
if (v_isSharedCheck_3799_ == 0)
{
v___x_3791_ = v_v_3779_;
v_isShared_3792_ = v_isSharedCheck_3799_;
goto v_resetjp_3790_;
}
else
{
lean_inc(v_val_3789_);
lean_inc(v_key_3788_);
lean_dec(v_v_3779_);
v___x_3791_ = lean_box(0);
v_isShared_3792_ = v_isSharedCheck_3799_;
goto v_resetjp_3790_;
}
v_resetjp_3790_:
{
uint8_t v___x_3793_; 
v___x_3793_ = l_Lean_instBEqMVarId_beq(v_x_3767_, v_key_3788_);
if (v___x_3793_ == 0)
{
lean_object* v___x_3794_; lean_object* v___x_3795_; 
lean_del_object(v___x_3791_);
v___x_3794_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3788_, v_val_3789_, v_x_3767_, v_x_3768_);
v___x_3795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3795_, 0, v___x_3794_);
v___y_3783_ = v___x_3795_;
goto v___jp_3782_;
}
else
{
lean_object* v___x_3797_; 
lean_dec(v_val_3789_);
lean_dec(v_key_3788_);
if (v_isShared_3792_ == 0)
{
lean_ctor_set(v___x_3791_, 1, v_x_3768_);
lean_ctor_set(v___x_3791_, 0, v_x_3767_);
v___x_3797_ = v___x_3791_;
goto v_reusejp_3796_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v_x_3767_);
lean_ctor_set(v_reuseFailAlloc_3798_, 1, v_x_3768_);
v___x_3797_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3796_;
}
v_reusejp_3796_:
{
v___y_3783_ = v___x_3797_;
goto v___jp_3782_;
}
}
}
}
case 1:
{
lean_object* v_node_3800_; lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3812_; 
v_node_3800_ = lean_ctor_get(v_v_3779_, 0);
v_isSharedCheck_3812_ = !lean_is_exclusive(v_v_3779_);
if (v_isSharedCheck_3812_ == 0)
{
v___x_3802_ = v_v_3779_;
v_isShared_3803_ = v_isSharedCheck_3812_;
goto v_resetjp_3801_;
}
else
{
lean_inc(v_node_3800_);
lean_dec(v_v_3779_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3812_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
size_t v___x_3804_; size_t v___x_3805_; size_t v___x_3806_; size_t v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3810_; 
v___x_3804_ = ((size_t)5ULL);
v___x_3805_ = lean_usize_shift_right(v_x_3765_, v___x_3804_);
v___x_3806_ = ((size_t)1ULL);
v___x_3807_ = lean_usize_add(v_x_3766_, v___x_3806_);
v___x_3808_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg(v_node_3800_, v___x_3805_, v___x_3807_, v_x_3767_, v_x_3768_);
if (v_isShared_3803_ == 0)
{
lean_ctor_set(v___x_3802_, 0, v___x_3808_);
v___x_3810_ = v___x_3802_;
goto v_reusejp_3809_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v___x_3808_);
v___x_3810_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3809_;
}
v_reusejp_3809_:
{
v___y_3783_ = v___x_3810_;
goto v___jp_3782_;
}
}
}
case 2:
{
lean_object* v___x_3813_; 
v___x_3813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3813_, 0, v_x_3767_);
lean_ctor_set(v___x_3813_, 1, v_x_3768_);
v___y_3783_ = v___x_3813_;
goto v___jp_3782_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3782_:
{
lean_object* v___x_3784_; lean_object* v___x_3786_; 
v___x_3784_ = lean_array_fset(v_xs_x27_3781_, v_j_3772_, v___y_3783_);
lean_dec(v_j_3772_);
if (v_isShared_3777_ == 0)
{
lean_ctor_set(v___x_3776_, 0, v___x_3784_);
v___x_3786_ = v___x_3776_;
goto v_reusejp_3785_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v___x_3784_);
v___x_3786_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3785_;
}
v_reusejp_3785_:
{
return v___x_3786_;
}
}
}
}
}
else
{
lean_object* v_ks_3816_; lean_object* v_vs_3817_; lean_object* v___x_3819_; uint8_t v_isShared_3820_; uint8_t v_isSharedCheck_3835_; 
v_ks_3816_ = lean_ctor_get(v_x_3764_, 0);
v_vs_3817_ = lean_ctor_get(v_x_3764_, 1);
v_isSharedCheck_3835_ = !lean_is_exclusive(v_x_3764_);
if (v_isSharedCheck_3835_ == 0)
{
v___x_3819_ = v_x_3764_;
v_isShared_3820_ = v_isSharedCheck_3835_;
goto v_resetjp_3818_;
}
else
{
lean_inc(v_vs_3817_);
lean_inc(v_ks_3816_);
lean_dec(v_x_3764_);
v___x_3819_ = lean_box(0);
v_isShared_3820_ = v_isSharedCheck_3835_;
goto v_resetjp_3818_;
}
v_resetjp_3818_:
{
lean_object* v___x_3822_; 
if (v_isShared_3820_ == 0)
{
v___x_3822_ = v___x_3819_;
goto v_reusejp_3821_;
}
else
{
lean_object* v_reuseFailAlloc_3834_; 
v_reuseFailAlloc_3834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3834_, 0, v_ks_3816_);
lean_ctor_set(v_reuseFailAlloc_3834_, 1, v_vs_3817_);
v___x_3822_ = v_reuseFailAlloc_3834_;
goto v_reusejp_3821_;
}
v_reusejp_3821_:
{
lean_object* v_newNode_3823_; size_t v___x_3824_; uint8_t v___x_3825_; 
v_newNode_3823_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3___redArg(v___x_3822_, v_x_3767_, v_x_3768_);
v___x_3824_ = ((size_t)7ULL);
v___x_3825_ = lean_usize_dec_le(v___x_3824_, v_x_3766_);
if (v___x_3825_ == 0)
{
lean_object* v___x_3826_; lean_object* v___x_3827_; uint8_t v___x_3828_; 
v___x_3826_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3823_);
v___x_3827_ = lean_unsigned_to_nat(4u);
v___x_3828_ = lean_nat_dec_lt(v___x_3826_, v___x_3827_);
lean_dec(v___x_3826_);
if (v___x_3828_ == 0)
{
lean_object* v_ks_3829_; lean_object* v_vs_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; 
v_ks_3829_ = lean_ctor_get(v_newNode_3823_, 0);
lean_inc_ref(v_ks_3829_);
v_vs_3830_ = lean_ctor_get(v_newNode_3823_, 1);
lean_inc_ref(v_vs_3830_);
lean_dec_ref(v_newNode_3823_);
v___x_3831_ = lean_unsigned_to_nat(0u);
v___x_3832_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_3833_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___redArg(v_x_3766_, v_ks_3829_, v_vs_3830_, v___x_3831_, v___x_3832_);
lean_dec_ref(v_vs_3830_);
lean_dec_ref(v_ks_3829_);
return v___x_3833_;
}
else
{
return v_newNode_3823_;
}
}
else
{
return v_newNode_3823_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___redArg(size_t v_depth_3836_, lean_object* v_keys_3837_, lean_object* v_vals_3838_, lean_object* v_i_3839_, lean_object* v_entries_3840_){
_start:
{
lean_object* v___x_3841_; uint8_t v___x_3842_; 
v___x_3841_ = lean_array_get_size(v_keys_3837_);
v___x_3842_ = lean_nat_dec_lt(v_i_3839_, v___x_3841_);
if (v___x_3842_ == 0)
{
lean_dec(v_i_3839_);
return v_entries_3840_;
}
else
{
lean_object* v_k_3843_; lean_object* v_v_3844_; uint64_t v___x_3845_; size_t v_h_3846_; size_t v___x_3847_; lean_object* v___x_3848_; size_t v___x_3849_; size_t v___x_3850_; size_t v___x_3851_; size_t v_h_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; 
v_k_3843_ = lean_array_fget_borrowed(v_keys_3837_, v_i_3839_);
v_v_3844_ = lean_array_fget_borrowed(v_vals_3838_, v_i_3839_);
v___x_3845_ = l_Lean_instHashableMVarId_hash(v_k_3843_);
v_h_3846_ = lean_uint64_to_usize(v___x_3845_);
v___x_3847_ = ((size_t)5ULL);
v___x_3848_ = lean_unsigned_to_nat(1u);
v___x_3849_ = ((size_t)1ULL);
v___x_3850_ = lean_usize_sub(v_depth_3836_, v___x_3849_);
v___x_3851_ = lean_usize_mul(v___x_3847_, v___x_3850_);
v_h_3852_ = lean_usize_shift_right(v_h_3846_, v___x_3851_);
v___x_3853_ = lean_nat_add(v_i_3839_, v___x_3848_);
lean_dec(v_i_3839_);
lean_inc(v_v_3844_);
lean_inc(v_k_3843_);
v___x_3854_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg(v_entries_3840_, v_h_3852_, v_depth_3836_, v_k_3843_, v_v_3844_);
v_i_3839_ = v___x_3853_;
v_entries_3840_ = v___x_3854_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_depth_3856_, lean_object* v_keys_3857_, lean_object* v_vals_3858_, lean_object* v_i_3859_, lean_object* v_entries_3860_){
_start:
{
size_t v_depth_boxed_3861_; lean_object* v_res_3862_; 
v_depth_boxed_3861_ = lean_unbox_usize(v_depth_3856_);
lean_dec(v_depth_3856_);
v_res_3862_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___redArg(v_depth_boxed_3861_, v_keys_3857_, v_vals_3858_, v_i_3859_, v_entries_3860_);
lean_dec_ref(v_vals_3858_);
lean_dec_ref(v_keys_3857_);
return v_res_3862_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_3863_, lean_object* v_x_3864_, lean_object* v_x_3865_, lean_object* v_x_3866_, lean_object* v_x_3867_){
_start:
{
size_t v_x_3242__boxed_3868_; size_t v_x_3243__boxed_3869_; lean_object* v_res_3870_; 
v_x_3242__boxed_3868_ = lean_unbox_usize(v_x_3864_);
lean_dec(v_x_3864_);
v_x_3243__boxed_3869_ = lean_unbox_usize(v_x_3865_);
lean_dec(v_x_3865_);
v_res_3870_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg(v_x_3863_, v_x_3242__boxed_3868_, v_x_3243__boxed_3869_, v_x_3866_, v_x_3867_);
return v_res_3870_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0___redArg(lean_object* v_x_3871_, lean_object* v_x_3872_, lean_object* v_x_3873_){
_start:
{
uint64_t v___x_3874_; size_t v___x_3875_; size_t v___x_3876_; lean_object* v___x_3877_; 
v___x_3874_ = l_Lean_instHashableMVarId_hash(v_x_3872_);
v___x_3875_ = lean_uint64_to_usize(v___x_3874_);
v___x_3876_ = ((size_t)1ULL);
v___x_3877_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg(v_x_3871_, v___x_3875_, v___x_3876_, v_x_3872_, v_x_3873_);
return v___x_3877_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___redArg(lean_object* v_mvarId_3878_, lean_object* v_val_3879_, lean_object* v___y_3880_){
_start:
{
lean_object* v___x_3882_; lean_object* v_mctx_3883_; lean_object* v_cache_3884_; lean_object* v_zetaDeltaFVarIds_3885_; lean_object* v_postponed_3886_; lean_object* v_diag_3887_; lean_object* v___x_3889_; uint8_t v_isShared_3890_; uint8_t v_isSharedCheck_3916_; 
v___x_3882_ = lean_st_ref_take(v___y_3880_);
v_mctx_3883_ = lean_ctor_get(v___x_3882_, 0);
v_cache_3884_ = lean_ctor_get(v___x_3882_, 1);
v_zetaDeltaFVarIds_3885_ = lean_ctor_get(v___x_3882_, 2);
v_postponed_3886_ = lean_ctor_get(v___x_3882_, 3);
v_diag_3887_ = lean_ctor_get(v___x_3882_, 4);
v_isSharedCheck_3916_ = !lean_is_exclusive(v___x_3882_);
if (v_isSharedCheck_3916_ == 0)
{
v___x_3889_ = v___x_3882_;
v_isShared_3890_ = v_isSharedCheck_3916_;
goto v_resetjp_3888_;
}
else
{
lean_inc(v_diag_3887_);
lean_inc(v_postponed_3886_);
lean_inc(v_zetaDeltaFVarIds_3885_);
lean_inc(v_cache_3884_);
lean_inc(v_mctx_3883_);
lean_dec(v___x_3882_);
v___x_3889_ = lean_box(0);
v_isShared_3890_ = v_isSharedCheck_3916_;
goto v_resetjp_3888_;
}
v_resetjp_3888_:
{
lean_object* v_depth_3891_; lean_object* v_levelAssignDepth_3892_; lean_object* v_lmvarCounter_3893_; lean_object* v_mvarCounter_3894_; lean_object* v_lDecls_3895_; lean_object* v_decls_3896_; lean_object* v_userNames_3897_; lean_object* v_lAssignment_3898_; lean_object* v_eAssignment_3899_; lean_object* v_dAssignment_3900_; lean_object* v_instanceTypedMVars_3901_; lean_object* v___x_3903_; uint8_t v_isShared_3904_; uint8_t v_isSharedCheck_3915_; 
v_depth_3891_ = lean_ctor_get(v_mctx_3883_, 0);
v_levelAssignDepth_3892_ = lean_ctor_get(v_mctx_3883_, 1);
v_lmvarCounter_3893_ = lean_ctor_get(v_mctx_3883_, 2);
v_mvarCounter_3894_ = lean_ctor_get(v_mctx_3883_, 3);
v_lDecls_3895_ = lean_ctor_get(v_mctx_3883_, 4);
v_decls_3896_ = lean_ctor_get(v_mctx_3883_, 5);
v_userNames_3897_ = lean_ctor_get(v_mctx_3883_, 6);
v_lAssignment_3898_ = lean_ctor_get(v_mctx_3883_, 7);
v_eAssignment_3899_ = lean_ctor_get(v_mctx_3883_, 8);
v_dAssignment_3900_ = lean_ctor_get(v_mctx_3883_, 9);
v_instanceTypedMVars_3901_ = lean_ctor_get(v_mctx_3883_, 10);
v_isSharedCheck_3915_ = !lean_is_exclusive(v_mctx_3883_);
if (v_isSharedCheck_3915_ == 0)
{
v___x_3903_ = v_mctx_3883_;
v_isShared_3904_ = v_isSharedCheck_3915_;
goto v_resetjp_3902_;
}
else
{
lean_inc(v_instanceTypedMVars_3901_);
lean_inc(v_dAssignment_3900_);
lean_inc(v_eAssignment_3899_);
lean_inc(v_lAssignment_3898_);
lean_inc(v_userNames_3897_);
lean_inc(v_decls_3896_);
lean_inc(v_lDecls_3895_);
lean_inc(v_mvarCounter_3894_);
lean_inc(v_lmvarCounter_3893_);
lean_inc(v_levelAssignDepth_3892_);
lean_inc(v_depth_3891_);
lean_dec(v_mctx_3883_);
v___x_3903_ = lean_box(0);
v_isShared_3904_ = v_isSharedCheck_3915_;
goto v_resetjp_3902_;
}
v_resetjp_3902_:
{
lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3908_; 
v___x_3905_ = lean_box(0);
v___x_3906_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0___redArg(v_eAssignment_3899_, v_mvarId_3878_, v_val_3879_);
if (v_isShared_3904_ == 0)
{
lean_ctor_set(v___x_3903_, 8, v___x_3906_);
v___x_3908_ = v___x_3903_;
goto v_reusejp_3907_;
}
else
{
lean_object* v_reuseFailAlloc_3914_; 
v_reuseFailAlloc_3914_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_3914_, 0, v_depth_3891_);
lean_ctor_set(v_reuseFailAlloc_3914_, 1, v_levelAssignDepth_3892_);
lean_ctor_set(v_reuseFailAlloc_3914_, 2, v_lmvarCounter_3893_);
lean_ctor_set(v_reuseFailAlloc_3914_, 3, v_mvarCounter_3894_);
lean_ctor_set(v_reuseFailAlloc_3914_, 4, v_lDecls_3895_);
lean_ctor_set(v_reuseFailAlloc_3914_, 5, v_decls_3896_);
lean_ctor_set(v_reuseFailAlloc_3914_, 6, v_userNames_3897_);
lean_ctor_set(v_reuseFailAlloc_3914_, 7, v_lAssignment_3898_);
lean_ctor_set(v_reuseFailAlloc_3914_, 8, v___x_3906_);
lean_ctor_set(v_reuseFailAlloc_3914_, 9, v_dAssignment_3900_);
lean_ctor_set(v_reuseFailAlloc_3914_, 10, v_instanceTypedMVars_3901_);
v___x_3908_ = v_reuseFailAlloc_3914_;
goto v_reusejp_3907_;
}
v_reusejp_3907_:
{
lean_object* v___x_3910_; 
if (v_isShared_3890_ == 0)
{
lean_ctor_set(v___x_3889_, 0, v___x_3908_);
v___x_3910_ = v___x_3889_;
goto v_reusejp_3909_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v___x_3908_);
lean_ctor_set(v_reuseFailAlloc_3913_, 1, v_cache_3884_);
lean_ctor_set(v_reuseFailAlloc_3913_, 2, v_zetaDeltaFVarIds_3885_);
lean_ctor_set(v_reuseFailAlloc_3913_, 3, v_postponed_3886_);
lean_ctor_set(v_reuseFailAlloc_3913_, 4, v_diag_3887_);
v___x_3910_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3909_;
}
v_reusejp_3909_:
{
lean_object* v___x_3911_; uint8_t v_tag_3912_; 
v___x_3911_ = lean_st_ref_put(v___y_3880_, v___x_3910_);
v_tag_3912_ = 0;
struct lean_results_1 _res = {v___x_3905_, v_tag_3912_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___redArg___boxed(lean_object* v_mvarId_3917_, lean_object* v_val_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_){
_start:
{
lean_object* v_res_3921_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___redArg(v_mvarId_3917_, v_val_3918_, v___y_3919_);
v_res_3921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3921_, 0, _res.v0);
}
lean_dec(v___y_3919_);
return v_res_3921_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_assignSubsumed___lam__0(lean_object* v_mv_u2081_3926_, lean_object* v_mv_u2082_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_){
_start:
{
lean_object* v___y_3936_; uint8_t v___y_3937_; 
lean_inc(v_mv_u2081_3926_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mv_u2081_3926_, v___y_3928_, v___y_3929_, v___y_3930_, v___y_3931_);
v___y_3936_ = _res.v0;
v___y_3937_ = _res.v1;
}
if (v___y_3937_ == 0)
{
lean_object* v___y_3938_; uint8_t v___y_3939_; 
lean_inc(v_mv_u2082_3927_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mv_u2082_3927_, v___y_3928_, v___y_3929_, v___y_3930_, v___y_3931_);
v___y_3938_ = _res.v0;
v___y_3939_ = _res.v1;
}
if (v___y_3939_ == 0)
{
lean_object* v_lctx_3940_; lean_object* v_type_3941_; lean_object* v_lctx_3942_; lean_object* v_type_3943_; uint8_t v___x_3944_; 
v_lctx_3940_ = lean_ctor_get(v___y_3936_, 1);
lean_inc_ref(v_lctx_3940_);
v_type_3941_ = lean_ctor_get(v___y_3936_, 2);
lean_inc_ref(v_type_3941_);
lean_dec(v___y_3936_);
v_lctx_3942_ = lean_ctor_get(v___y_3938_, 1);
lean_inc_ref(v_lctx_3942_);
v_type_3943_ = lean_ctor_get(v___y_3938_, 2);
lean_inc_ref(v_type_3943_);
lean_dec(v___y_3938_);
v___x_3944_ = lean_expr_eqv(v_type_3941_, v_type_3943_);
lean_dec_ref(v_type_3943_);
lean_dec_ref(v_type_3941_);
if (v___x_3944_ == 0)
{
lean_dec_ref(v_lctx_3942_);
lean_dec_ref(v_lctx_3940_);
lean_dec(v_mv_u2082_3927_);
lean_dec(v_mv_u2081_3926_);
goto v___jp_3933_;
}
else
{
lean_object* v___x_3945_; uint8_t v___x_3946_; 
v___x_3945_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_processApp___closed__0));
v___x_3946_ = l_Lean_LocalContext_isSubPrefixOf(v_lctx_3940_, v_lctx_3942_, v___x_3945_);
if (v___x_3946_ == 0)
{
uint8_t v___x_3947_; 
v___x_3947_ = l_Lean_LocalContext_isSubPrefixOf(v_lctx_3942_, v_lctx_3940_, v___x_3945_);
lean_dec_ref(v_lctx_3940_);
lean_dec_ref(v_lctx_3942_);
if (v___x_3947_ == 0)
{
lean_dec(v_mv_u2082_3927_);
lean_dec(v_mv_u2081_3926_);
goto v___jp_3933_;
}
else
{
lean_object* v___x_3948_; lean_object* v___y_3949_; uint8_t v___y_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; uint8_t v_tag_3954_; 
v___x_3948_ = l_Lean_Expr_mvar___override(v_mv_u2082_3927_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___redArg(v_mv_u2081_3926_, v___x_3948_, v___y_3929_);
v___y_3949_ = _res.v0;
v___y_3950_ = _res.v1;
}
lean_dec(v___y_3949_);
v___x_3951_ = lean_box(v___x_3946_);
v___x_3952_ = lean_box(v___x_3944_);
v___x_3953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3953_, 0, v___x_3951_);
lean_ctor_set(v___x_3953_, 1, v___x_3952_);
v_tag_3954_ = 0;
struct lean_results_1 _res = {v___x_3953_, v_tag_3954_};
return _res;
}
}
else
{
lean_object* v___x_3955_; lean_object* v___y_3956_; uint8_t v___y_3957_; uint8_t v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; uint8_t v_tag_3962_; 
lean_dec_ref(v_lctx_3942_);
lean_dec_ref(v_lctx_3940_);
v___x_3955_ = l_Lean_Expr_mvar___override(v_mv_u2081_3926_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___redArg(v_mv_u2082_3927_, v___x_3955_, v___y_3929_);
v___y_3956_ = _res.v0;
v___y_3957_ = _res.v1;
}
lean_dec(v___y_3956_);
v___x_3958_ = 0;
v___x_3959_ = lean_box(v___x_3944_);
v___x_3960_ = lean_box(v___x_3958_);
v___x_3961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3961_, 0, v___x_3959_);
lean_ctor_set(v___x_3961_, 1, v___x_3960_);
v_tag_3962_ = 0;
struct lean_results_1 _res = {v___x_3961_, v_tag_3962_};
return _res;
}
}
}
else
{
uint8_t v_tag_3963_; 
lean_dec(v___y_3936_);
lean_dec(v_mv_u2082_3927_);
lean_dec(v_mv_u2081_3926_);
v_tag_3963_ = 1;
struct lean_results_1 _res = {v___y_3938_, v_tag_3963_};
return _res;
}
}
else
{
uint8_t v_tag_3964_; 
lean_dec(v_mv_u2082_3927_);
lean_dec(v_mv_u2081_3926_);
v_tag_3964_ = 1;
struct lean_results_1 _res = {v___y_3936_, v_tag_3964_};
return _res;
}
v___jp_3933_:
{
lean_object* v___x_3934_; uint8_t v_tag_3935_; 
v___x_3934_ = ((lean_object*)(l_Lean_Elab_WF_assignSubsumed___lam__0___closed__0));
v_tag_3935_ = 0;
struct lean_results_1 _res = {v___x_3934_, v_tag_3935_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_assignSubsumed___lam__0___boxed(lean_object* v_mv_u2081_3965_, lean_object* v_mv_u2082_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_){
_start:
{
lean_object* v_res_3972_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_assignSubsumed___lam__0(v_mv_u2081_3965_, v_mv_u2082_3966_, v___y_3967_, v___y_3968_, v___y_3969_, v___y_3970_);
v_res_3972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3972_, 0, _res.v0);
}
lean_dec(v___y_3970_);
lean_dec_ref(v___y_3969_);
lean_dec(v___y_3968_);
lean_dec_ref(v___y_3967_);
return v_res_3972_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__1(lean_object* v_f_3973_, lean_object* v___x_3974_, lean_object* v___x_3975_, lean_object* v___x_3976_, lean_object* v_a_3977_, uint8_t v___x_3978_, lean_object* v_snd_3979_, lean_object* v_fst_3980_, lean_object* v_next_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_){
_start:
{
lean_object* v___x_3987_; 
v___x_3987_ = lean_apply_7(v_f_3973_, v___x_3974_, v___x_3975_, v___y_3982_, v___y_3983_, v___y_3984_, v___y_3985_, lean_box(0));
if (lean_ptr_tag(v___x_3987_) == 0)
{
lean_object* v_a_3988_; lean_object* v___x_3990_; uint8_t v_isShared_3991_; uint8_t v_isSharedCheck_4023_; 
v_a_3988_ = lean_ctor_get(v___x_3987_, 0);
v_isSharedCheck_4023_ = !lean_is_exclusive(v___x_3987_);
if (v_isSharedCheck_4023_ == 0)
{
v___x_3990_ = v___x_3987_;
v_isShared_3991_ = v_isSharedCheck_4023_;
goto v_resetjp_3989_;
}
else
{
lean_inc(v_a_3988_);
lean_dec(v___x_3987_);
v___x_3990_ = lean_box(0);
v_isShared_3991_ = v_isSharedCheck_4023_;
goto v_resetjp_3989_;
}
v_resetjp_3989_:
{
lean_object* v_fst_3992_; lean_object* v_snd_3993_; lean_object* v___x_3995_; uint8_t v_isShared_3996_; uint8_t v_isSharedCheck_4022_; 
v_fst_3992_ = lean_ctor_get(v_a_3988_, 0);
v_snd_3993_ = lean_ctor_get(v_a_3988_, 1);
v_isSharedCheck_4022_ = !lean_is_exclusive(v_a_3988_);
if (v_isSharedCheck_4022_ == 0)
{
v___x_3995_ = v_a_3988_;
v_isShared_3996_ = v_isSharedCheck_4022_;
goto v_resetjp_3994_;
}
else
{
lean_inc(v_snd_3993_);
lean_inc(v_fst_3992_);
lean_dec(v_a_3988_);
v___x_3995_ = lean_box(0);
v_isShared_3996_ = v_isSharedCheck_4022_;
goto v_resetjp_3994_;
}
v_resetjp_3994_:
{
lean_object* v_removed_3998_; lean_object* v_numRemoved_3999_; uint8_t v___x_4018_; 
v___x_4018_ = lean_unbox(v_fst_3992_);
lean_dec(v_fst_3992_);
if (v___x_4018_ == 0)
{
lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; 
v___x_4019_ = lean_nat_add(v_snd_3979_, v___x_3976_);
lean_dec(v_snd_3979_);
v___x_4020_ = lean_box(v___x_3978_);
v___x_4021_ = lean_array_set(v_fst_3980_, v_next_3981_, v___x_4020_);
v_removed_3998_ = v___x_4021_;
v_numRemoved_3999_ = v___x_4019_;
goto v___jp_3997_;
}
else
{
v_removed_3998_ = v_fst_3980_;
v_numRemoved_3999_ = v_snd_3979_;
goto v___jp_3997_;
}
v___jp_3997_:
{
uint8_t v___x_4000_; 
v___x_4000_ = lean_unbox(v_snd_3993_);
lean_dec(v_snd_3993_);
if (v___x_4000_ == 0)
{
lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4005_; 
v___x_4001_ = lean_nat_add(v_numRemoved_3999_, v___x_3976_);
lean_dec(v_numRemoved_3999_);
v___x_4002_ = lean_box(v___x_3978_);
v___x_4003_ = lean_array_set(v_removed_3998_, v_a_3977_, v___x_4002_);
if (v_isShared_3996_ == 0)
{
lean_ctor_set(v___x_3995_, 1, v___x_4001_);
lean_ctor_set(v___x_3995_, 0, v___x_4003_);
v___x_4005_ = v___x_3995_;
goto v_reusejp_4004_;
}
else
{
lean_object* v_reuseFailAlloc_4010_; 
v_reuseFailAlloc_4010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4010_, 0, v___x_4003_);
lean_ctor_set(v_reuseFailAlloc_4010_, 1, v___x_4001_);
v___x_4005_ = v_reuseFailAlloc_4010_;
goto v_reusejp_4004_;
}
v_reusejp_4004_:
{
lean_object* v___x_4007_; 
if (v_isShared_3991_ == 0)
{
lean_ctor_set_tag(v___x_3990_, 1);
lean_ctor_set(v___x_3990_, 0, v___x_4005_);
v___x_4007_ = v___x_3990_;
goto v_reusejp_4006_;
}
else
{
lean_object* v_reuseFailAlloc_4009_; 
v_reuseFailAlloc_4009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4009_, 0, v___x_4005_);
v___x_4007_ = v_reuseFailAlloc_4009_;
goto v_reusejp_4006_;
}
v_reusejp_4006_:
{
uint8_t v_tag_4008_; 
v_tag_4008_ = 0;
struct lean_results_1 _res = {v___x_4007_, v_tag_4008_};
return _res;
}
}
}
else
{
lean_object* v___x_4012_; 
if (v_isShared_3996_ == 0)
{
lean_ctor_set(v___x_3995_, 1, v_numRemoved_3999_);
lean_ctor_set(v___x_3995_, 0, v_removed_3998_);
v___x_4012_ = v___x_3995_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4017_; 
v_reuseFailAlloc_4017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4017_, 0, v_removed_3998_);
lean_ctor_set(v_reuseFailAlloc_4017_, 1, v_numRemoved_3999_);
v___x_4012_ = v_reuseFailAlloc_4017_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
lean_object* v___x_4014_; 
if (v_isShared_3991_ == 0)
{
lean_ctor_set_tag(v___x_3990_, 1);
lean_ctor_set(v___x_3990_, 0, v___x_4012_);
v___x_4014_ = v___x_3990_;
goto v_reusejp_4013_;
}
else
{
lean_object* v_reuseFailAlloc_4016_; 
v_reuseFailAlloc_4016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4016_, 0, v___x_4012_);
v___x_4014_ = v_reuseFailAlloc_4016_;
goto v_reusejp_4013_;
}
v_reusejp_4013_:
{
uint8_t v_tag_4015_; 
v_tag_4015_ = 0;
struct lean_results_1 _res = {v___x_4014_, v_tag_4015_};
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
lean_object* v_a_4024_; uint8_t v_tag_4025_; 
lean_dec(v_fst_3980_);
lean_dec(v_snd_3979_);
v_a_4024_ = lean_ctor_get(v___x_3987_, 0);
lean_inc(v_a_4024_);
lean_dec_ref_known(v___x_3987_, 1);
v_tag_4025_ = 1;
struct lean_results_1 _res = {v_a_4024_, v_tag_4025_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__1___boxed(lean_object* v_f_4026_, lean_object* v___x_4027_, lean_object* v___x_4028_, lean_object* v___x_4029_, lean_object* v_a_4030_, lean_object* v___x_4031_, lean_object* v_snd_4032_, lean_object* v_fst_4033_, lean_object* v_next_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_){
_start:
{
uint8_t v___x_3558__boxed_4040_; lean_object* v_res_4041_; 
v___x_3558__boxed_4040_ = lean_unbox(v___x_4031_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__1(v_f_4026_, v___x_4027_, v___x_4028_, v___x_4029_, v_a_4030_, v___x_3558__boxed_4040_, v_snd_4032_, v_fst_4033_, v_next_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_);
v_res_4041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4041_, 0, _res.v0);
}
lean_dec(v_next_4034_);
lean_dec(v_a_4030_);
lean_dec(v___x_4029_);
return v_res_4041_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__0(lean_object* v___x_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_){
_start:
{
uint8_t v_tag_4048_; 
v_tag_4048_ = 0;
struct lean_results_1 _res = {v___x_4042_, v_tag_4048_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v___x_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_){
_start:
{
lean_object* v_res_4055_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__0(v___x_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_);
v_res_4055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4055_, 0, _res.v0);
}
lean_dec(v___y_4053_);
lean_dec_ref(v___y_4052_);
lean_dec(v___y_4051_);
lean_dec_ref(v___y_4050_);
return v_res_4055_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg(lean_object* v_upperBound_4056_, lean_object* v_next_4057_, lean_object* v_a_4058_, lean_object* v_f_4059_, lean_object* v_a_4060_, lean_object* v_b_4061_, lean_object* v___y_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_, lean_object* v___y_4065_){
_start:
{
uint8_t v___x_4067_; 
v___x_4067_ = lean_nat_dec_lt(v_a_4060_, v_upperBound_4056_);
if (v___x_4067_ == 0)
{
uint8_t v_tag_4068_; 
lean_dec(v_a_4060_);
lean_dec_ref(v_f_4059_);
lean_dec(v_next_4057_);
v_tag_4068_ = 0;
struct lean_results_1 _res = {v_b_4061_, v_tag_4068_};
return _res;
}
else
{
lean_object* v_fst_4069_; lean_object* v_snd_4070_; lean_object* v___x_4072_; uint8_t v_isShared_4073_; uint8_t v_isSharedCheck_4104_; 
v_fst_4069_ = lean_ctor_get(v_b_4061_, 0);
v_snd_4070_ = lean_ctor_get(v_b_4061_, 1);
v_isSharedCheck_4104_ = !lean_is_exclusive(v_b_4061_);
if (v_isSharedCheck_4104_ == 0)
{
v___x_4072_ = v_b_4061_;
v_isShared_4073_ = v_isSharedCheck_4104_;
goto v_resetjp_4071_;
}
else
{
lean_inc(v_snd_4070_);
lean_inc(v_fst_4069_);
lean_dec(v_b_4061_);
v___x_4072_ = lean_box(0);
v_isShared_4073_ = v_isSharedCheck_4104_;
goto v_resetjp_4071_;
}
v_resetjp_4071_:
{
lean_object* v___x_4074_; lean_object* v___y_4076_; uint8_t v___x_4093_; lean_object* v___x_4094_; lean_object* v___x_4095_; uint8_t v___x_4096_; 
v___x_4074_ = lean_unsigned_to_nat(1u);
v___x_4093_ = 0;
v___x_4094_ = lean_box(v___x_4093_);
v___x_4095_ = lean_array_get(v___x_4094_, v_fst_4069_, v_next_4057_);
lean_dec(v___x_4094_);
v___x_4096_ = lean_unbox(v___x_4095_);
lean_dec(v___x_4095_);
if (v___x_4096_ == 0)
{
lean_object* v___x_4097_; lean_object* v___x_4098_; uint8_t v___x_4099_; 
v___x_4097_ = lean_box(v___x_4093_);
v___x_4098_ = lean_array_get(v___x_4097_, v_fst_4069_, v_a_4060_);
lean_dec(v___x_4097_);
v___x_4099_ = lean_unbox(v___x_4098_);
lean_dec(v___x_4098_);
if (v___x_4099_ == 0)
{
lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___f_4103_; 
lean_del_object(v___x_4072_);
v___x_4100_ = lean_array_fget_borrowed(v_a_4058_, v_next_4057_);
v___x_4101_ = lean_array_fget_borrowed(v_a_4058_, v_a_4060_);
v___x_4102_ = lean_box(v___x_4067_);
lean_inc(v_next_4057_);
lean_inc(v_a_4060_);
lean_inc(v___x_4101_);
lean_inc(v___x_4100_);
lean_inc_ref(v_f_4059_);
v___f_4103_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__1___boxed), 14, 9);
lean_closure_set(v___f_4103_, 0, v_f_4059_);
lean_closure_set(v___f_4103_, 1, v___x_4100_);
lean_closure_set(v___f_4103_, 2, v___x_4101_);
lean_closure_set(v___f_4103_, 3, v___x_4074_);
lean_closure_set(v___f_4103_, 4, v_a_4060_);
lean_closure_set(v___f_4103_, 5, v___x_4102_);
lean_closure_set(v___f_4103_, 6, v_snd_4070_);
lean_closure_set(v___f_4103_, 7, v_fst_4069_);
lean_closure_set(v___f_4103_, 8, v_next_4057_);
v___y_4076_ = v___f_4103_;
goto v___jp_4075_;
}
else
{
goto v___jp_4087_;
}
}
else
{
goto v___jp_4087_;
}
v___jp_4075_:
{
lean_object* v___x_4077_; 
lean_inc(v___y_4065_);
lean_inc_ref(v___y_4064_);
lean_inc(v___y_4063_);
lean_inc_ref(v___y_4062_);
v___x_4077_ = lean_apply_5(v___y_4076_, v___y_4062_, v___y_4063_, v___y_4064_, v___y_4065_, lean_box(0));
if (lean_ptr_tag(v___x_4077_) == 0)
{
lean_object* v_a_4078_; 
v_a_4078_ = lean_ctor_get(v___x_4077_, 0);
lean_inc(v_a_4078_);
lean_dec_ref_known(v___x_4077_, 1);
if (lean_obj_tag(v_a_4078_) == 0)
{
lean_object* v_a_4079_; uint8_t v_tag_4080_; 
lean_dec(v_a_4060_);
lean_dec_ref(v_f_4059_);
lean_dec(v_next_4057_);
v_a_4079_ = lean_ctor_get(v_a_4078_, 0);
lean_inc(v_a_4079_);
lean_dec_ref_known(v_a_4078_, 1);
v_tag_4080_ = 0;
struct lean_results_1 _res = {v_a_4079_, v_tag_4080_};
return _res;
}
else
{
lean_object* v_a_4081_; lean_object* v___x_4082_; 
v_a_4081_ = lean_ctor_get(v_a_4078_, 0);
lean_inc(v_a_4081_);
lean_dec_ref_known(v_a_4078_, 1);
v___x_4082_ = lean_nat_add(v_a_4060_, v___x_4074_);
lean_dec(v_a_4060_);
v_a_4060_ = v___x_4082_;
v_b_4061_ = v_a_4081_;
goto _start;
}
}
else
{
lean_object* v_a_4085_; uint8_t v_tag_4086_; 
lean_dec(v_a_4060_);
lean_dec_ref(v_f_4059_);
lean_dec(v_next_4057_);
v_a_4085_ = lean_ctor_get(v___x_4077_, 0);
lean_inc(v_a_4085_);
lean_dec_ref_known(v___x_4077_, 1);
v_tag_4086_ = 1;
struct lean_results_1 _res = {v_a_4085_, v_tag_4086_};
return _res;
}
}
v___jp_4087_:
{
lean_object* v___x_4089_; 
if (v_isShared_4073_ == 0)
{
v___x_4089_ = v___x_4072_;
goto v_reusejp_4088_;
}
else
{
lean_object* v_reuseFailAlloc_4092_; 
v_reuseFailAlloc_4092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4092_, 0, v_fst_4069_);
lean_ctor_set(v_reuseFailAlloc_4092_, 1, v_snd_4070_);
v___x_4089_ = v_reuseFailAlloc_4092_;
goto v_reusejp_4088_;
}
v_reusejp_4088_:
{
lean_object* v___x_4090_; lean_object* v___f_4091_; 
v___x_4090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4090_, 0, v___x_4089_);
v___f_4091_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_4091_, 0, v___x_4090_);
v___y_4076_ = v___f_4091_;
goto v___jp_4075_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg___boxed(lean_object* v_upperBound_4105_, lean_object* v_next_4106_, lean_object* v_a_4107_, lean_object* v_f_4108_, lean_object* v_a_4109_, lean_object* v_b_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_){
_start:
{
lean_object* v_res_4116_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg(v_upperBound_4105_, v_next_4106_, v_a_4107_, v_f_4108_, v_a_4109_, v_b_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_);
v_res_4116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4116_, 0, _res.v0);
}
lean_dec(v___y_4114_);
lean_dec_ref(v___y_4113_);
lean_dec(v___y_4112_);
lean_dec_ref(v___y_4111_);
lean_dec_ref(v_a_4107_);
lean_dec(v_upperBound_4105_);
return v_res_4116_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___redArg(lean_object* v_upperBound_4117_, lean_object* v___x_4118_, lean_object* v_a_4119_, lean_object* v_f_4120_, lean_object* v_a_4121_, lean_object* v_b_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_){
_start:
{
uint8_t v___x_4128_; 
v___x_4128_ = lean_nat_dec_lt(v_a_4121_, v_upperBound_4117_);
if (v___x_4128_ == 0)
{
uint8_t v_tag_4129_; 
lean_dec(v_a_4121_);
lean_dec_ref(v_f_4120_);
v_tag_4129_ = 0;
struct lean_results_1 _res = {v_b_4122_, v_tag_4129_};
return _res;
}
else
{
lean_object* v_fst_4130_; lean_object* v_snd_4131_; lean_object* v___x_4133_; uint8_t v_isShared_4134_; uint8_t v_isSharedCheck_4153_; 
v_fst_4130_ = lean_ctor_get(v_b_4122_, 0);
v_snd_4131_ = lean_ctor_get(v_b_4122_, 1);
v_isSharedCheck_4153_ = !lean_is_exclusive(v_b_4122_);
if (v_isSharedCheck_4153_ == 0)
{
v___x_4133_ = v_b_4122_;
v_isShared_4134_ = v_isSharedCheck_4153_;
goto v_resetjp_4132_;
}
else
{
lean_inc(v_snd_4131_);
lean_inc(v_fst_4130_);
lean_dec(v_b_4122_);
v___x_4133_ = lean_box(0);
v_isShared_4134_ = v_isSharedCheck_4153_;
goto v_resetjp_4132_;
}
v_resetjp_4132_:
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4138_; 
v___x_4135_ = lean_unsigned_to_nat(1u);
v___x_4136_ = lean_nat_add(v_a_4121_, v___x_4135_);
if (v_isShared_4134_ == 0)
{
v___x_4138_ = v___x_4133_;
goto v_reusejp_4137_;
}
else
{
lean_object* v_reuseFailAlloc_4152_; 
v_reuseFailAlloc_4152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4152_, 0, v_fst_4130_);
lean_ctor_set(v_reuseFailAlloc_4152_, 1, v_snd_4131_);
v___x_4138_ = v_reuseFailAlloc_4152_;
goto v_reusejp_4137_;
}
v_reusejp_4137_:
{
lean_object* v___y_4139_; uint8_t v___y_4140_; 
lean_inc(v___x_4136_);
lean_inc_ref(v_f_4120_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg(v___x_4118_, v_a_4121_, v_a_4119_, v_f_4120_, v___x_4136_, v___x_4138_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_);
v___y_4139_ = _res.v0;
v___y_4140_ = _res.v1;
}
if (v___y_4140_ == 0)
{
lean_object* v_fst_4141_; lean_object* v_snd_4142_; lean_object* v___x_4144_; uint8_t v_isShared_4145_; uint8_t v_isSharedCheck_4151_; 
v_fst_4141_ = lean_ctor_get(v___y_4139_, 0);
v_snd_4142_ = lean_ctor_get(v___y_4139_, 1);
v_isSharedCheck_4151_ = !lean_is_exclusive(v___y_4139_);
if (v_isSharedCheck_4151_ == 0)
{
v___x_4144_ = v___y_4139_;
v_isShared_4145_ = v_isSharedCheck_4151_;
goto v_resetjp_4143_;
}
else
{
lean_inc(v_snd_4142_);
lean_inc(v_fst_4141_);
lean_dec(v___y_4139_);
v___x_4144_ = lean_box(0);
v_isShared_4145_ = v_isSharedCheck_4151_;
goto v_resetjp_4143_;
}
v_resetjp_4143_:
{
lean_object* v___x_4147_; 
if (v_isShared_4145_ == 0)
{
v___x_4147_ = v___x_4144_;
goto v_reusejp_4146_;
}
else
{
lean_object* v_reuseFailAlloc_4150_; 
v_reuseFailAlloc_4150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4150_, 0, v_fst_4141_);
lean_ctor_set(v_reuseFailAlloc_4150_, 1, v_snd_4142_);
v___x_4147_ = v_reuseFailAlloc_4150_;
goto v_reusejp_4146_;
}
v_reusejp_4146_:
{
v_a_4121_ = v___x_4136_;
v_b_4122_ = v___x_4147_;
goto _start;
}
}
}
else
{
lean_dec(v___x_4136_);
lean_dec_ref(v_f_4120_);
struct lean_results_1 _res = {v___y_4139_, v___y_4140_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___redArg___boxed(lean_object* v_upperBound_4154_, lean_object* v___x_4155_, lean_object* v_a_4156_, lean_object* v_f_4157_, lean_object* v_a_4158_, lean_object* v_b_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_){
_start:
{
lean_object* v_res_4165_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___redArg(v_upperBound_4154_, v___x_4155_, v_a_4156_, v_f_4157_, v_a_4158_, v_b_4159_, v___y_4160_, v___y_4161_, v___y_4162_, v___y_4163_);
v_res_4165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4165_, 0, _res.v0);
}
lean_dec(v___y_4163_);
lean_dec_ref(v___y_4162_);
lean_dec(v___y_4161_);
lean_dec_ref(v___y_4160_);
lean_dec_ref(v_a_4156_);
lean_dec(v___x_4155_);
lean_dec(v_upperBound_4154_);
return v_res_4165_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___lam__0(lean_object* v___x_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_, lean_object* v___y_4170_){
_start:
{
uint8_t v_tag_4172_; 
v_tag_4172_ = 0;
struct lean_results_1 _res = {v___x_4166_, v_tag_4172_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___lam__0___boxed(lean_object* v___x_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_){
_start:
{
lean_object* v_res_4179_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___lam__0(v___x_4173_, v___y_4174_, v___y_4175_, v___y_4176_, v___y_4177_);
v_res_4179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4179_, 0, _res.v0);
}
lean_dec(v___y_4177_);
lean_dec_ref(v___y_4176_);
lean_dec(v___y_4175_);
lean_dec_ref(v___y_4174_);
return v_res_4179_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg(lean_object* v_upperBound_4180_, lean_object* v_removed_4181_, lean_object* v_a_4182_, lean_object* v_a_4183_, lean_object* v_b_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_){
_start:
{
lean_object* v___y_4191_; uint8_t v___x_4203_; 
v___x_4203_ = lean_nat_dec_lt(v_a_4183_, v_upperBound_4180_);
if (v___x_4203_ == 0)
{
uint8_t v_tag_4204_; 
lean_dec(v_a_4183_);
v_tag_4204_ = 0;
struct lean_results_1 _res = {v_b_4184_, v_tag_4204_};
return _res;
}
else
{
uint8_t v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; uint8_t v___x_4208_; 
v___x_4205_ = 0;
v___x_4206_ = lean_box(v___x_4205_);
v___x_4207_ = lean_array_get(v___x_4206_, v_removed_4181_, v_a_4183_);
lean_dec(v___x_4206_);
v___x_4208_ = lean_unbox(v___x_4207_);
lean_dec(v___x_4207_);
if (v___x_4208_ == 0)
{
lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___f_4212_; 
v___x_4209_ = lean_array_fget_borrowed(v_a_4182_, v_a_4183_);
lean_inc(v___x_4209_);
v___x_4210_ = lean_array_push(v_b_4184_, v___x_4209_);
v___x_4211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4211_, 0, v___x_4210_);
v___f_4212_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_4212_, 0, v___x_4211_);
v___y_4191_ = v___f_4212_;
goto v___jp_4190_;
}
else
{
lean_object* v___x_4213_; lean_object* v___f_4214_; 
v___x_4213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4213_, 0, v_b_4184_);
v___f_4214_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_4214_, 0, v___x_4213_);
v___y_4191_ = v___f_4214_;
goto v___jp_4190_;
}
}
v___jp_4190_:
{
lean_object* v___x_4192_; 
lean_inc(v___y_4188_);
lean_inc_ref(v___y_4187_);
lean_inc(v___y_4186_);
lean_inc_ref(v___y_4185_);
v___x_4192_ = lean_apply_5(v___y_4191_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, lean_box(0));
if (lean_ptr_tag(v___x_4192_) == 0)
{
lean_object* v_a_4193_; 
v_a_4193_ = lean_ctor_get(v___x_4192_, 0);
lean_inc(v_a_4193_);
lean_dec_ref_known(v___x_4192_, 1);
if (lean_obj_tag(v_a_4193_) == 0)
{
lean_object* v_a_4194_; uint8_t v_tag_4195_; 
lean_dec(v_a_4183_);
v_a_4194_ = lean_ctor_get(v_a_4193_, 0);
lean_inc(v_a_4194_);
lean_dec_ref_known(v_a_4193_, 1);
v_tag_4195_ = 0;
struct lean_results_1 _res = {v_a_4194_, v_tag_4195_};
return _res;
}
else
{
lean_object* v_a_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; 
v_a_4196_ = lean_ctor_get(v_a_4193_, 0);
lean_inc(v_a_4196_);
lean_dec_ref_known(v_a_4193_, 1);
v___x_4197_ = lean_unsigned_to_nat(1u);
v___x_4198_ = lean_nat_add(v_a_4183_, v___x_4197_);
lean_dec(v_a_4183_);
v_a_4183_ = v___x_4198_;
v_b_4184_ = v_a_4196_;
goto _start;
}
}
else
{
lean_object* v_a_4201_; uint8_t v_tag_4202_; 
lean_dec(v_a_4183_);
v_a_4201_ = lean_ctor_get(v___x_4192_, 0);
lean_inc(v_a_4201_);
lean_dec_ref_known(v___x_4192_, 1);
v_tag_4202_ = 1;
struct lean_results_1 _res = {v_a_4201_, v_tag_4202_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg___boxed(lean_object* v_upperBound_4215_, lean_object* v_removed_4216_, lean_object* v_a_4217_, lean_object* v_a_4218_, lean_object* v_b_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_, lean_object* v___y_4223_, lean_object* v___y_4224_){
_start:
{
lean_object* v_res_4225_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg(v_upperBound_4215_, v_removed_4216_, v_a_4217_, v_a_4218_, v_b_4219_, v___y_4220_, v___y_4221_, v___y_4222_, v___y_4223_);
v_res_4225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4225_, 0, _res.v0);
}
lean_dec(v___y_4223_);
lean_dec_ref(v___y_4222_);
lean_dec(v___y_4221_);
lean_dec_ref(v___y_4220_);
lean_dec_ref(v_a_4217_);
lean_dec_ref(v_removed_4216_);
lean_dec(v_upperBound_4215_);
return v_res_4225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___redArg(lean_object* v_a_4226_, lean_object* v_f_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_){
_start:
{
lean_object* v___x_4233_; uint8_t v___x_4234_; lean_object* v___x_4235_; lean_object* v_removed_4236_; lean_object* v_numRemoved_4237_; lean_object* v___x_4238_; lean_object* v___y_4239_; uint8_t v___y_4240_; 
v___x_4233_ = lean_array_get_size(v_a_4226_);
v___x_4234_ = 0;
v___x_4235_ = lean_box(v___x_4234_);
v_removed_4236_ = lean_mk_array(v___x_4233_, v___x_4235_);
v_numRemoved_4237_ = lean_unsigned_to_nat(0u);
v___x_4238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4238_, 0, v_removed_4236_);
lean_ctor_set(v___x_4238_, 1, v_numRemoved_4237_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___redArg(v___x_4233_, v___x_4233_, v_a_4226_, v_f_4227_, v_numRemoved_4237_, v___x_4238_, v___y_4228_, v___y_4229_, v___y_4230_, v___y_4231_);
v___y_4239_ = _res.v0;
v___y_4240_ = _res.v1;
}
if (v___y_4240_ == 0)
{
lean_object* v_fst_4241_; lean_object* v_snd_4242_; lean_object* v_a_x27_4243_; lean_object* v___y_4244_; uint8_t v___y_4245_; 
v_fst_4241_ = lean_ctor_get(v___y_4239_, 0);
lean_inc(v_fst_4241_);
v_snd_4242_ = lean_ctor_get(v___y_4239_, 1);
lean_inc(v_snd_4242_);
lean_dec(v___y_4239_);
v_a_x27_4243_ = lean_mk_empty_array_with_capacity(v_snd_4242_);
lean_dec(v_snd_4242_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg(v___x_4233_, v_fst_4241_, v_a_4226_, v_numRemoved_4237_, v_a_x27_4243_, v___y_4228_, v___y_4229_, v___y_4230_, v___y_4231_);
v___y_4244_ = _res.v0;
v___y_4245_ = _res.v1;
}
lean_dec(v_fst_4241_);
struct lean_results_1 _res = {v___y_4244_, v___y_4245_};
return _res;
}
else
{
uint8_t v_tag_4246_; 
v_tag_4246_ = 1;
struct lean_results_1 _res = {v___y_4239_, v_tag_4246_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___redArg___boxed(lean_object* v_a_4247_, lean_object* v_f_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_){
_start:
{
lean_object* v_res_4254_; 
{
struct lean_results_1 _res = l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___redArg(v_a_4247_, v_f_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_);
v_res_4254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4254_, 0, _res.v0);
}
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v___y_4250_);
lean_dec_ref(v___y_4249_);
lean_dec_ref(v_a_4247_);
return v_res_4254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_assignSubsumed(lean_object* v_mvars_4256_, lean_object* v_a_4257_, lean_object* v_a_4258_, lean_object* v_a_4259_, lean_object* v_a_4260_){
_start:
{
lean_object* v___f_4262_; 
v___f_4262_ = ((lean_object*)(l_Lean_Elab_WF_assignSubsumed___closed__0));
return l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___redArg(v_mvars_4256_, v___f_4262_, v_a_4257_, v_a_4258_, v_a_4259_, v_a_4260_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_assignSubsumed___boxed(lean_object* v_mvars_4265_, lean_object* v_a_4266_, lean_object* v_a_4267_, lean_object* v_a_4268_, lean_object* v_a_4269_, lean_object* v_a_4270_){
_start:
{
lean_object* v_res_4271_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_assignSubsumed(v_mvars_4265_, v_a_4266_, v_a_4267_, v_a_4268_, v_a_4269_);
v_res_4271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4271_, 0, _res.v0);
}
lean_dec(v_a_4269_);
lean_dec_ref(v_a_4268_);
lean_dec(v_a_4267_);
lean_dec_ref(v_a_4266_);
lean_dec_ref(v_mvars_4265_);
return v_res_4271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0(lean_object* v_mvarId_4272_, lean_object* v_val_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___redArg(v_mvarId_4272_, v_val_4273_, v___y_4275_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0___boxed(lean_object* v_mvarId_4281_, lean_object* v_val_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_){
_start:
{
lean_object* v_res_4288_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0(v_mvarId_4281_, v_val_4282_, v___y_4283_, v___y_4284_, v___y_4285_, v___y_4286_);
v_res_4288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4288_, 0, _res.v0);
}
lean_dec(v___y_4286_);
lean_dec_ref(v___y_4285_);
lean_dec(v___y_4284_);
lean_dec_ref(v___y_4283_);
return v_res_4288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1(lean_object* v_00_u03b1_4289_, lean_object* v_a_4290_, lean_object* v_f_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_){
_start:
{
return l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___redArg(v_a_4290_, v_f_4291_, v___y_4292_, v___y_4293_, v___y_4294_, v___y_4295_);
}
}
LEAN_EXPORT lean_object* l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1___boxed(lean_object* v_00_u03b1_4299_, lean_object* v_a_4300_, lean_object* v_f_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_){
_start:
{
lean_object* v_res_4307_; 
{
struct lean_results_1 _res = l_Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1(v_00_u03b1_4299_, v_a_4300_, v_f_4301_, v___y_4302_, v___y_4303_, v___y_4304_, v___y_4305_);
v_res_4307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4307_, 0, _res.v0);
}
lean_dec(v___y_4305_);
lean_dec_ref(v___y_4304_);
lean_dec(v___y_4303_);
lean_dec_ref(v___y_4302_);
lean_dec_ref(v_a_4300_);
return v_res_4307_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0(lean_object* v_00_u03b2_4308_, lean_object* v_x_4309_, lean_object* v_x_4310_, lean_object* v_x_4311_){
_start:
{
lean_object* v___x_4312_; 
v___x_4312_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0___redArg(v_x_4309_, v_x_4310_, v_x_4311_);
return v___x_4312_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2(lean_object* v_upperBound_4313_, lean_object* v_next_4314_, lean_object* v_00_u03b1_4315_, lean_object* v_a_4316_, lean_object* v_f_4317_, lean_object* v_inst_4318_, lean_object* v_R_4319_, lean_object* v_a_4320_, lean_object* v_b_4321_, lean_object* v_c_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___redArg(v_upperBound_4313_, v_next_4314_, v_a_4316_, v_f_4317_, v_a_4320_, v_b_4321_, v___y_4323_, v___y_4324_, v___y_4325_, v___y_4326_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2___boxed(lean_object* v_upperBound_4330_, lean_object* v_next_4331_, lean_object* v_00_u03b1_4332_, lean_object* v_a_4333_, lean_object* v_f_4334_, lean_object* v_inst_4335_, lean_object* v_R_4336_, lean_object* v_a_4337_, lean_object* v_b_4338_, lean_object* v_c_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_){
_start:
{
lean_object* v_res_4345_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__2(v_upperBound_4330_, v_next_4331_, v_00_u03b1_4332_, v_a_4333_, v_f_4334_, v_inst_4335_, v_R_4336_, v_a_4337_, v_b_4338_, v_c_4339_, v___y_4340_, v___y_4341_, v___y_4342_, v___y_4343_);
v_res_4345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4345_, 0, _res.v0);
}
lean_dec(v___y_4343_);
lean_dec_ref(v___y_4342_);
lean_dec(v___y_4341_);
lean_dec_ref(v___y_4340_);
lean_dec_ref(v_a_4333_);
lean_dec(v_upperBound_4330_);
return v_res_4345_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3(lean_object* v_00_u03b1_4346_, lean_object* v_upperBound_4347_, lean_object* v_removed_4348_, lean_object* v_a_4349_, lean_object* v_inst_4350_, lean_object* v_R_4351_, lean_object* v_a_4352_, lean_object* v_b_4353_, lean_object* v_c_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___redArg(v_upperBound_4347_, v_removed_4348_, v_a_4349_, v_a_4352_, v_b_4353_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3___boxed(lean_object* v_00_u03b1_4362_, lean_object* v_upperBound_4363_, lean_object* v_removed_4364_, lean_object* v_a_4365_, lean_object* v_inst_4366_, lean_object* v_R_4367_, lean_object* v_a_4368_, lean_object* v_b_4369_, lean_object* v_c_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_){
_start:
{
lean_object* v_res_4376_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__3(v_00_u03b1_4362_, v_upperBound_4363_, v_removed_4364_, v_a_4365_, v_inst_4366_, v_R_4367_, v_a_4368_, v_b_4369_, v_c_4370_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_);
v_res_4376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4376_, 0, _res.v0);
}
lean_dec(v___y_4374_);
lean_dec_ref(v___y_4373_);
lean_dec(v___y_4372_);
lean_dec_ref(v___y_4371_);
lean_dec_ref(v_a_4365_);
lean_dec_ref(v_removed_4364_);
lean_dec(v_upperBound_4363_);
return v_res_4376_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4(lean_object* v_upperBound_4377_, lean_object* v___x_4378_, lean_object* v_00_u03b1_4379_, lean_object* v_a_4380_, lean_object* v_f_4381_, lean_object* v_inst_4382_, lean_object* v_R_4383_, lean_object* v_a_4384_, lean_object* v_b_4385_, lean_object* v_c_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___redArg(v_upperBound_4377_, v___x_4378_, v_a_4380_, v_f_4381_, v_a_4384_, v_b_4385_, v___y_4387_, v___y_4388_, v___y_4389_, v___y_4390_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4___boxed(lean_object* v_upperBound_4394_, lean_object* v___x_4395_, lean_object* v_00_u03b1_4396_, lean_object* v_a_4397_, lean_object* v_f_4398_, lean_object* v_inst_4399_, lean_object* v_R_4400_, lean_object* v_a_4401_, lean_object* v_b_4402_, lean_object* v_c_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_){
_start:
{
lean_object* v_res_4409_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Array_filterPairsM___at___00Lean_Elab_WF_assignSubsumed_spec__1_spec__4(v_upperBound_4394_, v___x_4395_, v_00_u03b1_4396_, v_a_4397_, v_f_4398_, v_inst_4399_, v_R_4400_, v_a_4401_, v_b_4402_, v_c_4403_, v___y_4404_, v___y_4405_, v___y_4406_, v___y_4407_);
v_res_4409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4409_, 0, _res.v0);
}
lean_dec(v___y_4407_);
lean_dec_ref(v___y_4406_);
lean_dec(v___y_4405_);
lean_dec_ref(v___y_4404_);
lean_dec_ref(v_a_4397_);
lean_dec(v___x_4395_);
lean_dec(v_upperBound_4394_);
return v_res_4409_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_4410_, lean_object* v_x_4411_, size_t v_x_4412_, size_t v_x_4413_, lean_object* v_x_4414_, lean_object* v_x_4415_){
_start:
{
lean_object* v___x_4416_; 
v___x_4416_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___redArg(v_x_4411_, v_x_4412_, v_x_4413_, v_x_4414_, v_x_4415_);
return v___x_4416_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_4417_, lean_object* v_x_4418_, lean_object* v_x_4419_, lean_object* v_x_4420_, lean_object* v_x_4421_, lean_object* v_x_4422_){
_start:
{
size_t v_x_4123__boxed_4423_; size_t v_x_4124__boxed_4424_; lean_object* v_res_4425_; 
v_x_4123__boxed_4423_ = lean_unbox_usize(v_x_4419_);
lean_dec(v_x_4419_);
v_x_4124__boxed_4424_ = lean_unbox_usize(v_x_4420_);
lean_dec(v_x_4420_);
v_res_4425_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1(v_00_u03b2_4417_, v_x_4418_, v_x_4123__boxed_4423_, v_x_4124__boxed_4424_, v_x_4421_, v_x_4422_);
return v_res_4425_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_4426_, lean_object* v_n_4427_, lean_object* v_k_4428_, lean_object* v_v_4429_){
_start:
{
lean_object* v___x_4430_; 
v___x_4430_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3___redArg(v_n_4427_, v_k_4428_, v_v_4429_);
return v___x_4430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_4431_, size_t v_depth_4432_, lean_object* v_keys_4433_, lean_object* v_vals_4434_, lean_object* v_heq_4435_, lean_object* v_i_4436_, lean_object* v_entries_4437_){
_start:
{
lean_object* v___x_4438_; 
v___x_4438_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___redArg(v_depth_4432_, v_keys_4433_, v_vals_4434_, v_i_4436_, v_entries_4437_);
return v___x_4438_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_4439_, lean_object* v_depth_4440_, lean_object* v_keys_4441_, lean_object* v_vals_4442_, lean_object* v_heq_4443_, lean_object* v_i_4444_, lean_object* v_entries_4445_){
_start:
{
size_t v_depth_boxed_4446_; lean_object* v_res_4447_; 
v_depth_boxed_4446_ = lean_unbox_usize(v_depth_4440_);
lean_dec(v_depth_4440_);
v_res_4447_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_4439_, v_depth_boxed_4446_, v_keys_4441_, v_vals_4442_, v_heq_4443_, v_i_4444_, v_entries_4445_);
lean_dec_ref(v_vals_4442_);
lean_dec_ref(v_keys_4441_);
return v_res_4447_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3_spec__7(lean_object* v_00_u03b2_4448_, lean_object* v_x_4449_, lean_object* v_x_4450_, lean_object* v_x_4451_, lean_object* v_x_4452_){
_start:
{
lean_object* v___x_4453_; 
v___x_4453_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0_spec__1_spec__3_spec__7___redArg(v_x_4449_, v_x_4450_, v_x_4451_, v_x_4452_);
return v___x_4453_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__1(void){
_start:
{
lean_object* v___x_4455_; lean_object* v___x_4456_; 
v___x_4455_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__0));
v___x_4456_ = l_Lean_stringToMessageData(v___x_4455_);
return v___x_4456_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__3(void){
_start:
{
lean_object* v___x_4458_; lean_object* v___x_4459_; 
v___x_4458_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__2));
v___x_4459_ = l_Lean_stringToMessageData(v___x_4458_);
return v___x_4459_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0(lean_object* v_argsPacker_4460_, lean_object* v_as_4461_, size_t v_sz_4462_, size_t v_i_4463_, lean_object* v_b_4464_, lean_object* v___y_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_){
_start:
{
lean_object* v_a_4471_; uint8_t v___x_4476_; 
v___x_4476_ = lean_usize_dec_lt(v_i_4463_, v_sz_4462_);
if (v___x_4476_ == 0)
{
uint8_t v_tag_4477_; 
v_tag_4477_ = 0;
struct lean_results_1 _res = {v_b_4464_, v_tag_4477_};
return _res;
}
else
{
lean_object* v_a_4478_; lean_object* v___y_4479_; uint8_t v___y_4480_; 
v_a_4478_ = lean_array_uget_borrowed(v_as_4461_, v_i_4463_);
lean_inc(v_a_4478_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_4478_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_);
v___y_4479_ = _res.v0;
v___y_4480_ = _res.v1;
}
if (v___y_4480_ == 0)
{
lean_object* v___y_4482_; lean_object* v___y_4483_; lean_object* v___y_4484_; lean_object* v___y_4485_; 
if (lean_obj_tag(v___y_4479_) == 10)
{
lean_object* v_expr_4492_; 
v_expr_4492_ = lean_ctor_get(v___y_4479_, 1);
if (lean_ptr_tag(v_expr_4492_) == 5)
{
lean_object* v_arg_4493_; lean_object* v___x_4494_; 
lean_inc_ref(v_expr_4492_);
lean_dec_ref_known(v___y_4479_, 2);
v_arg_4493_ = lean_ctor_get(v_expr_4492_, 1);
lean_inc_ref_n(v_arg_4493_, 2);
lean_dec_ref_known(v_expr_4492_, 2);
v___x_4494_ = l_Lean_Meta_ArgsPacker_unpack(v_argsPacker_4460_, v_arg_4493_);
if (lean_obj_tag(v___x_4494_) == 1)
{
lean_object* v_val_4495_; lean_object* v_fst_4496_; lean_object* v___x_4497_; uint8_t v___x_4498_; 
lean_dec_ref(v_arg_4493_);
v_val_4495_ = lean_ctor_get(v___x_4494_, 0);
lean_inc(v_val_4495_);
lean_dec_ref_known(v___x_4494_, 1);
v_fst_4496_ = lean_ctor_get(v_val_4495_, 0);
lean_inc(v_fst_4496_);
lean_dec(v_val_4495_);
v___x_4497_ = lean_array_get_size(v_b_4464_);
v___x_4498_ = lean_nat_dec_lt(v_fst_4496_, v___x_4497_);
if (v___x_4498_ == 0)
{
lean_dec(v_fst_4496_);
v_a_4471_ = v_b_4464_;
goto v___jp_4470_;
}
else
{
lean_object* v_xs_4499_; lean_object* v_v_4500_; lean_object* v___x_4501_; lean_object* v_xs_x27_4502_; lean_object* v___x_4503_; lean_object* v___x_4504_; 
v_xs_4499_ = lean_ensure_exclusive_array(v_b_4464_);
v_v_4500_ = lean_array_fget_borrowed(v_xs_4499_, v_fst_4496_);
v___x_4501_ = lean_box(0);
v_xs_x27_4502_ = lean_array_fset_exclusive_no_dec(v_xs_4499_, v_fst_4496_, v___x_4501_);
lean_inc(v_a_4478_);
v___x_4503_ = lean_array_push(v_v_4500_, v_a_4478_);
v___x_4504_ = lean_array_fset(v_xs_x27_4502_, v_fst_4496_, v___x_4503_);
lean_dec(v_fst_4496_);
v_a_4471_ = v___x_4504_;
goto v___jp_4470_;
}
}
else
{
lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___y_4508_; uint8_t v___y_4509_; 
lean_dec(v___x_4494_);
v___x_4505_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__3);
v___x_4506_ = l_Lean_indentExpr(v_arg_4493_);
v___x_4507_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4507_, 0, v___x_4505_);
lean_ctor_set(v___x_4507_, 1, v___x_4506_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg(v___x_4507_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_);
v___y_4508_ = _res.v0;
v___y_4509_ = _res.v1;
}
if (v___y_4509_ == 0)
{
lean_dec(v___y_4508_);
v_a_4471_ = v_b_4464_;
goto v___jp_4470_;
}
else
{
uint8_t v_tag_4510_; 
lean_dec_ref(v_b_4464_);
v_tag_4510_ = 1;
struct lean_results_1 _res = {v___y_4508_, v_tag_4510_};
return _res;
}
}
}
else
{
v___y_4482_ = v___y_4465_;
v___y_4483_ = v___y_4466_;
v___y_4484_ = v___y_4467_;
v___y_4485_ = v___y_4468_;
goto v___jp_4481_;
}
}
else
{
v___y_4482_ = v___y_4465_;
v___y_4483_ = v___y_4466_;
v___y_4484_ = v___y_4467_;
v___y_4485_ = v___y_4468_;
goto v___jp_4481_;
}
v___jp_4481_:
{
lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___y_4489_; uint8_t v___y_4490_; 
v___x_4486_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___closed__1);
v___x_4487_ = l_Lean_indentExpr(v___y_4479_);
v___x_4488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4488_, 0, v___x_4486_);
lean_ctor_set(v___x_4488_, 1, v___x_4487_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1___redArg(v___x_4488_, v___y_4482_, v___y_4483_, v___y_4484_, v___y_4485_);
v___y_4489_ = _res.v0;
v___y_4490_ = _res.v1;
}
if (v___y_4490_ == 0)
{
lean_dec(v___y_4489_);
v_a_4471_ = v_b_4464_;
goto v___jp_4470_;
}
else
{
uint8_t v_tag_4491_; 
lean_dec_ref(v_b_4464_);
v_tag_4491_ = 1;
struct lean_results_1 _res = {v___y_4489_, v_tag_4491_};
return _res;
}
}
}
else
{
uint8_t v_tag_4511_; 
lean_dec_ref(v_b_4464_);
v_tag_4511_ = 1;
struct lean_results_1 _res = {v___y_4479_, v_tag_4511_};
return _res;
}
}
v___jp_4470_:
{
size_t v___x_4472_; size_t v___x_4473_; 
v___x_4472_ = ((size_t)1ULL);
v___x_4473_ = lean_usize_add(v_i_4463_, v___x_4472_);
v_i_4463_ = v___x_4473_;
v_b_4464_ = v_a_4471_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0___boxed(lean_object* v_argsPacker_4512_, lean_object* v_as_4513_, lean_object* v_sz_4514_, lean_object* v_i_4515_, lean_object* v_b_4516_, lean_object* v___y_4517_, lean_object* v___y_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_){
_start:
{
size_t v_sz_boxed_4522_; size_t v_i_boxed_4523_; lean_object* v_res_4524_; 
v_sz_boxed_4522_ = lean_unbox_usize(v_sz_4514_);
lean_dec(v_sz_4514_);
v_i_boxed_4523_ = lean_unbox_usize(v_i_4515_);
lean_dec(v_i_4515_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0(v_argsPacker_4512_, v_as_4513_, v_sz_boxed_4522_, v_i_boxed_4523_, v_b_4516_, v___y_4517_, v___y_4518_, v___y_4519_, v___y_4520_);
v_res_4524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4524_, 0, _res.v0);
}
lean_dec(v___y_4520_);
lean_dec_ref(v___y_4519_);
lean_dec(v___y_4518_);
lean_dec_ref(v___y_4517_);
lean_dec_ref(v_as_4513_);
lean_dec_ref(v_argsPacker_4512_);
return v_res_4524_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_groupGoalsByFunction(lean_object* v_argsPacker_4525_, lean_object* v_numFuncs_4526_, lean_object* v_goals_4527_, lean_object* v_a_4528_, lean_object* v_a_4529_, lean_object* v_a_4530_, lean_object* v_a_4531_){
_start:
{
lean_object* v___x_4533_; lean_object* v_r_4534_; size_t v_sz_4535_; size_t v___x_4536_; 
v___x_4533_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_mkDecreasingProof___redArg___closed__0));
v_r_4534_ = lean_mk_array(v_numFuncs_4526_, v___x_4533_);
v_sz_4535_ = lean_array_size(v_goals_4527_);
v___x_4536_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_groupGoalsByFunction_spec__0(v_argsPacker_4525_, v_goals_4527_, v_sz_4535_, v___x_4536_, v_r_4534_, v_a_4528_, v_a_4529_, v_a_4530_, v_a_4531_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_groupGoalsByFunction___boxed(lean_object* v_argsPacker_4539_, lean_object* v_numFuncs_4540_, lean_object* v_goals_4541_, lean_object* v_a_4542_, lean_object* v_a_4543_, lean_object* v_a_4544_, lean_object* v_a_4545_, lean_object* v_a_4546_){
_start:
{
lean_object* v_res_4547_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_groupGoalsByFunction(v_argsPacker_4539_, v_numFuncs_4540_, v_goals_4541_, v_a_4542_, v_a_4543_, v_a_4544_, v_a_4545_);
v_res_4547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4547_, 0, _res.v0);
}
lean_dec(v_a_4545_);
lean_dec_ref(v_a_4544_);
lean_dec(v_a_4543_);
lean_dec_ref(v_a_4542_);
lean_dec_ref(v_goals_4541_);
lean_dec_ref(v_argsPacker_4539_);
return v_res_4547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg___lam__0(lean_object* v_x_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_){
_start:
{
lean_object* v___x_4556_; 
lean_inc(v___y_4550_);
lean_inc_ref(v___y_4549_);
v___x_4556_ = lean_apply_7(v_x_4548_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4556_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4556_);
lean_dec_ref(v___x_4556_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg___lam__0___boxed(lean_object* v_x_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_, lean_object* v___y_4561_, lean_object* v___y_4562_, lean_object* v___y_4563_, lean_object* v___y_4564_){
_start:
{
lean_object* v_res_4565_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg___lam__0(v_x_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_, v___y_4562_, v___y_4563_);
v_res_4565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4565_, 0, _res.v0);
}
lean_dec(v___y_4559_);
lean_dec_ref(v___y_4558_);
return v_res_4565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg(lean_object* v_mvarId_4566_, lean_object* v_x_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_){
_start:
{
lean_object* v___f_4575_; lean_object* v___y_4576_; uint8_t v___y_4577_; 
lean_inc(v___y_4569_);
lean_inc_ref(v___y_4568_);
v___f_4575_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4575_, 0, v_x_4567_);
lean_closure_set(v___f_4575_, 1, v___y_4568_);
lean_closure_set(v___f_4575_, 2, v___y_4569_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4566_, v___f_4575_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_);
v___y_4576_ = _res.v0;
v___y_4577_ = _res.v1;
}
if (v___y_4577_ == 0)
{
struct lean_results_1 _res = {v___y_4576_, v___y_4577_};
return _res;
}
else
{
uint8_t v_tag_4578_; 
v_tag_4578_ = 1;
struct lean_results_1 _res = {v___y_4576_, v_tag_4578_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg___boxed(lean_object* v_mvarId_4579_, lean_object* v_x_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
lean_object* v_res_4588_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg(v_mvarId_4579_, v_x_4580_, v___y_4581_, v___y_4582_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_);
v_res_4588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4588_, 0, _res.v0);
}
lean_dec(v___y_4586_);
lean_dec_ref(v___y_4585_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
lean_dec(v___y_4582_);
lean_dec_ref(v___y_4581_);
return v_res_4588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0(lean_object* v_00_u03b1_4589_, lean_object* v_mvarId_4590_, lean_object* v_x_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_, lean_object* v___y_4597_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg(v_mvarId_4590_, v_x_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___boxed(lean_object* v_00_u03b1_4601_, lean_object* v_mvarId_4602_, lean_object* v_x_4603_, lean_object* v___y_4604_, lean_object* v___y_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_){
_start:
{
lean_object* v_res_4611_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0(v_00_u03b1_4601_, v_mvarId_4602_, v_x_4603_, v___y_4604_, v___y_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_);
v_res_4611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4611_, 0, _res.v0);
}
lean_dec(v___y_4609_);
lean_dec_ref(v___y_4608_);
lean_dec(v___y_4607_);
lean_dec_ref(v___y_4606_);
lean_dec(v___y_4605_);
lean_dec_ref(v___y_4604_);
return v_res_4611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___redArg(lean_object* v_e_4612_, lean_object* v___y_4613_){
_start:
{
uint8_t v___x_4615_; 
v___x_4615_ = l_Lean_Expr_hasMVar(v_e_4612_);
if (v___x_4615_ == 0)
{
uint8_t v_tag_4616_; 
v_tag_4616_ = 0;
struct lean_results_1 _res = {v_e_4612_, v_tag_4616_};
return _res;
}
else
{
lean_object* v___x_4617_; lean_object* v_mctx_4618_; lean_object* v___x_4619_; lean_object* v_fst_4620_; lean_object* v_snd_4621_; lean_object* v___x_4622_; lean_object* v_cache_4623_; lean_object* v_zetaDeltaFVarIds_4624_; lean_object* v_postponed_4625_; lean_object* v_diag_4626_; lean_object* v___x_4628_; uint8_t v_isShared_4629_; uint8_t v_isSharedCheck_4635_; 
v___x_4617_ = lean_st_ref_get(v___y_4613_);
v_mctx_4618_ = lean_ctor_get(v___x_4617_, 0);
lean_inc_ref(v_mctx_4618_);
lean_dec(v___x_4617_);
v___x_4619_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_4612_, v_mctx_4618_);
v_fst_4620_ = lean_ctor_get(v___x_4619_, 0);
lean_inc(v_fst_4620_);
v_snd_4621_ = lean_ctor_get(v___x_4619_, 1);
lean_inc(v_snd_4621_);
lean_dec_ref(v___x_4619_);
v___x_4622_ = lean_st_ref_take(v___y_4613_);
v_cache_4623_ = lean_ctor_get(v___x_4622_, 1);
v_zetaDeltaFVarIds_4624_ = lean_ctor_get(v___x_4622_, 2);
v_postponed_4625_ = lean_ctor_get(v___x_4622_, 3);
v_diag_4626_ = lean_ctor_get(v___x_4622_, 4);
v_isSharedCheck_4635_ = !lean_is_exclusive(v___x_4622_);
if (v_isSharedCheck_4635_ == 0)
{
lean_object* v_unused_4636_; 
v_unused_4636_ = lean_ctor_get(v___x_4622_, 0);
lean_dec(v_unused_4636_);
v___x_4628_ = v___x_4622_;
v_isShared_4629_ = v_isSharedCheck_4635_;
goto v_resetjp_4627_;
}
else
{
lean_inc(v_diag_4626_);
lean_inc(v_postponed_4625_);
lean_inc(v_zetaDeltaFVarIds_4624_);
lean_inc(v_cache_4623_);
lean_dec(v___x_4622_);
v___x_4628_ = lean_box(0);
v_isShared_4629_ = v_isSharedCheck_4635_;
goto v_resetjp_4627_;
}
v_resetjp_4627_:
{
lean_object* v___x_4631_; 
if (v_isShared_4629_ == 0)
{
lean_ctor_set(v___x_4628_, 0, v_snd_4621_);
v___x_4631_ = v___x_4628_;
goto v_reusejp_4630_;
}
else
{
lean_object* v_reuseFailAlloc_4634_; 
v_reuseFailAlloc_4634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4634_, 0, v_snd_4621_);
lean_ctor_set(v_reuseFailAlloc_4634_, 1, v_cache_4623_);
lean_ctor_set(v_reuseFailAlloc_4634_, 2, v_zetaDeltaFVarIds_4624_);
lean_ctor_set(v_reuseFailAlloc_4634_, 3, v_postponed_4625_);
lean_ctor_set(v_reuseFailAlloc_4634_, 4, v_diag_4626_);
v___x_4631_ = v_reuseFailAlloc_4634_;
goto v_reusejp_4630_;
}
v_reusejp_4630_:
{
lean_object* v___x_4632_; uint8_t v_tag_4633_; 
v___x_4632_ = lean_st_ref_put(v___y_4613_, v___x_4631_);
v_tag_4633_ = 0;
struct lean_results_1 _res = {v_fst_4620_, v_tag_4633_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___redArg___boxed(lean_object* v_e_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_){
_start:
{
lean_object* v_res_4640_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___redArg(v_e_4637_, v___y_4638_);
v_res_4640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4640_, 0, _res.v0);
}
lean_dec(v___y_4638_);
return v_res_4640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1(lean_object* v_e_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___redArg(v_e_4641_, v___y_4645_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___boxed(lean_object* v_e_4651_, lean_object* v___y_4652_, lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_){
_start:
{
lean_object* v_res_4659_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1(v_e_4651_, v___y_4652_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_);
v_res_4659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4659_, 0, _res.v0);
}
lean_dec(v___y_4657_);
lean_dec_ref(v___y_4656_);
lean_dec(v___y_4655_);
lean_dec_ref(v___y_4654_);
lean_dec(v___y_4653_);
lean_dec_ref(v___y_4652_);
return v_res_4659_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3___lam__0(lean_object* v_v_4660_, lean_object* v___y_4661_, lean_object* v___y_4662_, lean_object* v___y_4663_, lean_object* v___y_4664_, lean_object* v___y_4665_, lean_object* v___y_4666_){
_start:
{
lean_object* v___y_4668_; uint8_t v___y_4669_; 
lean_inc(v_v_4660_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_v_4660_, v___y_4663_, v___y_4664_, v___y_4665_, v___y_4666_);
v___y_4668_ = _res.v0;
v___y_4669_ = _res.v1;
}
if (v___y_4669_ == 0)
{
lean_object* v___y_4670_; uint8_t v___y_4671_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_v_4660_, v___y_4663_, v___y_4664_, v___y_4665_, v___y_4666_);
v___y_4670_ = _res.v0;
v___y_4671_ = _res.v1;
}
if (v___y_4671_ == 0)
{
lean_object* v___y_4672_; uint8_t v___y_4673_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_4668_, v___y_4670_, v___y_4663_, v___y_4664_, v___y_4665_, v___y_4666_);
v___y_4672_ = _res.v0;
v___y_4673_ = _res.v1;
}
if (v___y_4673_ == 0)
{
lean_object* v___x_4674_; uint8_t v_tag_4675_; 
v___x_4674_ = l_Lean_Expr_mvarId_x21(v___y_4672_);
lean_dec(v___y_4672_);
v_tag_4675_ = 0;
struct lean_results_1 _res = {v___x_4674_, v_tag_4675_};
return _res;
}
else
{
uint8_t v_tag_4676_; 
v_tag_4676_ = 1;
struct lean_results_1 _res = {v___y_4672_, v_tag_4676_};
return _res;
}
}
else
{
uint8_t v_tag_4677_; 
lean_dec(v___y_4668_);
v_tag_4677_ = 1;
struct lean_results_1 _res = {v___y_4670_, v_tag_4677_};
return _res;
}
}
else
{
uint8_t v_tag_4678_; 
lean_dec(v_v_4660_);
v_tag_4678_ = 1;
struct lean_results_1 _res = {v___y_4668_, v_tag_4678_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3___lam__0___boxed(lean_object* v_v_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_){
_start:
{
lean_object* v_res_4687_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3___lam__0(v_v_4679_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_, v___y_4684_, v___y_4685_);
v_res_4687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4687_, 0, _res.v0);
}
lean_dec(v___y_4685_);
lean_dec_ref(v___y_4684_);
lean_dec(v___y_4683_);
lean_dec_ref(v___y_4682_);
lean_dec(v___y_4681_);
lean_dec_ref(v___y_4680_);
return v_res_4687_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3(size_t v_sz_4688_, size_t v_i_4689_, lean_object* v_bs_4690_, lean_object* v___y_4691_, lean_object* v___y_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_){
_start:
{
uint8_t v___x_4698_; 
v___x_4698_ = lean_usize_dec_lt(v_i_4689_, v_sz_4688_);
if (v___x_4698_ == 0)
{
uint8_t v_tag_4699_; 
v_tag_4699_ = 0;
struct lean_results_1 _res = {v_bs_4690_, v_tag_4699_};
return _res;
}
else
{
lean_object* v_v_4700_; lean_object* v___f_4701_; lean_object* v___x_4702_; lean_object* v_bs_x27_4703_; lean_object* v___y_4704_; uint8_t v___y_4705_; 
v_v_4700_ = lean_array_uget(v_bs_4690_, v_i_4689_);
lean_inc(v_v_4700_);
v___f_4701_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4701_, 0, v_v_4700_);
v___x_4702_ = lean_unsigned_to_nat(0u);
v_bs_x27_4703_ = lean_array_uset(v_bs_4690_, v_i_4689_, v___x_4702_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__0___redArg(v_v_4700_, v___f_4701_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_, v___y_4696_);
v___y_4704_ = _res.v0;
v___y_4705_ = _res.v1;
}
if (v___y_4705_ == 0)
{
size_t v___x_4706_; size_t v___x_4707_; lean_object* v___x_4708_; 
v___x_4706_ = ((size_t)1ULL);
v___x_4707_ = lean_usize_add(v_i_4689_, v___x_4706_);
v___x_4708_ = lean_array_uset(v_bs_x27_4703_, v_i_4689_, v___y_4704_);
v_i_4689_ = v___x_4707_;
v_bs_4690_ = v___x_4708_;
goto _start;
}
else
{
uint8_t v_tag_4711_; 
lean_dec_ref(v_bs_x27_4703_);
v_tag_4711_ = 1;
struct lean_results_1 _res = {v___y_4704_, v_tag_4711_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3___boxed(lean_object* v_sz_4712_, lean_object* v_i_4713_, lean_object* v_bs_4714_, lean_object* v___y_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_, lean_object* v___y_4721_){
_start:
{
size_t v_sz_boxed_4722_; size_t v_i_boxed_4723_; lean_object* v_res_4724_; 
v_sz_boxed_4722_ = lean_unbox_usize(v_sz_4712_);
lean_dec(v_sz_4712_);
v_i_boxed_4723_ = lean_unbox_usize(v_i_4713_);
lean_dec(v_i_4713_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3(v_sz_boxed_4722_, v_i_boxed_4723_, v_bs_4714_, v___y_4715_, v___y_4716_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
v_res_4724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4724_, 0, _res.v0);
}
lean_dec(v___y_4720_);
lean_dec_ref(v___y_4719_);
lean_dec(v___y_4718_);
lean_dec_ref(v___y_4717_);
lean_dec(v___y_4716_);
lean_dec_ref(v___y_4715_);
return v_res_4724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___redArg(lean_object* v_mvarId_4725_, lean_object* v_val_4726_, lean_object* v___y_4727_){
_start:
{
lean_object* v___x_4729_; lean_object* v_mctx_4730_; lean_object* v_cache_4731_; lean_object* v_zetaDeltaFVarIds_4732_; lean_object* v_postponed_4733_; lean_object* v_diag_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4763_; 
v___x_4729_ = lean_st_ref_take(v___y_4727_);
v_mctx_4730_ = lean_ctor_get(v___x_4729_, 0);
v_cache_4731_ = lean_ctor_get(v___x_4729_, 1);
v_zetaDeltaFVarIds_4732_ = lean_ctor_get(v___x_4729_, 2);
v_postponed_4733_ = lean_ctor_get(v___x_4729_, 3);
v_diag_4734_ = lean_ctor_get(v___x_4729_, 4);
v_isSharedCheck_4763_ = !lean_is_exclusive(v___x_4729_);
if (v_isSharedCheck_4763_ == 0)
{
v___x_4736_ = v___x_4729_;
v_isShared_4737_ = v_isSharedCheck_4763_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_diag_4734_);
lean_inc(v_postponed_4733_);
lean_inc(v_zetaDeltaFVarIds_4732_);
lean_inc(v_cache_4731_);
lean_inc(v_mctx_4730_);
lean_dec(v___x_4729_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4763_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v_depth_4738_; lean_object* v_levelAssignDepth_4739_; lean_object* v_lmvarCounter_4740_; lean_object* v_mvarCounter_4741_; lean_object* v_lDecls_4742_; lean_object* v_decls_4743_; lean_object* v_userNames_4744_; lean_object* v_lAssignment_4745_; lean_object* v_eAssignment_4746_; lean_object* v_dAssignment_4747_; lean_object* v_instanceTypedMVars_4748_; lean_object* v___x_4750_; uint8_t v_isShared_4751_; uint8_t v_isSharedCheck_4762_; 
v_depth_4738_ = lean_ctor_get(v_mctx_4730_, 0);
v_levelAssignDepth_4739_ = lean_ctor_get(v_mctx_4730_, 1);
v_lmvarCounter_4740_ = lean_ctor_get(v_mctx_4730_, 2);
v_mvarCounter_4741_ = lean_ctor_get(v_mctx_4730_, 3);
v_lDecls_4742_ = lean_ctor_get(v_mctx_4730_, 4);
v_decls_4743_ = lean_ctor_get(v_mctx_4730_, 5);
v_userNames_4744_ = lean_ctor_get(v_mctx_4730_, 6);
v_lAssignment_4745_ = lean_ctor_get(v_mctx_4730_, 7);
v_eAssignment_4746_ = lean_ctor_get(v_mctx_4730_, 8);
v_dAssignment_4747_ = lean_ctor_get(v_mctx_4730_, 9);
v_instanceTypedMVars_4748_ = lean_ctor_get(v_mctx_4730_, 10);
v_isSharedCheck_4762_ = !lean_is_exclusive(v_mctx_4730_);
if (v_isSharedCheck_4762_ == 0)
{
v___x_4750_ = v_mctx_4730_;
v_isShared_4751_ = v_isSharedCheck_4762_;
goto v_resetjp_4749_;
}
else
{
lean_inc(v_instanceTypedMVars_4748_);
lean_inc(v_dAssignment_4747_);
lean_inc(v_eAssignment_4746_);
lean_inc(v_lAssignment_4745_);
lean_inc(v_userNames_4744_);
lean_inc(v_decls_4743_);
lean_inc(v_lDecls_4742_);
lean_inc(v_mvarCounter_4741_);
lean_inc(v_lmvarCounter_4740_);
lean_inc(v_levelAssignDepth_4739_);
lean_inc(v_depth_4738_);
lean_dec(v_mctx_4730_);
v___x_4750_ = lean_box(0);
v_isShared_4751_ = v_isSharedCheck_4762_;
goto v_resetjp_4749_;
}
v_resetjp_4749_:
{
lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4755_; 
v___x_4752_ = lean_box(0);
v___x_4753_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_WF_assignSubsumed_spec__0_spec__0___redArg(v_eAssignment_4746_, v_mvarId_4725_, v_val_4726_);
if (v_isShared_4751_ == 0)
{
lean_ctor_set(v___x_4750_, 8, v___x_4753_);
v___x_4755_ = v___x_4750_;
goto v_reusejp_4754_;
}
else
{
lean_object* v_reuseFailAlloc_4761_; 
v_reuseFailAlloc_4761_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_4761_, 0, v_depth_4738_);
lean_ctor_set(v_reuseFailAlloc_4761_, 1, v_levelAssignDepth_4739_);
lean_ctor_set(v_reuseFailAlloc_4761_, 2, v_lmvarCounter_4740_);
lean_ctor_set(v_reuseFailAlloc_4761_, 3, v_mvarCounter_4741_);
lean_ctor_set(v_reuseFailAlloc_4761_, 4, v_lDecls_4742_);
lean_ctor_set(v_reuseFailAlloc_4761_, 5, v_decls_4743_);
lean_ctor_set(v_reuseFailAlloc_4761_, 6, v_userNames_4744_);
lean_ctor_set(v_reuseFailAlloc_4761_, 7, v_lAssignment_4745_);
lean_ctor_set(v_reuseFailAlloc_4761_, 8, v___x_4753_);
lean_ctor_set(v_reuseFailAlloc_4761_, 9, v_dAssignment_4747_);
lean_ctor_set(v_reuseFailAlloc_4761_, 10, v_instanceTypedMVars_4748_);
v___x_4755_ = v_reuseFailAlloc_4761_;
goto v_reusejp_4754_;
}
v_reusejp_4754_:
{
lean_object* v___x_4757_; 
if (v_isShared_4737_ == 0)
{
lean_ctor_set(v___x_4736_, 0, v___x_4755_);
v___x_4757_ = v___x_4736_;
goto v_reusejp_4756_;
}
else
{
lean_object* v_reuseFailAlloc_4760_; 
v_reuseFailAlloc_4760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4760_, 0, v___x_4755_);
lean_ctor_set(v_reuseFailAlloc_4760_, 1, v_cache_4731_);
lean_ctor_set(v_reuseFailAlloc_4760_, 2, v_zetaDeltaFVarIds_4732_);
lean_ctor_set(v_reuseFailAlloc_4760_, 3, v_postponed_4733_);
lean_ctor_set(v_reuseFailAlloc_4760_, 4, v_diag_4734_);
v___x_4757_ = v_reuseFailAlloc_4760_;
goto v_reusejp_4756_;
}
v_reusejp_4756_:
{
lean_object* v___x_4758_; uint8_t v_tag_4759_; 
v___x_4758_ = lean_st_ref_put(v___y_4727_, v___x_4757_);
v_tag_4759_ = 0;
struct lean_results_1 _res = {v___x_4752_, v_tag_4759_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___redArg___boxed(lean_object* v_mvarId_4764_, lean_object* v_val_4765_, lean_object* v___y_4766_, lean_object* v___y_4767_){
_start:
{
lean_object* v_res_4768_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___redArg(v_mvarId_4764_, v_val_4765_, v___y_4766_);
v_res_4768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4768_, 0, _res.v0);
}
lean_dec(v___y_4766_);
return v_res_4768_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4(lean_object* v_as_4772_, size_t v_sz_4773_, size_t v_i_4774_, lean_object* v_b_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_){
_start:
{
uint8_t v___x_4783_; 
v___x_4783_ = lean_usize_dec_lt(v_i_4774_, v_sz_4773_);
if (v___x_4783_ == 0)
{
uint8_t v_tag_4784_; 
v_tag_4784_ = 0;
struct lean_results_1 _res = {v_b_4775_, v_tag_4784_};
return _res;
}
else
{
lean_object* v_array_4785_; lean_object* v_start_4786_; lean_object* v_stop_4787_; uint8_t v___x_4788_; 
v_array_4785_ = lean_ctor_get(v_b_4775_, 0);
v_start_4786_ = lean_ctor_get(v_b_4775_, 1);
v_stop_4787_ = lean_ctor_get(v_b_4775_, 2);
v___x_4788_ = lean_nat_dec_lt(v_start_4786_, v_stop_4787_);
if (v___x_4788_ == 0)
{
uint8_t v_tag_4789_; 
v_tag_4789_ = 0;
struct lean_results_1 _res = {v_b_4775_, v_tag_4789_};
return _res;
}
else
{
lean_object* v___x_4791_; uint8_t v_isShared_4792_; uint8_t v_isSharedCheck_4817_; 
lean_inc(v_stop_4787_);
lean_inc(v_start_4786_);
lean_inc_ref(v_array_4785_);
v_isSharedCheck_4817_ = !lean_is_exclusive(v_b_4775_);
if (v_isSharedCheck_4817_ == 0)
{
lean_object* v_unused_4818_; lean_object* v_unused_4819_; lean_object* v_unused_4820_; 
v_unused_4818_ = lean_ctor_get(v_b_4775_, 2);
lean_dec(v_unused_4818_);
v_unused_4819_ = lean_ctor_get(v_b_4775_, 1);
lean_dec(v_unused_4819_);
v_unused_4820_ = lean_ctor_get(v_b_4775_, 0);
lean_dec(v_unused_4820_);
v___x_4791_ = v_b_4775_;
v_isShared_4792_ = v_isSharedCheck_4817_;
goto v_resetjp_4790_;
}
else
{
lean_dec(v_b_4775_);
v___x_4791_ = lean_box(0);
v_isShared_4792_ = v_isSharedCheck_4817_;
goto v_resetjp_4790_;
}
v_resetjp_4790_:
{
lean_object* v_a_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; lean_object* v___x_4798_; 
v_a_4793_ = lean_array_uget_borrowed(v_as_4772_, v_i_4774_);
v___x_4794_ = lean_array_fget(v_array_4785_, v_start_4786_);
v___x_4795_ = lean_unsigned_to_nat(1u);
v___x_4796_ = lean_nat_add(v_start_4786_, v___x_4795_);
lean_dec(v_start_4786_);
if (v_isShared_4792_ == 0)
{
lean_ctor_set(v___x_4791_, 1, v___x_4796_);
v___x_4798_ = v___x_4791_;
goto v_reusejp_4797_;
}
else
{
lean_object* v_reuseFailAlloc_4816_; 
v_reuseFailAlloc_4816_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4816_, 0, v_array_4785_);
lean_ctor_set(v_reuseFailAlloc_4816_, 1, v___x_4796_);
lean_ctor_set(v_reuseFailAlloc_4816_, 2, v_stop_4787_);
v___x_4798_ = v_reuseFailAlloc_4816_;
goto v_reusejp_4797_;
}
v_reusejp_4797_:
{
lean_object* v___x_4799_; lean_object* v___y_4800_; uint8_t v___y_4801_; 
v___x_4799_ = l_Lean_Expr_mvar___override(v___x_4794_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__1___redArg(v___x_4799_, v___y_4779_);
v___y_4800_ = _res.v0;
v___y_4801_ = _res.v1;
}
if (v___y_4801_ == 0)
{
lean_object* v___y_4803_; lean_object* v___x_4811_; lean_object* v___x_4812_; uint8_t v___x_4813_; 
v___x_4811_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___closed__1));
v___x_4812_ = lean_unsigned_to_nat(2u);
v___x_4813_ = l_Lean_Expr_isAppOfArity(v___y_4800_, v___x_4811_, v___x_4812_);
if (v___x_4813_ == 0)
{
v___y_4803_ = v___y_4800_;
goto v___jp_4802_;
}
else
{
lean_object* v___x_4814_; 
v___x_4814_ = l_Lean_Expr_appArg_x21(v___y_4800_);
lean_dec(v___y_4800_);
v___y_4803_ = v___x_4814_;
goto v___jp_4802_;
}
v___jp_4802_:
{
lean_object* v___y_4804_; uint8_t v___y_4805_; 
lean_inc(v_a_4793_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___redArg(v_a_4793_, v___y_4803_, v___y_4779_);
v___y_4804_ = _res.v0;
v___y_4805_ = _res.v1;
}
if (v___y_4805_ == 0)
{
size_t v___x_4806_; size_t v___x_4807_; 
lean_dec(v___y_4804_);
v___x_4806_ = ((size_t)1ULL);
v___x_4807_ = lean_usize_add(v_i_4774_, v___x_4806_);
v_i_4774_ = v___x_4807_;
v_b_4775_ = v___x_4798_;
goto _start;
}
else
{
uint8_t v_tag_4810_; 
lean_dec_ref(v___x_4798_);
v_tag_4810_ = 1;
struct lean_results_1 _res = {v___y_4804_, v_tag_4810_};
return _res;
}
}
}
else
{
uint8_t v_tag_4815_; 
lean_dec_ref(v___x_4798_);
v_tag_4815_ = 1;
struct lean_results_1 _res = {v___y_4800_, v_tag_4815_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4___boxed(lean_object* v_as_4821_, lean_object* v_sz_4822_, lean_object* v_i_4823_, lean_object* v_b_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_){
_start:
{
size_t v_sz_boxed_4832_; size_t v_i_boxed_4833_; lean_object* v_res_4834_; 
v_sz_boxed_4832_ = lean_unbox_usize(v_sz_4822_);
lean_dec(v_sz_4822_);
v_i_boxed_4833_ = lean_unbox_usize(v_i_4823_);
lean_dec(v_i_4823_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4(v_as_4821_, v_sz_boxed_4832_, v_i_boxed_4833_, v_b_4824_, v___y_4825_, v___y_4826_, v___y_4827_, v___y_4828_, v___y_4829_, v___y_4830_);
v_res_4834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4834_, 0, _res.v0);
}
lean_dec(v___y_4830_);
lean_dec_ref(v___y_4829_);
lean_dec(v___y_4828_);
lean_dec_ref(v___y_4827_);
lean_dec(v___y_4826_);
lean_dec_ref(v___y_4825_);
lean_dec_ref(v_as_4821_);
return v_res_4834_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies(lean_object* v_goals_4835_, lean_object* v_k_4836_, lean_object* v_a_4837_, lean_object* v_a_4838_, lean_object* v_a_4839_, lean_object* v_a_4840_, lean_object* v_a_4841_, lean_object* v_a_4842_){
_start:
{
size_t v_sz_4844_; size_t v___x_4845_; lean_object* v___y_4846_; uint8_t v___y_4847_; 
v_sz_4844_ = lean_array_size(v_goals_4835_);
v___x_4845_ = ((size_t)0ULL);
lean_inc_ref(v_goals_4835_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__3(v_sz_4844_, v___x_4845_, v_goals_4835_, v_a_4837_, v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_);
v___y_4846_ = _res.v0;
v___y_4847_ = _res.v1;
}
if (v___y_4847_ == 0)
{
lean_object* v___x_4848_; 
lean_inc(v_a_4842_);
lean_inc_ref(v_a_4841_);
lean_inc(v_a_4840_);
lean_inc_ref(v_a_4839_);
lean_inc(v_a_4838_);
lean_inc_ref(v_a_4837_);
lean_inc(v___y_4846_);
v___x_4848_ = lean_apply_8(v_k_4836_, v___y_4846_, v_a_4837_, v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_, lean_box(0));
if (lean_ptr_tag(v___x_4848_) == 0)
{
lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___y_4852_; uint8_t v___y_4853_; 
lean_dec_ref_known(v___x_4848_, 1);
v___x_4849_ = lean_unsigned_to_nat(0u);
v___x_4850_ = lean_array_get_size(v___y_4846_);
v___x_4851_ = l_Array_toSubarray___redArg(v___y_4846_, v___x_4849_, v___x_4850_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__4(v_goals_4835_, v_sz_4844_, v___x_4845_, v___x_4851_, v_a_4837_, v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_);
v___y_4852_ = _res.v0;
v___y_4853_ = _res.v1;
}
lean_dec_ref(v_goals_4835_);
if (v___y_4853_ == 0)
{
lean_object* v___x_4854_; uint8_t v_tag_4855_; 
lean_dec(v___y_4852_);
v___x_4854_ = lean_box(0);
v_tag_4855_ = 0;
struct lean_results_1 _res = {v___x_4854_, v_tag_4855_};
return _res;
}
else
{
uint8_t v_tag_4856_; 
v_tag_4856_ = 1;
struct lean_results_1 _res = {v___y_4852_, v_tag_4856_};
return _res;
}
}
else
{
lean_dec(v___y_4846_);
lean_dec_ref(v_goals_4835_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4848_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4848_);
lean_dec_ref(v___x_4848_);
return _res;
}
}
else
{
uint8_t v_tag_4857_; 
lean_dec_ref(v_k_4836_);
lean_dec_ref(v_goals_4835_);
v_tag_4857_ = 1;
struct lean_results_1 _res = {v___y_4846_, v_tag_4857_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies___boxed(lean_object* v_goals_4858_, lean_object* v_k_4859_, lean_object* v_a_4860_, lean_object* v_a_4861_, lean_object* v_a_4862_, lean_object* v_a_4863_, lean_object* v_a_4864_, lean_object* v_a_4865_, lean_object* v_a_4866_){
_start:
{
lean_object* v_res_4867_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies(v_goals_4858_, v_k_4859_, v_a_4860_, v_a_4861_, v_a_4862_, v_a_4863_, v_a_4864_, v_a_4865_);
v_res_4867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4867_, 0, _res.v0);
}
lean_dec(v_a_4865_);
lean_dec_ref(v_a_4864_);
lean_dec(v_a_4863_);
lean_dec_ref(v_a_4862_);
lean_dec(v_a_4861_);
lean_dec_ref(v_a_4860_);
return v_res_4867_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2(lean_object* v_mvarId_4868_, lean_object* v_val_4869_, lean_object* v___y_4870_, lean_object* v___y_4871_, lean_object* v___y_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_, lean_object* v___y_4875_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___redArg(v_mvarId_4868_, v_val_4869_, v___y_4873_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2___boxed(lean_object* v_mvarId_4879_, lean_object* v_val_4880_, lean_object* v___y_4881_, lean_object* v___y_4882_, lean_object* v___y_4883_, lean_object* v___y_4884_, lean_object* v___y_4885_, lean_object* v___y_4886_, lean_object* v___y_4887_){
_start:
{
lean_object* v_res_4888_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies_spec__2(v_mvarId_4879_, v_val_4880_, v___y_4881_, v___y_4882_, v___y_4883_, v___y_4884_, v___y_4885_, v___y_4886_);
v_res_4888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4888_, 0, _res.v0);
}
lean_dec(v___y_4886_);
lean_dec_ref(v___y_4885_);
lean_dec(v___y_4884_);
lean_dec_ref(v___y_4883_);
lean_dec(v___y_4882_);
lean_dec_ref(v___y_4881_);
return v_res_4888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___redArg(lean_object* v_t_4889_, lean_object* v___y_4890_){
_start:
{
lean_object* v___x_4892_; lean_object* v_infoState_4893_; uint8_t v_enabled_4894_; 
v___x_4892_ = lean_st_ref_get(v___y_4890_);
v_infoState_4893_ = lean_ctor_get(v___x_4892_, 8);
lean_inc_ref(v_infoState_4893_);
lean_dec(v___x_4892_);
v_enabled_4894_ = lean_ctor_get_uint8(v_infoState_4893_, sizeof(void*)*3);
lean_dec_ref(v_infoState_4893_);
if (v_enabled_4894_ == 0)
{
lean_object* v___x_4895_; uint8_t v_tag_4896_; 
lean_dec_ref(v_t_4889_);
v___x_4895_ = lean_box(0);
v_tag_4896_ = 0;
struct lean_results_1 _res = {v___x_4895_, v_tag_4896_};
return _res;
}
else
{
lean_object* v___x_4897_; lean_object* v_infoState_4898_; lean_object* v_env_4899_; lean_object* v_nextMacroScope_4900_; lean_object* v_ngen_4901_; lean_object* v_auxDeclNGen_4902_; lean_object* v_traceState_4903_; lean_object* v_cache_4904_; lean_object* v_recordedDeps_4905_; lean_object* v_messages_4906_; lean_object* v_snapshotTasks_4907_; lean_object* v___x_4909_; uint8_t v_isShared_4910_; uint8_t v_isSharedCheck_4929_; 
v___x_4897_ = lean_st_ref_take(v___y_4890_);
v_infoState_4898_ = lean_ctor_get(v___x_4897_, 8);
v_env_4899_ = lean_ctor_get(v___x_4897_, 0);
v_nextMacroScope_4900_ = lean_ctor_get(v___x_4897_, 1);
v_ngen_4901_ = lean_ctor_get(v___x_4897_, 2);
v_auxDeclNGen_4902_ = lean_ctor_get(v___x_4897_, 3);
v_traceState_4903_ = lean_ctor_get(v___x_4897_, 4);
v_cache_4904_ = lean_ctor_get(v___x_4897_, 5);
v_recordedDeps_4905_ = lean_ctor_get(v___x_4897_, 6);
v_messages_4906_ = lean_ctor_get(v___x_4897_, 7);
v_snapshotTasks_4907_ = lean_ctor_get(v___x_4897_, 9);
v_isSharedCheck_4929_ = !lean_is_exclusive(v___x_4897_);
if (v_isSharedCheck_4929_ == 0)
{
v___x_4909_ = v___x_4897_;
v_isShared_4910_ = v_isSharedCheck_4929_;
goto v_resetjp_4908_;
}
else
{
lean_inc(v_snapshotTasks_4907_);
lean_inc(v_infoState_4898_);
lean_inc(v_messages_4906_);
lean_inc(v_recordedDeps_4905_);
lean_inc(v_cache_4904_);
lean_inc(v_traceState_4903_);
lean_inc(v_auxDeclNGen_4902_);
lean_inc(v_ngen_4901_);
lean_inc(v_nextMacroScope_4900_);
lean_inc(v_env_4899_);
lean_dec(v___x_4897_);
v___x_4909_ = lean_box(0);
v_isShared_4910_ = v_isSharedCheck_4929_;
goto v_resetjp_4908_;
}
v_resetjp_4908_:
{
uint8_t v_enabled_4911_; lean_object* v_assignment_4912_; lean_object* v_lazyAssignment_4913_; lean_object* v_trees_4914_; lean_object* v___x_4916_; uint8_t v_isShared_4917_; uint8_t v_isSharedCheck_4928_; 
v_enabled_4911_ = lean_ctor_get_uint8(v_infoState_4898_, sizeof(void*)*3);
v_assignment_4912_ = lean_ctor_get(v_infoState_4898_, 0);
v_lazyAssignment_4913_ = lean_ctor_get(v_infoState_4898_, 1);
v_trees_4914_ = lean_ctor_get(v_infoState_4898_, 2);
v_isSharedCheck_4928_ = !lean_is_exclusive(v_infoState_4898_);
if (v_isSharedCheck_4928_ == 0)
{
v___x_4916_ = v_infoState_4898_;
v_isShared_4917_ = v_isSharedCheck_4928_;
goto v_resetjp_4915_;
}
else
{
lean_inc(v_trees_4914_);
lean_inc(v_lazyAssignment_4913_);
lean_inc(v_assignment_4912_);
lean_dec(v_infoState_4898_);
v___x_4916_ = lean_box(0);
v_isShared_4917_ = v_isSharedCheck_4928_;
goto v_resetjp_4915_;
}
v_resetjp_4915_:
{
lean_object* v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4921_; 
v___x_4918_ = lean_box(0);
v___x_4919_ = l_Lean_PersistentArray_push___redArg(v_trees_4914_, v_t_4889_);
if (v_isShared_4917_ == 0)
{
lean_ctor_set(v___x_4916_, 2, v___x_4919_);
v___x_4921_ = v___x_4916_;
goto v_reusejp_4920_;
}
else
{
lean_object* v_reuseFailAlloc_4927_; 
v_reuseFailAlloc_4927_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4927_, 0, v_assignment_4912_);
lean_ctor_set(v_reuseFailAlloc_4927_, 1, v_lazyAssignment_4913_);
lean_ctor_set(v_reuseFailAlloc_4927_, 2, v___x_4919_);
lean_ctor_set_uint8(v_reuseFailAlloc_4927_, sizeof(void*)*3, v_enabled_4911_);
v___x_4921_ = v_reuseFailAlloc_4927_;
goto v_reusejp_4920_;
}
v_reusejp_4920_:
{
lean_object* v___x_4923_; 
if (v_isShared_4910_ == 0)
{
lean_ctor_set(v___x_4909_, 8, v___x_4921_);
v___x_4923_ = v___x_4909_;
goto v_reusejp_4922_;
}
else
{
lean_object* v_reuseFailAlloc_4926_; 
v_reuseFailAlloc_4926_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4926_, 0, v_env_4899_);
lean_ctor_set(v_reuseFailAlloc_4926_, 1, v_nextMacroScope_4900_);
lean_ctor_set(v_reuseFailAlloc_4926_, 2, v_ngen_4901_);
lean_ctor_set(v_reuseFailAlloc_4926_, 3, v_auxDeclNGen_4902_);
lean_ctor_set(v_reuseFailAlloc_4926_, 4, v_traceState_4903_);
lean_ctor_set(v_reuseFailAlloc_4926_, 5, v_cache_4904_);
lean_ctor_set(v_reuseFailAlloc_4926_, 6, v_recordedDeps_4905_);
lean_ctor_set(v_reuseFailAlloc_4926_, 7, v_messages_4906_);
lean_ctor_set(v_reuseFailAlloc_4926_, 8, v___x_4921_);
lean_ctor_set(v_reuseFailAlloc_4926_, 9, v_snapshotTasks_4907_);
v___x_4923_ = v_reuseFailAlloc_4926_;
goto v_reusejp_4922_;
}
v_reusejp_4922_:
{
lean_object* v___x_4924_; uint8_t v_tag_4925_; 
v___x_4924_ = lean_st_ref_put(v___y_4890_, v___x_4923_);
v_tag_4925_ = 0;
struct lean_results_1 _res = {v___x_4918_, v_tag_4925_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___redArg___boxed(lean_object* v_t_4930_, lean_object* v___y_4931_, lean_object* v___y_4932_){
_start:
{
lean_object* v_res_4933_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___redArg(v_t_4930_, v___y_4931_);
v_res_4933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4933_, 0, _res.v0);
}
lean_dec(v___y_4931_);
return v_res_4933_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0(lean_object* v_t_4934_, lean_object* v___y_4935_, lean_object* v___y_4936_, lean_object* v___y_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___redArg(v_t_4934_, v___y_4940_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___boxed(lean_object* v_t_4944_, lean_object* v___y_4945_, lean_object* v___y_4946_, lean_object* v___y_4947_, lean_object* v___y_4948_, lean_object* v___y_4949_, lean_object* v___y_4950_, lean_object* v___y_4951_){
_start:
{
lean_object* v_res_4952_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0(v_t_4944_, v___y_4945_, v___y_4946_, v___y_4947_, v___y_4948_, v___y_4949_, v___y_4950_);
v_res_4952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4952_, 0, _res.v0);
}
lean_dec(v___y_4950_);
lean_dec_ref(v___y_4949_);
lean_dec(v___y_4948_);
lean_dec_ref(v___y_4947_);
lean_dec(v___y_4946_);
lean_dec_ref(v___y_4945_);
return v_res_4952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___redArg(lean_object* v_e_4953_, lean_object* v___y_4954_){
_start:
{
uint8_t v___x_4956_; 
v___x_4956_ = l_Lean_Expr_hasMVar(v_e_4953_);
if (v___x_4956_ == 0)
{
uint8_t v_tag_4957_; 
v_tag_4957_ = 0;
struct lean_results_1 _res = {v_e_4953_, v_tag_4957_};
return _res;
}
else
{
lean_object* v___x_4958_; lean_object* v_mctx_4959_; lean_object* v___x_4960_; lean_object* v_fst_4961_; lean_object* v_snd_4962_; lean_object* v___x_4963_; lean_object* v_cache_4964_; lean_object* v_zetaDeltaFVarIds_4965_; lean_object* v_postponed_4966_; lean_object* v_diag_4967_; lean_object* v___x_4969_; uint8_t v_isShared_4970_; uint8_t v_isSharedCheck_4976_; 
v___x_4958_ = lean_st_ref_get(v___y_4954_);
v_mctx_4959_ = lean_ctor_get(v___x_4958_, 0);
lean_inc_ref(v_mctx_4959_);
lean_dec(v___x_4958_);
v___x_4960_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_4953_, v_mctx_4959_);
v_fst_4961_ = lean_ctor_get(v___x_4960_, 0);
lean_inc(v_fst_4961_);
v_snd_4962_ = lean_ctor_get(v___x_4960_, 1);
lean_inc(v_snd_4962_);
lean_dec_ref(v___x_4960_);
v___x_4963_ = lean_st_ref_take(v___y_4954_);
v_cache_4964_ = lean_ctor_get(v___x_4963_, 1);
v_zetaDeltaFVarIds_4965_ = lean_ctor_get(v___x_4963_, 2);
v_postponed_4966_ = lean_ctor_get(v___x_4963_, 3);
v_diag_4967_ = lean_ctor_get(v___x_4963_, 4);
v_isSharedCheck_4976_ = !lean_is_exclusive(v___x_4963_);
if (v_isSharedCheck_4976_ == 0)
{
lean_object* v_unused_4977_; 
v_unused_4977_ = lean_ctor_get(v___x_4963_, 0);
lean_dec(v_unused_4977_);
v___x_4969_ = v___x_4963_;
v_isShared_4970_ = v_isSharedCheck_4976_;
goto v_resetjp_4968_;
}
else
{
lean_inc(v_diag_4967_);
lean_inc(v_postponed_4966_);
lean_inc(v_zetaDeltaFVarIds_4965_);
lean_inc(v_cache_4964_);
lean_dec(v___x_4963_);
v___x_4969_ = lean_box(0);
v_isShared_4970_ = v_isSharedCheck_4976_;
goto v_resetjp_4968_;
}
v_resetjp_4968_:
{
lean_object* v___x_4972_; 
if (v_isShared_4970_ == 0)
{
lean_ctor_set(v___x_4969_, 0, v_snd_4962_);
v___x_4972_ = v___x_4969_;
goto v_reusejp_4971_;
}
else
{
lean_object* v_reuseFailAlloc_4975_; 
v_reuseFailAlloc_4975_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4975_, 0, v_snd_4962_);
lean_ctor_set(v_reuseFailAlloc_4975_, 1, v_cache_4964_);
lean_ctor_set(v_reuseFailAlloc_4975_, 2, v_zetaDeltaFVarIds_4965_);
lean_ctor_set(v_reuseFailAlloc_4975_, 3, v_postponed_4966_);
lean_ctor_set(v_reuseFailAlloc_4975_, 4, v_diag_4967_);
v___x_4972_ = v_reuseFailAlloc_4975_;
goto v_reusejp_4971_;
}
v_reusejp_4971_:
{
lean_object* v___x_4973_; uint8_t v_tag_4974_; 
v___x_4973_ = lean_st_ref_put(v___y_4954_, v___x_4972_);
v_tag_4974_ = 0;
struct lean_results_1 _res = {v_fst_4961_, v_tag_4974_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___redArg___boxed(lean_object* v_e_4978_, lean_object* v___y_4979_, lean_object* v___y_4980_){
_start:
{
lean_object* v_res_4981_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___redArg(v_e_4978_, v___y_4979_);
v_res_4981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4981_, 0, _res.v0);
}
lean_dec(v___y_4979_);
return v_res_4981_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7(lean_object* v_e_4982_, lean_object* v___y_4983_, lean_object* v___y_4984_, lean_object* v___y_4985_, lean_object* v___y_4986_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___redArg(v_e_4982_, v___y_4984_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___boxed(lean_object* v_e_4990_, lean_object* v___y_4991_, lean_object* v___y_4992_, lean_object* v___y_4993_, lean_object* v___y_4994_, lean_object* v___y_4995_){
_start:
{
lean_object* v_res_4996_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7(v_e_4990_, v___y_4991_, v___y_4992_, v___y_4993_, v___y_4994_);
v_res_4996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4996_, 0, _res.v0);
}
lean_dec(v___y_4994_);
lean_dec_ref(v___y_4993_);
lean_dec(v___y_4992_);
lean_dec_ref(v___y_4991_);
return v_res_4996_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__4(lean_object* v_as_4997_, size_t v_i_4998_, size_t v_stop_4999_, lean_object* v_b_5000_, lean_object* v___y_5001_, lean_object* v___y_5002_, lean_object* v___y_5003_, lean_object* v___y_5004_, lean_object* v___y_5005_, lean_object* v___y_5006_){
_start:
{
uint8_t v___x_5008_; 
v___x_5008_ = lean_usize_dec_eq(v_i_4998_, v_stop_4999_);
if (v___x_5008_ == 0)
{
lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___y_5011_; uint8_t v___y_5012_; 
v___x_5009_ = lean_array_uget_borrowed(v_as_4997_, v_i_4998_);
lean_inc(v___x_5009_);
v___x_5010_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5010_, 0, v___x_5009_);
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_WF_solveDecreasingGoals_spec__0___redArg(v___x_5010_, v___y_5006_);
v___y_5011_ = _res.v0;
v___y_5012_ = _res.v1;
}
if (v___y_5012_ == 0)
{
size_t v___x_5013_; size_t v___x_5014_; 
v___x_5013_ = ((size_t)1ULL);
v___x_5014_ = lean_usize_add(v_i_4998_, v___x_5013_);
v_i_4998_ = v___x_5014_;
v_b_5000_ = v___y_5011_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_5011_, v___y_5012_};
return _res;
}
}
else
{
uint8_t v_tag_5017_; 
v_tag_5017_ = 0;
struct lean_results_1 _res = {v_b_5000_, v_tag_5017_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__4___boxed(lean_object* v_as_5018_, lean_object* v_i_5019_, lean_object* v_stop_5020_, lean_object* v_b_5021_, lean_object* v___y_5022_, lean_object* v___y_5023_, lean_object* v___y_5024_, lean_object* v___y_5025_, lean_object* v___y_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_){
_start:
{
size_t v_i_boxed_5029_; size_t v_stop_boxed_5030_; lean_object* v_res_5031_; 
v_i_boxed_5029_ = lean_unbox_usize(v_i_5019_);
lean_dec(v_i_5019_);
v_stop_boxed_5030_ = lean_unbox_usize(v_stop_5020_);
lean_dec(v_stop_5020_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__4(v_as_5018_, v_i_boxed_5029_, v_stop_boxed_5030_, v_b_5021_, v___y_5022_, v___y_5023_, v___y_5024_, v___y_5025_, v___y_5026_, v___y_5027_);
v_res_5031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5031_, 0, _res.v0);
}
lean_dec(v___y_5027_);
lean_dec_ref(v___y_5026_);
lean_dec(v___y_5025_);
lean_dec_ref(v___y_5024_);
lean_dec(v___y_5023_);
lean_dec_ref(v___y_5022_);
lean_dec_ref(v_as_5018_);
return v_res_5031_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; 
v___x_5032_ = lean_unsigned_to_nat(32u);
v___x_5033_ = lean_mk_empty_array_with_capacity(v___x_5032_);
v___x_5034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5034_, 0, v___x_5033_);
return v___x_5034_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__1(void){
_start:
{
size_t v___x_5035_; lean_object* v___x_5036_; lean_object* v___x_5037_; lean_object* v___x_5038_; lean_object* v___x_5039_; lean_object* v___x_5040_; 
v___x_5035_ = ((size_t)5ULL);
v___x_5036_ = lean_unsigned_to_nat(0u);
v___x_5037_ = lean_unsigned_to_nat(32u);
v___x_5038_ = lean_mk_empty_array_with_capacity(v___x_5037_);
v___x_5039_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__0);
v___x_5040_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_5040_, 0, v___x_5039_);
lean_ctor_set(v___x_5040_, 1, v___x_5038_);
lean_ctor_set(v___x_5040_, 2, v___x_5036_);
lean_ctor_set(v___x_5040_, 3, v___x_5036_);
lean_ctor_set_usize(v___x_5040_, 4, v___x_5035_);
return v___x_5040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg(lean_object* v___y_5041_){
_start:
{
lean_object* v___x_5043_; lean_object* v_infoState_5044_; lean_object* v_trees_5045_; lean_object* v___x_5046_; lean_object* v_infoState_5047_; lean_object* v_env_5048_; lean_object* v_nextMacroScope_5049_; lean_object* v_ngen_5050_; lean_object* v_auxDeclNGen_5051_; lean_object* v_traceState_5052_; lean_object* v_cache_5053_; lean_object* v_recordedDeps_5054_; lean_object* v_messages_5055_; lean_object* v_snapshotTasks_5056_; lean_object* v___x_5058_; uint8_t v_isShared_5059_; uint8_t v_isSharedCheck_5077_; 
v___x_5043_ = lean_st_ref_get(v___y_5041_);
v_infoState_5044_ = lean_ctor_get(v___x_5043_, 8);
lean_inc_ref(v_infoState_5044_);
lean_dec(v___x_5043_);
v_trees_5045_ = lean_ctor_get(v_infoState_5044_, 2);
lean_inc_ref(v_trees_5045_);
lean_dec_ref(v_infoState_5044_);
v___x_5046_ = lean_st_ref_take(v___y_5041_);
v_infoState_5047_ = lean_ctor_get(v___x_5046_, 8);
v_env_5048_ = lean_ctor_get(v___x_5046_, 0);
v_nextMacroScope_5049_ = lean_ctor_get(v___x_5046_, 1);
v_ngen_5050_ = lean_ctor_get(v___x_5046_, 2);
v_auxDeclNGen_5051_ = lean_ctor_get(v___x_5046_, 3);
v_traceState_5052_ = lean_ctor_get(v___x_5046_, 4);
v_cache_5053_ = lean_ctor_get(v___x_5046_, 5);
v_recordedDeps_5054_ = lean_ctor_get(v___x_5046_, 6);
v_messages_5055_ = lean_ctor_get(v___x_5046_, 7);
v_snapshotTasks_5056_ = lean_ctor_get(v___x_5046_, 9);
v_isSharedCheck_5077_ = !lean_is_exclusive(v___x_5046_);
if (v_isSharedCheck_5077_ == 0)
{
v___x_5058_ = v___x_5046_;
v_isShared_5059_ = v_isSharedCheck_5077_;
goto v_resetjp_5057_;
}
else
{
lean_inc(v_snapshotTasks_5056_);
lean_inc(v_infoState_5047_);
lean_inc(v_messages_5055_);
lean_inc(v_recordedDeps_5054_);
lean_inc(v_cache_5053_);
lean_inc(v_traceState_5052_);
lean_inc(v_auxDeclNGen_5051_);
lean_inc(v_ngen_5050_);
lean_inc(v_nextMacroScope_5049_);
lean_inc(v_env_5048_);
lean_dec(v___x_5046_);
v___x_5058_ = lean_box(0);
v_isShared_5059_ = v_isSharedCheck_5077_;
goto v_resetjp_5057_;
}
v_resetjp_5057_:
{
uint8_t v_enabled_5060_; lean_object* v_assignment_5061_; lean_object* v_lazyAssignment_5062_; lean_object* v___x_5064_; uint8_t v_isShared_5065_; uint8_t v_isSharedCheck_5075_; 
v_enabled_5060_ = lean_ctor_get_uint8(v_infoState_5047_, sizeof(void*)*3);
v_assignment_5061_ = lean_ctor_get(v_infoState_5047_, 0);
v_lazyAssignment_5062_ = lean_ctor_get(v_infoState_5047_, 1);
v_isSharedCheck_5075_ = !lean_is_exclusive(v_infoState_5047_);
if (v_isSharedCheck_5075_ == 0)
{
lean_object* v_unused_5076_; 
v_unused_5076_ = lean_ctor_get(v_infoState_5047_, 2);
lean_dec(v_unused_5076_);
v___x_5064_ = v_infoState_5047_;
v_isShared_5065_ = v_isSharedCheck_5075_;
goto v_resetjp_5063_;
}
else
{
lean_inc(v_lazyAssignment_5062_);
lean_inc(v_assignment_5061_);
lean_dec(v_infoState_5047_);
v___x_5064_ = lean_box(0);
v_isShared_5065_ = v_isSharedCheck_5075_;
goto v_resetjp_5063_;
}
v_resetjp_5063_:
{
lean_object* v___x_5066_; lean_object* v___x_5068_; 
v___x_5066_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___closed__1);
if (v_isShared_5065_ == 0)
{
lean_ctor_set(v___x_5064_, 2, v___x_5066_);
v___x_5068_ = v___x_5064_;
goto v_reusejp_5067_;
}
else
{
lean_object* v_reuseFailAlloc_5074_; 
v_reuseFailAlloc_5074_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_5074_, 0, v_assignment_5061_);
lean_ctor_set(v_reuseFailAlloc_5074_, 1, v_lazyAssignment_5062_);
lean_ctor_set(v_reuseFailAlloc_5074_, 2, v___x_5066_);
lean_ctor_set_uint8(v_reuseFailAlloc_5074_, sizeof(void*)*3, v_enabled_5060_);
v___x_5068_ = v_reuseFailAlloc_5074_;
goto v_reusejp_5067_;
}
v_reusejp_5067_:
{
lean_object* v___x_5070_; 
if (v_isShared_5059_ == 0)
{
lean_ctor_set(v___x_5058_, 8, v___x_5068_);
v___x_5070_ = v___x_5058_;
goto v_reusejp_5069_;
}
else
{
lean_object* v_reuseFailAlloc_5073_; 
v_reuseFailAlloc_5073_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5073_, 0, v_env_5048_);
lean_ctor_set(v_reuseFailAlloc_5073_, 1, v_nextMacroScope_5049_);
lean_ctor_set(v_reuseFailAlloc_5073_, 2, v_ngen_5050_);
lean_ctor_set(v_reuseFailAlloc_5073_, 3, v_auxDeclNGen_5051_);
lean_ctor_set(v_reuseFailAlloc_5073_, 4, v_traceState_5052_);
lean_ctor_set(v_reuseFailAlloc_5073_, 5, v_cache_5053_);
lean_ctor_set(v_reuseFailAlloc_5073_, 6, v_recordedDeps_5054_);
lean_ctor_set(v_reuseFailAlloc_5073_, 7, v_messages_5055_);
lean_ctor_set(v_reuseFailAlloc_5073_, 8, v___x_5068_);
lean_ctor_set(v_reuseFailAlloc_5073_, 9, v_snapshotTasks_5056_);
v___x_5070_ = v_reuseFailAlloc_5073_;
goto v_reusejp_5069_;
}
v_reusejp_5069_:
{
lean_object* v___x_5071_; uint8_t v_tag_5072_; 
v___x_5071_ = lean_st_ref_put(v___y_5041_, v___x_5070_);
v_tag_5072_ = 0;
struct lean_results_1 _res = {v_trees_5045_, v_tag_5072_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg___boxed(lean_object* v___y_5078_, lean_object* v___y_5079_){
_start:
{
lean_object* v_res_5080_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg(v___y_5078_);
v_res_5080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5080_, 0, _res.v0);
}
lean_dec(v___y_5078_);
return v_res_5080_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___lam__0(lean_object* v___y_5081_, lean_object* v_mkInfoTree_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_, lean_object* v___y_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_, lean_object* v_a_5090_, lean_object* v_a_x3f_5091_){
_start:
{
lean_object* v___x_5093_; lean_object* v_infoState_5094_; lean_object* v_trees_5095_; lean_object* v___x_5096_; 
v___x_5093_ = lean_st_ref_get(v___y_5081_);
v_infoState_5094_ = lean_ctor_get(v___x_5093_, 8);
lean_inc_ref(v_infoState_5094_);
lean_dec(v___x_5093_);
v_trees_5095_ = lean_ctor_get(v_infoState_5094_, 2);
lean_inc_ref(v_trees_5095_);
lean_dec_ref(v_infoState_5094_);
lean_inc(v___y_5081_);
lean_inc_ref(v___y_5089_);
lean_inc(v___y_5088_);
lean_inc_ref(v___y_5087_);
lean_inc(v___y_5086_);
lean_inc_ref(v___y_5085_);
lean_inc(v___y_5084_);
lean_inc_ref(v___y_5083_);
v___x_5096_ = lean_apply_10(v_mkInfoTree_5082_, v_trees_5095_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_, v___y_5081_, lean_box(0));
if (lean_ptr_tag(v___x_5096_) == 0)
{
lean_object* v_a_5097_; lean_object* v___x_5098_; lean_object* v_infoState_5099_; lean_object* v_env_5100_; lean_object* v_nextMacroScope_5101_; lean_object* v_ngen_5102_; lean_object* v_auxDeclNGen_5103_; lean_object* v_traceState_5104_; lean_object* v_cache_5105_; lean_object* v_recordedDeps_5106_; lean_object* v_messages_5107_; lean_object* v_snapshotTasks_5108_; lean_object* v___x_5110_; uint8_t v_isShared_5111_; uint8_t v_isSharedCheck_5130_; 
v_a_5097_ = lean_ctor_get(v___x_5096_, 0);
lean_inc(v_a_5097_);
lean_dec_ref_known(v___x_5096_, 1);
v___x_5098_ = lean_st_ref_take(v___y_5081_);
v_infoState_5099_ = lean_ctor_get(v___x_5098_, 8);
v_env_5100_ = lean_ctor_get(v___x_5098_, 0);
v_nextMacroScope_5101_ = lean_ctor_get(v___x_5098_, 1);
v_ngen_5102_ = lean_ctor_get(v___x_5098_, 2);
v_auxDeclNGen_5103_ = lean_ctor_get(v___x_5098_, 3);
v_traceState_5104_ = lean_ctor_get(v___x_5098_, 4);
v_cache_5105_ = lean_ctor_get(v___x_5098_, 5);
v_recordedDeps_5106_ = lean_ctor_get(v___x_5098_, 6);
v_messages_5107_ = lean_ctor_get(v___x_5098_, 7);
v_snapshotTasks_5108_ = lean_ctor_get(v___x_5098_, 9);
v_isSharedCheck_5130_ = !lean_is_exclusive(v___x_5098_);
if (v_isSharedCheck_5130_ == 0)
{
v___x_5110_ = v___x_5098_;
v_isShared_5111_ = v_isSharedCheck_5130_;
goto v_resetjp_5109_;
}
else
{
lean_inc(v_snapshotTasks_5108_);
lean_inc(v_infoState_5099_);
lean_inc(v_messages_5107_);
lean_inc(v_recordedDeps_5106_);
lean_inc(v_cache_5105_);
lean_inc(v_traceState_5104_);
lean_inc(v_auxDeclNGen_5103_);
lean_inc(v_ngen_5102_);
lean_inc(v_nextMacroScope_5101_);
lean_inc(v_env_5100_);
lean_dec(v___x_5098_);
v___x_5110_ = lean_box(0);
v_isShared_5111_ = v_isSharedCheck_5130_;
goto v_resetjp_5109_;
}
v_resetjp_5109_:
{
uint8_t v_enabled_5112_; lean_object* v_assignment_5113_; lean_object* v_lazyAssignment_5114_; lean_object* v___x_5116_; uint8_t v_isShared_5117_; uint8_t v_isSharedCheck_5128_; 
v_enabled_5112_ = lean_ctor_get_uint8(v_infoState_5099_, sizeof(void*)*3);
v_assignment_5113_ = lean_ctor_get(v_infoState_5099_, 0);
v_lazyAssignment_5114_ = lean_ctor_get(v_infoState_5099_, 1);
v_isSharedCheck_5128_ = !lean_is_exclusive(v_infoState_5099_);
if (v_isSharedCheck_5128_ == 0)
{
lean_object* v_unused_5129_; 
v_unused_5129_ = lean_ctor_get(v_infoState_5099_, 2);
lean_dec(v_unused_5129_);
v___x_5116_ = v_infoState_5099_;
v_isShared_5117_ = v_isSharedCheck_5128_;
goto v_resetjp_5115_;
}
else
{
lean_inc(v_lazyAssignment_5114_);
lean_inc(v_assignment_5113_);
lean_dec(v_infoState_5099_);
v___x_5116_ = lean_box(0);
v_isShared_5117_ = v_isSharedCheck_5128_;
goto v_resetjp_5115_;
}
v_resetjp_5115_:
{
lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5121_; 
v___x_5118_ = lean_box(0);
v___x_5119_ = l_Lean_PersistentArray_push___redArg(v_a_5090_, v_a_5097_);
if (v_isShared_5117_ == 0)
{
lean_ctor_set(v___x_5116_, 2, v___x_5119_);
v___x_5121_ = v___x_5116_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5127_; 
v_reuseFailAlloc_5127_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_5127_, 0, v_assignment_5113_);
lean_ctor_set(v_reuseFailAlloc_5127_, 1, v_lazyAssignment_5114_);
lean_ctor_set(v_reuseFailAlloc_5127_, 2, v___x_5119_);
lean_ctor_set_uint8(v_reuseFailAlloc_5127_, sizeof(void*)*3, v_enabled_5112_);
v___x_5121_ = v_reuseFailAlloc_5127_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
lean_object* v___x_5123_; 
if (v_isShared_5111_ == 0)
{
lean_ctor_set(v___x_5110_, 8, v___x_5121_);
v___x_5123_ = v___x_5110_;
goto v_reusejp_5122_;
}
else
{
lean_object* v_reuseFailAlloc_5126_; 
v_reuseFailAlloc_5126_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5126_, 0, v_env_5100_);
lean_ctor_set(v_reuseFailAlloc_5126_, 1, v_nextMacroScope_5101_);
lean_ctor_set(v_reuseFailAlloc_5126_, 2, v_ngen_5102_);
lean_ctor_set(v_reuseFailAlloc_5126_, 3, v_auxDeclNGen_5103_);
lean_ctor_set(v_reuseFailAlloc_5126_, 4, v_traceState_5104_);
lean_ctor_set(v_reuseFailAlloc_5126_, 5, v_cache_5105_);
lean_ctor_set(v_reuseFailAlloc_5126_, 6, v_recordedDeps_5106_);
lean_ctor_set(v_reuseFailAlloc_5126_, 7, v_messages_5107_);
lean_ctor_set(v_reuseFailAlloc_5126_, 8, v___x_5121_);
lean_ctor_set(v_reuseFailAlloc_5126_, 9, v_snapshotTasks_5108_);
v___x_5123_ = v_reuseFailAlloc_5126_;
goto v_reusejp_5122_;
}
v_reusejp_5122_:
{
lean_object* v___x_5124_; uint8_t v_tag_5125_; 
v___x_5124_ = lean_st_ref_put(v___y_5081_, v___x_5123_);
v_tag_5125_ = 0;
struct lean_results_1 _res = {v___x_5118_, v_tag_5125_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_5131_; uint8_t v_tag_5132_; 
lean_dec_ref(v_a_5090_);
v_a_5131_ = lean_ctor_get(v___x_5096_, 0);
lean_inc(v_a_5131_);
lean_dec_ref_known(v___x_5096_, 1);
v_tag_5132_ = 1;
struct lean_results_1 _res = {v_a_5131_, v_tag_5132_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___lam__0___boxed(lean_object* v___y_5133_, lean_object* v_mkInfoTree_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_, lean_object* v___y_5139_, lean_object* v___y_5140_, lean_object* v___y_5141_, lean_object* v_a_5142_, lean_object* v_a_x3f_5143_, lean_object* v___y_5144_){
_start:
{
lean_object* v_res_5145_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___lam__0(v___y_5133_, v_mkInfoTree_5134_, v___y_5135_, v___y_5136_, v___y_5137_, v___y_5138_, v___y_5139_, v___y_5140_, v___y_5141_, v_a_5142_, v_a_x3f_5143_);
v_res_5145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5145_, 0, _res.v0);
}
lean_dec(v_a_x3f_5143_);
lean_dec_ref(v___y_5141_);
lean_dec(v___y_5140_);
lean_dec_ref(v___y_5139_);
lean_dec(v___y_5138_);
lean_dec_ref(v___y_5137_);
lean_dec(v___y_5136_);
lean_dec_ref(v___y_5135_);
lean_dec(v___y_5133_);
return v_res_5145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg(lean_object* v_x_5146_, lean_object* v_mkInfoTree_5147_, lean_object* v___y_5148_, lean_object* v___y_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_, lean_object* v___y_5154_, lean_object* v___y_5155_){
_start:
{
lean_object* v___x_5157_; lean_object* v_infoState_5158_; uint8_t v_enabled_5159_; 
v___x_5157_ = lean_st_ref_get(v___y_5155_);
v_infoState_5158_ = lean_ctor_get(v___x_5157_, 8);
lean_inc_ref(v_infoState_5158_);
lean_dec(v___x_5157_);
v_enabled_5159_ = lean_ctor_get_uint8(v_infoState_5158_, sizeof(void*)*3);
lean_dec_ref(v_infoState_5158_);
if (v_enabled_5159_ == 0)
{
lean_object* v___x_5160_; 
lean_dec_ref(v_mkInfoTree_5147_);
lean_inc(v___y_5155_);
lean_inc_ref(v___y_5154_);
lean_inc(v___y_5153_);
lean_inc_ref(v___y_5152_);
lean_inc(v___y_5151_);
lean_inc_ref(v___y_5150_);
lean_inc(v___y_5149_);
lean_inc_ref(v___y_5148_);
v___x_5160_ = lean_apply_9(v_x_5146_, v___y_5148_, v___y_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5160_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5160_);
lean_dec_ref(v___x_5160_);
return _res;
}
else
{
lean_object* v___y_5161_; uint8_t v___y_5162_; lean_object* v_r_5163_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg(v___y_5155_);
v___y_5161_ = _res.v0;
v___y_5162_ = _res.v1;
}
lean_inc(v___y_5155_);
lean_inc_ref(v___y_5154_);
lean_inc(v___y_5153_);
lean_inc_ref(v___y_5152_);
lean_inc(v___y_5151_);
lean_inc_ref(v___y_5150_);
lean_inc(v___y_5149_);
lean_inc_ref(v___y_5148_);
v_r_5163_ = lean_apply_9(v_x_5146_, v___y_5148_, v___y_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_, lean_box(0));
if (lean_ptr_tag(v_r_5163_) == 0)
{
lean_object* v_a_5164_; lean_object* v___x_5166_; uint8_t v_isShared_5167_; uint8_t v_isSharedCheck_5175_; 
v_a_5164_ = lean_ctor_get(v_r_5163_, 0);
v_isSharedCheck_5175_ = !lean_is_exclusive(v_r_5163_);
if (v_isSharedCheck_5175_ == 0)
{
v___x_5166_ = v_r_5163_;
v_isShared_5167_ = v_isSharedCheck_5175_;
goto v_resetjp_5165_;
}
else
{
lean_inc(v_a_5164_);
lean_dec(v_r_5163_);
v___x_5166_ = lean_box(0);
v_isShared_5167_ = v_isSharedCheck_5175_;
goto v_resetjp_5165_;
}
v_resetjp_5165_:
{
lean_object* v___x_5169_; 
lean_inc(v_a_5164_);
if (v_isShared_5167_ == 0)
{
lean_ctor_set_tag(v___x_5166_, 1);
v___x_5169_ = v___x_5166_;
goto v_reusejp_5168_;
}
else
{
lean_object* v_reuseFailAlloc_5174_; 
v_reuseFailAlloc_5174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5174_, 0, v_a_5164_);
v___x_5169_ = v_reuseFailAlloc_5174_;
goto v_reusejp_5168_;
}
v_reusejp_5168_:
{
lean_object* v___y_5170_; uint8_t v___y_5171_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___lam__0(v___y_5155_, v_mkInfoTree_5147_, v___y_5148_, v___y_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5161_, v___x_5169_);
v___y_5170_ = _res.v0;
v___y_5171_ = _res.v1;
}
lean_dec_ref(v___x_5169_);
if (v___y_5171_ == 0)
{
uint8_t v_tag_5172_; 
lean_dec(v___y_5170_);
v_tag_5172_ = 0;
struct lean_results_1 _res = {v_a_5164_, v_tag_5172_};
return _res;
}
else
{
uint8_t v_tag_5173_; 
lean_dec(v_a_5164_);
v_tag_5173_ = 1;
struct lean_results_1 _res = {v___y_5170_, v_tag_5173_};
return _res;
}
}
}
}
else
{
lean_object* v_a_5176_; lean_object* v___x_5177_; lean_object* v___y_5178_; uint8_t v___y_5179_; 
v_a_5176_ = lean_ctor_get(v_r_5163_, 0);
lean_inc(v_a_5176_);
lean_dec_ref_known(v_r_5163_, 1);
v___x_5177_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___lam__0(v___y_5155_, v_mkInfoTree_5147_, v___y_5148_, v___y_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5161_, v___x_5177_);
v___y_5178_ = _res.v0;
v___y_5179_ = _res.v1;
}
if (v___y_5179_ == 0)
{
uint8_t v_tag_5180_; 
lean_dec(v___y_5178_);
v_tag_5180_ = 1;
struct lean_results_1 _res = {v_a_5176_, v_tag_5180_};
return _res;
}
else
{
uint8_t v_tag_5181_; 
lean_dec(v_a_5176_);
v_tag_5181_ = 1;
struct lean_results_1 _res = {v___y_5178_, v_tag_5181_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg___boxed(lean_object* v_x_5182_, lean_object* v_mkInfoTree_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_, lean_object* v___y_5186_, lean_object* v___y_5187_, lean_object* v___y_5188_, lean_object* v___y_5189_, lean_object* v___y_5190_, lean_object* v___y_5191_, lean_object* v___y_5192_){
_start:
{
lean_object* v_res_5193_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg(v_x_5182_, v_mkInfoTree_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_);
v_res_5193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5193_, 0, _res.v0);
}
lean_dec(v___y_5191_);
lean_dec_ref(v___y_5190_);
lean_dec(v___y_5189_);
lean_dec_ref(v___y_5188_);
lean_dec(v___y_5187_);
lean_dec_ref(v___y_5186_);
lean_dec(v___y_5185_);
lean_dec_ref(v___y_5184_);
return v_res_5193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__1(lean_object* v_a_5194_, lean_object* v_trees_5195_, lean_object* v___y_5196_, lean_object* v___y_5197_, lean_object* v___y_5198_, lean_object* v___y_5199_, lean_object* v___y_5200_, lean_object* v___y_5201_, lean_object* v___y_5202_, lean_object* v___y_5203_){
_start:
{
lean_object* v___x_5205_; 
lean_inc(v___y_5203_);
lean_inc_ref(v___y_5202_);
lean_inc(v___y_5201_);
lean_inc_ref(v___y_5200_);
lean_inc(v___y_5199_);
lean_inc_ref(v___y_5198_);
lean_inc(v___y_5197_);
lean_inc_ref(v___y_5196_);
v___x_5205_ = lean_apply_9(v_a_5194_, v___y_5196_, v___y_5197_, v___y_5198_, v___y_5199_, v___y_5200_, v___y_5201_, v___y_5202_, v___y_5203_, lean_box(0));
if (lean_ptr_tag(v___x_5205_) == 0)
{
lean_object* v_a_5206_; lean_object* v___x_5207_; uint8_t v_tag_5208_; 
v_a_5206_ = lean_ctor_get(v___x_5205_, 0);
lean_inc(v_a_5206_);
lean_dec_ref_known(v___x_5205_, 1);
v___x_5207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5207_, 0, v_a_5206_);
lean_ctor_set(v___x_5207_, 1, v_trees_5195_);
v_tag_5208_ = 0;
struct lean_results_1 _res = {v___x_5207_, v_tag_5208_};
return _res;
}
else
{
lean_object* v_a_5209_; uint8_t v_tag_5210_; 
lean_dec_ref(v_trees_5195_);
v_a_5209_ = lean_ctor_get(v___x_5205_, 0);
lean_inc(v_a_5209_);
lean_dec_ref_known(v___x_5205_, 1);
v_tag_5210_ = 1;
struct lean_results_1 _res = {v_a_5209_, v_tag_5210_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__1___boxed(lean_object* v_a_5211_, lean_object* v_trees_5212_, lean_object* v___y_5213_, lean_object* v___y_5214_, lean_object* v___y_5215_, lean_object* v___y_5216_, lean_object* v___y_5217_, lean_object* v___y_5218_, lean_object* v___y_5219_, lean_object* v___y_5220_, lean_object* v___y_5221_){
_start:
{
lean_object* v_res_5222_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__1(v_a_5211_, v_trees_5212_, v___y_5213_, v___y_5214_, v___y_5215_, v___y_5216_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_);
v_res_5222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5222_, 0, _res.v0);
}
lean_dec(v___y_5220_);
lean_dec_ref(v___y_5219_);
lean_dec(v___y_5218_);
lean_dec_ref(v___y_5217_);
lean_dec(v___y_5216_);
lean_dec_ref(v___y_5215_);
lean_dec(v___y_5214_);
lean_dec_ref(v___y_5213_);
return v_res_5222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__2(lean_object* v___x_5223_, lean_object* v_tactic_5224_, lean_object* v_ref_5225_, lean_object* v___y_5226_, lean_object* v___y_5227_, lean_object* v___y_5228_, lean_object* v___y_5229_, lean_object* v___y_5230_, lean_object* v___y_5231_, lean_object* v___y_5232_, lean_object* v___y_5233_){
_start:
{
lean_object* v___y_5235_; uint8_t v___y_5236_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_setGoals___redArg(v___x_5223_, v___y_5227_);
v___y_5235_ = _res.v0;
v___y_5236_ = _res.v1;
}
if (v___y_5236_ == 0)
{
lean_object* v___y_5237_; uint8_t v___y_5238_; 
lean_dec(v___y_5235_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_applyCleanWfTactic(v___y_5226_, v___y_5227_, v___y_5228_, v___y_5229_, v___y_5230_, v___y_5231_, v___y_5232_, v___y_5233_);
v___y_5237_ = _res.v0;
v___y_5238_ = _res.v1;
}
if (v___y_5238_ == 0)
{
lean_object* v___x_5239_; lean_object* v___y_5240_; uint8_t v___y_5241_; 
lean_dec(v___y_5237_);
v___x_5239_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalTactic___boxed), 10, 1);
lean_closure_set(v___x_5239_, 0, v_tactic_5224_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkInitialTacticInfo(v_ref_5225_, v___y_5226_, v___y_5227_, v___y_5228_, v___y_5229_, v___y_5230_, v___y_5231_, v___y_5232_, v___y_5233_);
v___y_5240_ = _res.v0;
v___y_5241_ = _res.v1;
}
if (v___y_5241_ == 0)
{
lean_object* v___f_5242_; 
v___f_5242_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__1___boxed), 11, 1);
lean_closure_set(v___f_5242_, 0, v___y_5240_);
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg(v___x_5239_, v___f_5242_, v___y_5226_, v___y_5227_, v___y_5228_, v___y_5229_, v___y_5230_, v___y_5231_, v___y_5232_, v___y_5233_);
}
else
{
uint8_t v_tag_5245_; 
lean_dec_ref(v___x_5239_);
v_tag_5245_ = 1;
struct lean_results_1 _res = {v___y_5240_, v_tag_5245_};
return _res;
}
}
else
{
lean_dec(v_ref_5225_);
lean_dec(v_tactic_5224_);
struct lean_results_1 _res = {v___y_5237_, v___y_5238_};
return _res;
}
}
else
{
lean_dec(v_ref_5225_);
lean_dec(v_tactic_5224_);
struct lean_results_1 _res = {v___y_5235_, v___y_5236_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__2___boxed(lean_object* v___x_5246_, lean_object* v_tactic_5247_, lean_object* v_ref_5248_, lean_object* v___y_5249_, lean_object* v___y_5250_, lean_object* v___y_5251_, lean_object* v___y_5252_, lean_object* v___y_5253_, lean_object* v___y_5254_, lean_object* v___y_5255_, lean_object* v___y_5256_, lean_object* v___y_5257_){
_start:
{
lean_object* v_res_5258_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__2(v___x_5246_, v_tactic_5247_, v_ref_5248_, v___y_5249_, v___y_5250_, v___y_5251_, v___y_5252_, v___y_5253_, v___y_5254_, v___y_5255_, v___y_5256_);
v_res_5258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5258_, 0, _res.v0);
}
lean_dec(v___y_5256_);
lean_dec_ref(v___y_5255_);
lean_dec(v___y_5254_);
lean_dec_ref(v___y_5253_);
lean_dec(v___y_5252_);
lean_dec_ref(v___y_5251_);
lean_dec(v___y_5250_);
lean_dec_ref(v___y_5249_);
return v_res_5258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__3(lean_object* v___x_5259_, lean_object* v___x_5260_, lean_object* v_tactic_5261_, lean_object* v_ref_5262_, lean_object* v_goals_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_, lean_object* v___y_5266_, lean_object* v___y_5267_, lean_object* v___y_5268_, lean_object* v___y_5269_){
_start:
{
lean_object* v___x_5283_; uint8_t v___x_5284_; 
v___x_5283_ = lean_array_get_size(v_goals_5263_);
v___x_5284_ = lean_nat_dec_lt(v___x_5260_, v___x_5283_);
if (v___x_5284_ == 0)
{
goto v___jp_5271_;
}
else
{
lean_object* v___x_5285_; size_t v___x_5286_; size_t v___x_5287_; lean_object* v___y_5288_; uint8_t v___y_5289_; 
v___x_5285_ = lean_box(0);
v___x_5286_ = ((size_t)0ULL);
v___x_5287_ = lean_usize_of_nat(v___x_5283_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__4(v_goals_5263_, v___x_5286_, v___x_5287_, v___x_5285_, v___y_5264_, v___y_5265_, v___y_5266_, v___y_5267_, v___y_5268_, v___y_5269_);
v___y_5288_ = _res.v0;
v___y_5289_ = _res.v1;
}
if (v___y_5289_ == 0)
{
lean_dec(v___y_5288_);
goto v___jp_5271_;
}
else
{
lean_dec_ref(v_goals_5263_);
lean_dec(v_ref_5262_);
lean_dec(v_tactic_5261_);
struct lean_results_1 _res = {v___y_5288_, v___y_5289_};
return _res;
}
}
v___jp_5271_:
{
lean_object* v___x_5272_; lean_object* v___x_5273_; lean_object* v___f_5274_; lean_object* v___y_5275_; uint8_t v___y_5276_; 
v___x_5272_ = lean_array_get(v___x_5259_, v_goals_5263_, v___x_5260_);
v___x_5273_ = lean_array_to_list(v_goals_5263_);
v___f_5274_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__2___boxed), 12, 3);
lean_closure_set(v___f_5274_, 0, v___x_5273_);
lean_closure_set(v___f_5274_, 1, v_tactic_5261_);
lean_closure_set(v___f_5274_, 2, v_ref_5262_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_run(v___x_5272_, v___f_5274_, v___y_5264_, v___y_5265_, v___y_5266_, v___y_5267_, v___y_5268_, v___y_5269_);
v___y_5275_ = _res.v0;
v___y_5276_ = _res.v1;
}
if (v___y_5276_ == 0)
{
uint8_t v___x_5277_; 
v___x_5277_ = l_List_isEmpty___redArg(v___y_5275_);
if (v___x_5277_ == 0)
{
return l_Lean_Elab_Term_reportUnsolvedGoals(v___y_5275_, v___y_5266_, v___y_5267_, v___y_5268_, v___y_5269_);
}
else
{
lean_object* v___x_5280_; uint8_t v_tag_5281_; 
lean_dec(v___y_5275_);
v___x_5280_ = lean_box(0);
v_tag_5281_ = 0;
struct lean_results_1 _res = {v___x_5280_, v_tag_5281_};
return _res;
}
}
else
{
uint8_t v_tag_5282_; 
v_tag_5282_ = 1;
struct lean_results_1 _res = {v___y_5275_, v_tag_5282_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__3___boxed(lean_object* v___x_5290_, lean_object* v___x_5291_, lean_object* v_tactic_5292_, lean_object* v_ref_5293_, lean_object* v_goals_5294_, lean_object* v___y_5295_, lean_object* v___y_5296_, lean_object* v___y_5297_, lean_object* v___y_5298_, lean_object* v___y_5299_, lean_object* v___y_5300_, lean_object* v___y_5301_){
_start:
{
lean_object* v_res_5302_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__3(v___x_5290_, v___x_5291_, v_tactic_5292_, v_ref_5293_, v_goals_5294_, v___y_5295_, v___y_5296_, v___y_5297_, v___y_5298_, v___y_5299_, v___y_5300_);
v_res_5302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5302_, 0, _res.v0);
}
lean_dec(v___y_5300_);
lean_dec_ref(v___y_5299_);
lean_dec(v___y_5298_);
lean_dec_ref(v___y_5297_);
lean_dec(v___y_5296_);
lean_dec_ref(v___y_5295_);
lean_dec(v___x_5291_);
lean_dec(v___x_5290_);
return v_res_5302_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3(lean_object* v_x_5310_, lean_object* v_x_5311_){
_start:
{
if (!lean_is_scalar(v_x_5311_))
{
lean_object* v_head_5312_; lean_object* v_tail_5313_; lean_object* v___x_5315_; uint8_t v_isShared_5316_; uint8_t v_isSharedCheck_5335_; 
v_head_5312_ = lean_ctor_get(v_x_5311_, 0);
v_tail_5313_ = lean_ctor_get(v_x_5311_, 1);
v_isSharedCheck_5335_ = !lean_is_exclusive(v_x_5311_);
if (v_isSharedCheck_5335_ == 0)
{
v___x_5315_ = v_x_5311_;
v_isShared_5316_ = v_isSharedCheck_5335_;
goto v_resetjp_5314_;
}
else
{
lean_inc(v_tail_5313_);
lean_inc(v_head_5312_);
lean_dec(v_x_5311_);
v___x_5315_ = lean_box(0);
v_isShared_5316_ = v_isSharedCheck_5335_;
goto v_resetjp_5314_;
}
v_resetjp_5314_:
{
lean_object* v_before_5317_; lean_object* v___x_5319_; uint8_t v_isShared_5320_; uint8_t v_isSharedCheck_5333_; 
v_before_5317_ = lean_ctor_get(v_head_5312_, 0);
v_isSharedCheck_5333_ = !lean_is_exclusive(v_head_5312_);
if (v_isSharedCheck_5333_ == 0)
{
lean_object* v_unused_5334_; 
v_unused_5334_ = lean_ctor_get(v_head_5312_, 1);
lean_dec(v_unused_5334_);
v___x_5319_ = v_head_5312_;
v_isShared_5320_ = v_isSharedCheck_5333_;
goto v_resetjp_5318_;
}
else
{
lean_inc(v_before_5317_);
lean_dec(v_head_5312_);
v___x_5319_ = lean_box(0);
v_isShared_5320_ = v_isSharedCheck_5333_;
goto v_resetjp_5318_;
}
v_resetjp_5318_:
{
lean_object* v___x_5321_; lean_object* v___x_5323_; 
v___x_5321_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__0));
if (v_isShared_5320_ == 0)
{
lean_ctor_set_tag(v___x_5319_, 8);
lean_ctor_set(v___x_5319_, 1, v___x_5321_);
lean_ctor_set(v___x_5319_, 0, v_x_5310_);
v___x_5323_ = v___x_5319_;
goto v_reusejp_5322_;
}
else
{
lean_object* v_reuseFailAlloc_5332_; 
v_reuseFailAlloc_5332_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5332_, 0, v_x_5310_);
lean_ctor_set(v_reuseFailAlloc_5332_, 1, v___x_5321_);
v___x_5323_ = v_reuseFailAlloc_5332_;
goto v_reusejp_5322_;
}
v_reusejp_5322_:
{
lean_object* v___x_5324_; lean_object* v___x_5326_; 
v___x_5324_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__3));
if (v_isShared_5316_ == 0)
{
lean_ctor_set_tag(v___x_5315_, 8);
lean_ctor_set(v___x_5315_, 1, v___x_5324_);
lean_ctor_set(v___x_5315_, 0, v___x_5323_);
v___x_5326_ = v___x_5315_;
goto v_reusejp_5325_;
}
else
{
lean_object* v_reuseFailAlloc_5331_; 
v_reuseFailAlloc_5331_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5331_, 0, v___x_5323_);
lean_ctor_set(v_reuseFailAlloc_5331_, 1, v___x_5324_);
v___x_5326_ = v_reuseFailAlloc_5331_;
goto v_reusejp_5325_;
}
v_reusejp_5325_:
{
lean_object* v___x_5327_; lean_object* v___x_5328_; lean_object* v___x_5329_; 
v___x_5327_ = l_Lean_MessageData_ofSyntax(v_before_5317_);
v___x_5328_ = l_Lean_indentD(v___x_5327_);
v___x_5329_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5329_, 0, v___x_5326_);
lean_ctor_set(v___x_5329_, 1, v___x_5328_);
v_x_5310_ = v___x_5329_;
v_x_5311_ = v_tail_5313_;
goto _start;
}
}
}
}
}
else
{
return v_x_5310_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg(lean_object* v_msgData_5341_, lean_object* v_macroStack_5342_, lean_object* v___y_5343_){
_start:
{
lean_object* v___x_5345_; lean_object* v___x_5346_; uint8_t v___x_5347_; 
v___x_5345_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5343_);
v___x_5346_ = l_Lean_Elab_pp_macroStack;
v___x_5347_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loop_spec__5(v___x_5345_, v___x_5346_);
lean_dec_ref(v___x_5345_);
if (v___x_5347_ == 0)
{
uint8_t v_tag_5348_; 
lean_dec(v_macroStack_5342_);
v_tag_5348_ = 0;
struct lean_results_1 _res = {v_msgData_5341_, v_tag_5348_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_5342_))
{
lean_object* v_head_5350_; lean_object* v_after_5351_; lean_object* v___x_5353_; uint8_t v_isShared_5354_; uint8_t v_isSharedCheck_5366_; 
v_head_5350_ = lean_ctor_get(v_macroStack_5342_, 0);
lean_inc(v_head_5350_);
v_after_5351_ = lean_ctor_get(v_head_5350_, 1);
v_isSharedCheck_5366_ = !lean_is_exclusive(v_head_5350_);
if (v_isSharedCheck_5366_ == 0)
{
lean_object* v_unused_5367_; 
v_unused_5367_ = lean_ctor_get(v_head_5350_, 0);
lean_dec(v_unused_5367_);
v___x_5353_ = v_head_5350_;
v_isShared_5354_ = v_isSharedCheck_5366_;
goto v_resetjp_5352_;
}
else
{
lean_inc(v_after_5351_);
lean_dec(v_head_5350_);
v___x_5353_ = lean_box(0);
v_isShared_5354_ = v_isSharedCheck_5366_;
goto v_resetjp_5352_;
}
v_resetjp_5352_:
{
lean_object* v___x_5355_; lean_object* v___x_5357_; 
v___x_5355_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3___closed__0));
if (v_isShared_5354_ == 0)
{
lean_ctor_set_tag(v___x_5353_, 8);
lean_ctor_set(v___x_5353_, 1, v___x_5355_);
lean_ctor_set(v___x_5353_, 0, v_msgData_5341_);
v___x_5357_ = v___x_5353_;
goto v_reusejp_5356_;
}
else
{
lean_object* v_reuseFailAlloc_5365_; 
v_reuseFailAlloc_5365_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5365_, 0, v_msgData_5341_);
lean_ctor_set(v_reuseFailAlloc_5365_, 1, v___x_5355_);
v___x_5357_ = v_reuseFailAlloc_5365_;
goto v_reusejp_5356_;
}
v_reusejp_5356_:
{
lean_object* v___x_5358_; lean_object* v___x_5359_; lean_object* v___x_5360_; lean_object* v___x_5361_; lean_object* v_msgData_5362_; lean_object* v___x_5363_; uint8_t v_tag_5364_; 
v___x_5358_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___closed__2));
v___x_5359_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5359_, 0, v___x_5357_);
lean_ctor_set(v___x_5359_, 1, v___x_5358_);
v___x_5360_ = l_Lean_MessageData_ofSyntax(v_after_5351_);
v___x_5361_ = l_Lean_indentD(v___x_5360_);
v_msgData_5362_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_5362_, 0, v___x_5359_);
lean_ctor_set(v_msgData_5362_, 1, v___x_5361_);
v___x_5363_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1_spec__3(v_msgData_5362_, v_macroStack_5342_);
v_tag_5364_ = 0;
struct lean_results_1 _res = {v___x_5363_, v_tag_5364_};
return _res;
}
}
}
else
{
uint8_t v_tag_5349_; 
v_tag_5349_ = 0;
struct lean_results_1 _res = {v_msgData_5341_, v_tag_5349_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg___boxed(lean_object* v_msgData_5368_, lean_object* v_macroStack_5369_, lean_object* v___y_5370_, lean_object* v___y_5371_){
_start:
{
lean_object* v_res_5372_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg(v_msgData_5368_, v_macroStack_5369_, v___y_5370_);
v_res_5372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5372_, 0, _res.v0);
}
lean_dec_ref(v___y_5370_);
return v_res_5372_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___redArg(lean_object* v_msg_5373_, lean_object* v___y_5374_, lean_object* v___y_5375_, lean_object* v___y_5376_, lean_object* v___y_5377_, lean_object* v___y_5378_, lean_object* v___y_5379_){
_start:
{
lean_object* v_ref_5381_; lean_object* v_macroStack_5382_; lean_object* v___x_5383_; lean_object* v___y_5384_; uint8_t v___y_5385_; lean_object* v___y_5386_; uint8_t v___y_5387_; lean_object* v___x_5388_; uint8_t v_tag_5389_; 
v_ref_5381_ = lean_ctor_get(v___y_5378_, 2);
v_macroStack_5382_ = lean_ctor_get(v___y_5374_, 1);
v___x_5383_ = l_Lean_Elab_getBetterRef(v_ref_5381_, v_macroStack_5382_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_getLCtxId_spec__1_spec__1(v_msg_5373_, v___y_5376_, v___y_5377_, v___y_5378_, v___y_5379_);
v___y_5384_ = _res.v0;
v___y_5385_ = _res.v1;
}
lean_inc(v_macroStack_5382_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg(v___y_5384_, v_macroStack_5382_, v___y_5378_);
v___y_5386_ = _res.v0;
v___y_5387_ = _res.v1;
}
v___x_5388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5388_, 0, v___x_5383_);
lean_ctor_set(v___x_5388_, 1, v___y_5386_);
v_tag_5389_ = 1;
struct lean_results_1 _res = {v___x_5388_, v_tag_5389_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___redArg___boxed(lean_object* v_msg_5390_, lean_object* v___y_5391_, lean_object* v___y_5392_, lean_object* v___y_5393_, lean_object* v___y_5394_, lean_object* v___y_5395_, lean_object* v___y_5396_, lean_object* v___y_5397_){
_start:
{
lean_object* v_res_5398_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___redArg(v_msg_5390_, v___y_5391_, v___y_5392_, v___y_5393_, v___y_5394_, v___y_5395_, v___y_5396_);
v_res_5398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5398_, 0, _res.v0);
}
lean_dec(v___y_5396_);
lean_dec_ref(v___y_5395_);
lean_dec(v___y_5394_);
lean_dec_ref(v___y_5393_);
lean_dec(v___y_5392_);
lean_dec_ref(v___y_5391_);
return v_res_5398_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___lam__0(lean_object* v___x_5399_, lean_object* v_val_5400_, lean_object* v_copies_5401_, lean_object* v___y_5402_, lean_object* v___y_5403_, lean_object* v___y_5404_, lean_object* v___y_5405_, lean_object* v___y_5406_, lean_object* v___y_5407_){
_start:
{
lean_object* v_toCold_5409_; lean_object* v_currRecDepth_5410_; lean_object* v_ref_5411_; uint16_t v_optionFlags_5412_; uint8_t v_suppressElabErrors_5413_; uint8_t v_checkDeprecated_5414_; uint8_t v_isRecordingDeps_5415_; lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v_ref_5418_; lean_object* v___x_5419_; lean_object* v___y_5420_; uint8_t v___y_5421_; 
v_toCold_5409_ = lean_ctor_get(v___y_5406_, 0);
v_currRecDepth_5410_ = lean_ctor_get(v___y_5406_, 1);
v_ref_5411_ = lean_ctor_get(v___y_5406_, 2);
v_optionFlags_5412_ = lean_ctor_get_uint16(v___y_5406_, sizeof(void*)*3);
v_suppressElabErrors_5413_ = lean_ctor_get_uint8(v___y_5406_, sizeof(void*)*3 + 2);
v_checkDeprecated_5414_ = lean_ctor_get_uint8(v___y_5406_, sizeof(void*)*3 + 3);
v_isRecordingDeps_5415_ = lean_ctor_get_uint8(v___y_5406_, sizeof(void*)*3 + 4);
v___x_5416_ = lean_unsigned_to_nat(0u);
v___x_5417_ = lean_array_get_borrowed(v___x_5399_, v_copies_5401_, v___x_5416_);
v_ref_5418_ = l_Lean_replaceRef(v_val_5400_, v_ref_5411_);
lean_inc(v_currRecDepth_5410_);
lean_inc_ref(v_toCold_5409_);
v___x_5419_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_5419_, 0, v_toCold_5409_);
lean_ctor_set(v___x_5419_, 1, v_currRecDepth_5410_);
lean_ctor_set(v___x_5419_, 2, v_ref_5418_);
lean_ctor_set_uint16(v___x_5419_, sizeof(void*)*3, v_optionFlags_5412_);
lean_ctor_set_uint8(v___x_5419_, sizeof(void*)*3 + 2, v_suppressElabErrors_5413_);
lean_ctor_set_uint8(v___x_5419_, sizeof(void*)*3 + 3, v_checkDeprecated_5414_);
lean_ctor_set_uint8(v___x_5419_, sizeof(void*)*3 + 4, v_isRecordingDeps_5415_);
lean_inc(v___x_5417_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_applyDefaultDecrTactic(v___x_5417_, v___y_5402_, v___y_5403_, v___y_5404_, v___y_5405_, v___x_5419_, v___y_5407_);
v___y_5420_ = _res.v0;
v___y_5421_ = _res.v1;
}
lean_dec_ref_known(v___x_5419_, 3);
struct lean_results_1 _res = {v___y_5420_, v___y_5421_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___lam__0___boxed(lean_object* v___x_5422_, lean_object* v_val_5423_, lean_object* v_copies_5424_, lean_object* v___y_5425_, lean_object* v___y_5426_, lean_object* v___y_5427_, lean_object* v___y_5428_, lean_object* v___y_5429_, lean_object* v___y_5430_, lean_object* v___y_5431_){
_start:
{
lean_object* v_res_5432_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___lam__0(v___x_5422_, v_val_5423_, v_copies_5424_, v___y_5425_, v___y_5426_, v___y_5427_, v___y_5428_, v___y_5429_, v___y_5430_);
v_res_5432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5432_, 0, _res.v0);
}
lean_dec(v___y_5430_);
lean_dec_ref(v___y_5429_);
lean_dec(v___y_5428_);
lean_dec_ref(v___y_5427_);
lean_dec(v___y_5426_);
lean_dec_ref(v___y_5425_);
lean_dec_ref(v_copies_5424_);
lean_dec(v_val_5423_);
lean_dec(v___x_5422_);
return v_res_5432_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__1(void){
_start:
{
lean_object* v___x_5434_; lean_object* v___x_5435_; 
v___x_5434_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__0));
v___x_5435_ = l_Lean_stringToMessageData(v___x_5434_);
return v___x_5435_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2(lean_object* v_as_5436_, size_t v_sz_5437_, size_t v_i_5438_, lean_object* v_b_5439_, lean_object* v___y_5440_, lean_object* v___y_5441_, lean_object* v___y_5442_, lean_object* v___y_5443_, lean_object* v___y_5444_, lean_object* v___y_5445_){
_start:
{
lean_object* v_a_5448_; uint8_t v___x_5453_; 
v___x_5453_ = lean_usize_dec_lt(v_i_5438_, v_sz_5437_);
if (v___x_5453_ == 0)
{
uint8_t v_tag_5454_; 
v_tag_5454_ = 0;
struct lean_results_1 _res = {v_b_5439_, v_tag_5454_};
return _res;
}
else
{
lean_object* v___x_5455_; lean_object* v___x_5456_; lean_object* v_a_5457_; lean_object* v___y_5458_; uint8_t v___y_5459_; 
v___x_5455_ = lean_box(0);
v___x_5456_ = lean_box(0);
v_a_5457_ = lean_array_uget_borrowed(v_as_5436_, v_i_5438_);
lean_inc(v_a_5457_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_5457_, v___y_5442_, v___y_5443_, v___y_5444_, v___y_5445_);
v___y_5458_ = _res.v0;
v___y_5459_ = _res.v1;
}
if (v___y_5459_ == 0)
{
lean_object* v___y_5460_; uint8_t v___y_5461_; 
lean_inc(v_a_5457_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_5457_, v___y_5442_, v___y_5443_, v___y_5444_, v___y_5445_);
v___y_5460_ = _res.v0;
v___y_5461_ = _res.v1;
}
if (v___y_5461_ == 0)
{
lean_object* v___x_5462_; 
v___x_5462_ = l_Lean_getRecAppSyntax_x3f(v___y_5460_);
lean_dec(v___y_5460_);
if (lean_obj_tag(v___x_5462_) == 1)
{
lean_object* v_val_5463_; lean_object* v___f_5464_; lean_object* v___x_5465_; lean_object* v___y_5466_; uint8_t v___y_5467_; 
v_val_5463_ = lean_ctor_get(v___x_5462_, 0);
lean_inc(v_val_5463_);
lean_dec_ref_known(v___x_5462_, 1);
v___f_5464_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___lam__0___boxed), 10, 2);
lean_closure_set(v___f_5464_, 0, v___x_5455_);
lean_closure_set(v___f_5464_, 1, v_val_5463_);
v___x_5465_ = l_Lean_Expr_mdataExpr_x21(v___y_5458_);
lean_dec(v___y_5458_);
lean_inc(v_a_5457_);
{
struct lean_results_1 _res = l_Lean_MVarId_setType___redArg(v_a_5457_, v___x_5465_, v___y_5443_);
v___y_5466_ = _res.v0;
v___y_5467_ = _res.v1;
}
if (v___y_5467_ == 0)
{
lean_object* v___x_5468_; lean_object* v___x_5469_; lean_object* v___x_5470_; lean_object* v___y_5471_; uint8_t v___y_5472_; 
lean_dec(v___y_5466_);
v___x_5468_ = lean_unsigned_to_nat(1u);
v___x_5469_ = lean_mk_empty_array_with_capacity(v___x_5468_);
lean_inc(v_a_5457_);
v___x_5470_ = lean_array_push(v___x_5469_, v_a_5457_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies(v___x_5470_, v___f_5464_, v___y_5440_, v___y_5441_, v___y_5442_, v___y_5443_, v___y_5444_, v___y_5445_);
v___y_5471_ = _res.v0;
v___y_5472_ = _res.v1;
}
if (v___y_5472_ == 0)
{
lean_dec(v___y_5471_);
v_a_5448_ = v___x_5456_;
goto v___jp_5447_;
}
else
{
struct lean_results_1 _res = {v___y_5471_, v___y_5472_};
return _res;
}
}
else
{
lean_dec_ref(v___f_5464_);
struct lean_results_1 _res = {v___y_5466_, v___y_5467_};
return _res;
}
}
else
{
lean_object* v___x_5473_; lean_object* v___x_5474_; lean_object* v___x_5475_; lean_object* v___y_5476_; uint8_t v___y_5477_; 
lean_dec(v___x_5462_);
v___x_5473_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___closed__1);
v___x_5474_ = l_Lean_indentExpr(v___y_5458_);
v___x_5475_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5475_, 0, v___x_5473_);
lean_ctor_set(v___x_5475_, 1, v___x_5474_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___redArg(v___x_5475_, v___y_5440_, v___y_5441_, v___y_5442_, v___y_5443_, v___y_5444_, v___y_5445_);
v___y_5476_ = _res.v0;
v___y_5477_ = _res.v1;
}
if (v___y_5477_ == 0)
{
lean_dec(v___y_5476_);
v_a_5448_ = v___x_5456_;
goto v___jp_5447_;
}
else
{
struct lean_results_1 _res = {v___y_5476_, v___y_5477_};
return _res;
}
}
}
else
{
uint8_t v_tag_5478_; 
lean_dec(v___y_5458_);
v_tag_5478_ = 1;
struct lean_results_1 _res = {v___y_5460_, v_tag_5478_};
return _res;
}
}
else
{
uint8_t v_tag_5479_; 
v_tag_5479_ = 1;
struct lean_results_1 _res = {v___y_5458_, v_tag_5479_};
return _res;
}
}
v___jp_5447_:
{
size_t v___x_5449_; size_t v___x_5450_; 
v___x_5449_ = ((size_t)1ULL);
v___x_5450_ = lean_usize_add(v_i_5438_, v___x_5449_);
v_i_5438_ = v___x_5450_;
v_b_5439_ = v_a_5448_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2___boxed(lean_object* v_as_5480_, lean_object* v_sz_5481_, lean_object* v_i_5482_, lean_object* v_b_5483_, lean_object* v___y_5484_, lean_object* v___y_5485_, lean_object* v___y_5486_, lean_object* v___y_5487_, lean_object* v___y_5488_, lean_object* v___y_5489_, lean_object* v___y_5490_){
_start:
{
size_t v_sz_boxed_5491_; size_t v_i_boxed_5492_; lean_object* v_res_5493_; 
v_sz_boxed_5491_ = lean_unbox_usize(v_sz_5481_);
lean_dec(v_sz_5481_);
v_i_boxed_5492_ = lean_unbox_usize(v_i_5482_);
lean_dec(v_i_5482_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2(v_as_5480_, v_sz_boxed_5491_, v_i_boxed_5492_, v_b_5483_, v___y_5484_, v___y_5485_, v___y_5486_, v___y_5487_, v___y_5488_, v___y_5489_);
v_res_5493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5493_, 0, _res.v0);
}
lean_dec(v___y_5489_);
lean_dec_ref(v___y_5488_);
lean_dec(v___y_5487_);
lean_dec_ref(v___y_5486_);
lean_dec(v___y_5485_);
lean_dec_ref(v___y_5484_);
lean_dec_ref(v_as_5480_);
return v_res_5493_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___redArg(lean_object* v_as_5494_, size_t v_i_5495_, size_t v_stop_5496_, lean_object* v_b_5497_, lean_object* v___y_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_){
_start:
{
uint8_t v___x_5503_; 
v___x_5503_ = lean_usize_dec_eq(v_i_5495_, v_stop_5496_);
if (v___x_5503_ == 0)
{
lean_object* v___x_5504_; lean_object* v___y_5505_; uint8_t v___y_5506_; 
v___x_5504_ = lean_array_uget_borrowed(v_as_5494_, v_i_5495_);
lean_inc(v___x_5504_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___x_5504_, v___y_5498_, v___y_5499_, v___y_5500_, v___y_5501_);
v___y_5505_ = _res.v0;
v___y_5506_ = _res.v1;
}
if (v___y_5506_ == 0)
{
lean_object* v___x_5507_; lean_object* v___y_5508_; uint8_t v___y_5509_; 
v___x_5507_ = l_Lean_Expr_mdataExpr_x21(v___y_5505_);
lean_dec(v___y_5505_);
lean_inc(v___x_5504_);
{
struct lean_results_1 _res = l_Lean_MVarId_setType___redArg(v___x_5504_, v___x_5507_, v___y_5499_);
v___y_5508_ = _res.v0;
v___y_5509_ = _res.v1;
}
if (v___y_5509_ == 0)
{
size_t v___x_5510_; size_t v___x_5511_; 
v___x_5510_ = ((size_t)1ULL);
v___x_5511_ = lean_usize_add(v_i_5495_, v___x_5510_);
v_i_5495_ = v___x_5511_;
v_b_5497_ = v___y_5508_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_5508_, v___y_5509_};
return _res;
}
}
else
{
uint8_t v_tag_5514_; 
v_tag_5514_ = 1;
struct lean_results_1 _res = {v___y_5505_, v_tag_5514_};
return _res;
}
}
else
{
uint8_t v_tag_5515_; 
v_tag_5515_ = 0;
struct lean_results_1 _res = {v_b_5497_, v_tag_5515_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___redArg___boxed(lean_object* v_as_5516_, lean_object* v_i_5517_, lean_object* v_stop_5518_, lean_object* v_b_5519_, lean_object* v___y_5520_, lean_object* v___y_5521_, lean_object* v___y_5522_, lean_object* v___y_5523_, lean_object* v___y_5524_){
_start:
{
size_t v_i_boxed_5525_; size_t v_stop_boxed_5526_; lean_object* v_res_5527_; 
v_i_boxed_5525_ = lean_unbox_usize(v_i_5517_);
lean_dec(v_i_5517_);
v_stop_boxed_5526_ = lean_unbox_usize(v_stop_5518_);
lean_dec(v_stop_5518_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___redArg(v_as_5516_, v_i_boxed_5525_, v_stop_boxed_5526_, v_b_5519_, v___y_5520_, v___y_5521_, v___y_5522_, v___y_5523_);
v_res_5527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5527_, 0, _res.v0);
}
lean_dec(v___y_5523_);
lean_dec_ref(v___y_5522_);
lean_dec(v___y_5521_);
lean_dec_ref(v___y_5520_);
lean_dec_ref(v_as_5516_);
return v_res_5527_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__4(lean_object* v___x_5528_, lean_object* v___x_5529_, lean_object* v___x_5530_, lean_object* v___y_5531_, lean_object* v___y_5532_, lean_object* v___y_5533_, lean_object* v___y_5534_, lean_object* v___y_5535_, lean_object* v___y_5536_){
_start:
{
if (!lean_is_scalar(v___x_5528_))
{
lean_object* v_val_5544_; lean_object* v_ref_5545_; lean_object* v_tactic_5546_; lean_object* v_toCold_5547_; lean_object* v_currRecDepth_5548_; lean_object* v_ref_5549_; uint16_t v_optionFlags_5550_; uint8_t v_suppressElabErrors_5551_; uint8_t v_checkDeprecated_5552_; uint8_t v_isRecordingDeps_5553_; lean_object* v___x_5554_; lean_object* v___f_5555_; lean_object* v___x_5556_; lean_object* v_ref_5557_; lean_object* v___x_5558_; uint8_t v___x_5565_; 
v_val_5544_ = lean_ctor_get(v___x_5528_, 0);
lean_inc(v_val_5544_);
lean_dec_ref_known(v___x_5528_, 1);
v_ref_5545_ = lean_ctor_get(v_val_5544_, 0);
lean_inc_n(v_ref_5545_, 2);
v_tactic_5546_ = lean_ctor_get(v_val_5544_, 1);
lean_inc(v_tactic_5546_);
lean_dec(v_val_5544_);
v_toCold_5547_ = lean_ctor_get(v___y_5535_, 0);
v_currRecDepth_5548_ = lean_ctor_get(v___y_5535_, 1);
v_ref_5549_ = lean_ctor_get(v___y_5535_, 2);
v_optionFlags_5550_ = lean_ctor_get_uint16(v___y_5535_, sizeof(void*)*3);
v_suppressElabErrors_5551_ = lean_ctor_get_uint8(v___y_5535_, sizeof(void*)*3 + 2);
v_checkDeprecated_5552_ = lean_ctor_get_uint8(v___y_5535_, sizeof(void*)*3 + 3);
v_isRecordingDeps_5553_ = lean_ctor_get_uint8(v___y_5535_, sizeof(void*)*3 + 4);
v___x_5554_ = lean_unsigned_to_nat(0u);
v___f_5555_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__3___boxed), 12, 4);
lean_closure_set(v___f_5555_, 0, v___x_5530_);
lean_closure_set(v___f_5555_, 1, v___x_5554_);
lean_closure_set(v___f_5555_, 2, v_tactic_5546_);
lean_closure_set(v___f_5555_, 3, v_ref_5545_);
v___x_5556_ = lean_array_get_size(v___x_5529_);
v_ref_5557_ = l_Lean_replaceRef(v_ref_5545_, v_ref_5549_);
lean_dec(v_ref_5545_);
lean_inc(v_currRecDepth_5548_);
lean_inc_ref(v_toCold_5547_);
v___x_5558_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_5558_, 0, v_toCold_5547_);
lean_ctor_set(v___x_5558_, 1, v_currRecDepth_5548_);
lean_ctor_set(v___x_5558_, 2, v_ref_5557_);
lean_ctor_set_uint16(v___x_5558_, sizeof(void*)*3, v_optionFlags_5550_);
lean_ctor_set_uint8(v___x_5558_, sizeof(void*)*3 + 2, v_suppressElabErrors_5551_);
lean_ctor_set_uint8(v___x_5558_, sizeof(void*)*3 + 3, v_checkDeprecated_5552_);
lean_ctor_set_uint8(v___x_5558_, sizeof(void*)*3 + 4, v_isRecordingDeps_5553_);
v___x_5565_ = lean_nat_dec_lt(v___x_5554_, v___x_5556_);
if (v___x_5565_ == 0)
{
goto v___jp_5559_;
}
else
{
lean_object* v___x_5566_; size_t v___x_5567_; size_t v___x_5568_; lean_object* v___y_5569_; uint8_t v___y_5570_; 
v___x_5566_ = lean_box(0);
v___x_5567_ = ((size_t)0ULL);
v___x_5568_ = lean_usize_of_nat(v___x_5556_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___redArg(v___x_5529_, v___x_5567_, v___x_5568_, v___x_5566_, v___y_5533_, v___y_5534_, v___x_5558_, v___y_5536_);
v___y_5569_ = _res.v0;
v___y_5570_ = _res.v1;
}
if (v___y_5570_ == 0)
{
lean_dec(v___y_5569_);
goto v___jp_5559_;
}
else
{
lean_dec_ref_known(v___x_5558_, 3);
lean_dec_ref(v___f_5555_);
lean_dec_ref(v___x_5529_);
struct lean_results_1 _res = {v___y_5569_, v___y_5570_};
return _res;
}
}
v___jp_5559_:
{
uint8_t v___x_5560_; 
v___x_5560_ = lean_nat_dec_eq(v___x_5556_, v___x_5554_);
if (v___x_5560_ == 0)
{
lean_object* v___y_5561_; uint8_t v___y_5562_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_withGoalCopies(v___x_5529_, v___f_5555_, v___y_5531_, v___y_5532_, v___y_5533_, v___y_5534_, v___x_5558_, v___y_5536_);
v___y_5561_ = _res.v0;
v___y_5562_ = _res.v1;
}
lean_dec_ref_known(v___x_5558_, 3);
struct lean_results_1 _res = {v___y_5561_, v___y_5562_};
return _res;
}
else
{
lean_object* v___x_5563_; uint8_t v_tag_5564_; 
lean_dec_ref_known(v___x_5558_, 3);
lean_dec_ref(v___f_5555_);
lean_dec_ref(v___x_5529_);
v___x_5563_ = lean_box(0);
v_tag_5564_ = 0;
struct lean_results_1 _res = {v___x_5563_, v_tag_5564_};
return _res;
}
}
}
else
{
lean_object* v___x_5538_; size_t v_sz_5539_; size_t v___x_5540_; lean_object* v___y_5541_; uint8_t v___y_5542_; 
lean_dec(v___x_5530_);
v___x_5538_ = lean_box(0);
v_sz_5539_ = lean_array_size(v___x_5529_);
v___x_5540_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__2(v___x_5529_, v_sz_5539_, v___x_5540_, v___x_5538_, v___y_5531_, v___y_5532_, v___y_5533_, v___y_5534_, v___y_5535_, v___y_5536_);
v___y_5541_ = _res.v0;
v___y_5542_ = _res.v1;
}
lean_dec_ref(v___x_5529_);
if (v___y_5542_ == 0)
{
uint8_t v_tag_5543_; 
lean_dec(v___y_5541_);
v_tag_5543_ = 0;
struct lean_results_1 _res = {v___x_5538_, v_tag_5543_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_5541_, v___y_5542_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__4___boxed(lean_object* v___x_5571_, lean_object* v___x_5572_, lean_object* v___x_5573_, lean_object* v___y_5574_, lean_object* v___y_5575_, lean_object* v___y_5576_, lean_object* v___y_5577_, lean_object* v___y_5578_, lean_object* v___y_5579_, lean_object* v___y_5580_){
_start:
{
lean_object* v_res_5581_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__4(v___x_5571_, v___x_5572_, v___x_5573_, v___y_5574_, v___y_5575_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
v_res_5581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5581_, 0, _res.v0);
}
lean_dec(v___y_5579_);
lean_dec_ref(v___y_5578_);
lean_dec(v___y_5577_);
lean_dec_ref(v___y_5576_);
lean_dec(v___y_5575_);
lean_dec_ref(v___y_5574_);
return v_res_5581_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__0(lean_object* v_x_5582_){
_start:
{
uint8_t v___x_5583_; 
v___x_5583_ = 0;
return v___x_5583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__0___boxed(lean_object* v_x_5584_){
_start:
{
uint8_t v_res_5585_; lean_object* v_r_5586_; 
v_res_5585_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__0(v_x_5584_);
lean_dec(v_x_5584_);
v_r_5586_ = lean_box(v_res_5585_);
return v_r_5586_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__2(void){
_start:
{
lean_object* v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5593_; 
v___x_5590_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_5591_ = lean_box(1);
v___x_5592_ = lean_box(0);
v___x_5593_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_5593_, 0, v___x_5592_);
lean_ctor_set(v___x_5593_, 1, v___x_5591_);
lean_ctor_set(v___x_5593_, 2, v___x_5592_);
lean_ctor_set(v___x_5593_, 3, v___x_5592_);
lean_ctor_set(v___x_5593_, 4, v___x_5592_);
lean_ctor_set(v___x_5593_, 5, v___x_5591_);
lean_ctor_set(v___x_5593_, 6, v___x_5592_);
lean_ctor_set(v___x_5593_, 7, v___x_5591_);
lean_ctor_set(v___x_5593_, 8, v___x_5590_);
return v___x_5593_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6(lean_object* v_as_5594_, size_t v_sz_5595_, size_t v_i_5596_, lean_object* v_b_5597_, lean_object* v___y_5598_, lean_object* v___y_5599_, lean_object* v___y_5600_, lean_object* v___y_5601_){
_start:
{
uint8_t v___x_5603_; 
v___x_5603_ = lean_usize_dec_lt(v_i_5596_, v_sz_5595_);
if (v___x_5603_ == 0)
{
uint8_t v_tag_5604_; 
v_tag_5604_ = 0;
struct lean_results_1 _res = {v_b_5597_, v_tag_5604_};
return _res;
}
else
{
lean_object* v_snd_5605_; lean_object* v_fst_5606_; lean_object* v___x_5608_; uint8_t v_isShared_5609_; uint8_t v_isSharedCheck_5673_; 
v_snd_5605_ = lean_ctor_get(v_b_5597_, 1);
v_fst_5606_ = lean_ctor_get(v_b_5597_, 0);
v_isSharedCheck_5673_ = !lean_is_exclusive(v_b_5597_);
if (v_isSharedCheck_5673_ == 0)
{
v___x_5608_ = v_b_5597_;
v_isShared_5609_ = v_isSharedCheck_5673_;
goto v_resetjp_5607_;
}
else
{
lean_inc(v_snd_5605_);
lean_inc(v_fst_5606_);
lean_dec(v_b_5597_);
v___x_5608_ = lean_box(0);
v_isShared_5609_ = v_isSharedCheck_5673_;
goto v_resetjp_5607_;
}
v_resetjp_5607_:
{
lean_object* v_array_5610_; lean_object* v_start_5611_; lean_object* v_stop_5612_; uint8_t v___x_5613_; 
v_array_5610_ = lean_ctor_get(v_snd_5605_, 0);
v_start_5611_ = lean_ctor_get(v_snd_5605_, 1);
v_stop_5612_ = lean_ctor_get(v_snd_5605_, 2);
v___x_5613_ = lean_nat_dec_lt(v_start_5611_, v_stop_5612_);
if (v___x_5613_ == 0)
{
lean_object* v___x_5615_; 
if (v_isShared_5609_ == 0)
{
v___x_5615_ = v___x_5608_;
goto v_reusejp_5614_;
}
else
{
lean_object* v_reuseFailAlloc_5617_; 
v_reuseFailAlloc_5617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5617_, 0, v_fst_5606_);
lean_ctor_set(v_reuseFailAlloc_5617_, 1, v_snd_5605_);
v___x_5615_ = v_reuseFailAlloc_5617_;
goto v_reusejp_5614_;
}
v_reusejp_5614_:
{
uint8_t v_tag_5616_; 
v_tag_5616_ = 0;
struct lean_results_1 _res = {v___x_5615_, v_tag_5616_};
return _res;
}
}
else
{
lean_object* v___x_5619_; uint8_t v_isShared_5620_; uint8_t v_isSharedCheck_5669_; 
lean_inc(v_stop_5612_);
lean_inc(v_start_5611_);
lean_inc_ref(v_array_5610_);
v_isSharedCheck_5669_ = !lean_is_exclusive(v_snd_5605_);
if (v_isSharedCheck_5669_ == 0)
{
lean_object* v_unused_5670_; lean_object* v_unused_5671_; lean_object* v_unused_5672_; 
v_unused_5670_ = lean_ctor_get(v_snd_5605_, 2);
lean_dec(v_unused_5670_);
v_unused_5671_ = lean_ctor_get(v_snd_5605_, 1);
lean_dec(v_unused_5671_);
v_unused_5672_ = lean_ctor_get(v_snd_5605_, 0);
lean_dec(v_unused_5672_);
v___x_5619_ = v_snd_5605_;
v_isShared_5620_ = v_isSharedCheck_5669_;
goto v_resetjp_5618_;
}
else
{
lean_dec(v_snd_5605_);
v___x_5619_ = lean_box(0);
v_isShared_5620_ = v_isSharedCheck_5669_;
goto v_resetjp_5618_;
}
v_resetjp_5618_:
{
lean_object* v_array_5621_; lean_object* v_start_5622_; lean_object* v_stop_5623_; lean_object* v___x_5624_; lean_object* v___x_5625_; lean_object* v___x_5626_; lean_object* v___x_5628_; 
v_array_5621_ = lean_ctor_get(v_fst_5606_, 0);
v_start_5622_ = lean_ctor_get(v_fst_5606_, 1);
v_stop_5623_ = lean_ctor_get(v_fst_5606_, 2);
v___x_5624_ = lean_array_fget(v_array_5610_, v_start_5611_);
v___x_5625_ = lean_unsigned_to_nat(1u);
v___x_5626_ = lean_nat_add(v_start_5611_, v___x_5625_);
lean_dec(v_start_5611_);
if (v_isShared_5620_ == 0)
{
lean_ctor_set(v___x_5619_, 1, v___x_5626_);
v___x_5628_ = v___x_5619_;
goto v_reusejp_5627_;
}
else
{
lean_object* v_reuseFailAlloc_5668_; 
v_reuseFailAlloc_5668_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5668_, 0, v_array_5610_);
lean_ctor_set(v_reuseFailAlloc_5668_, 1, v___x_5626_);
lean_ctor_set(v_reuseFailAlloc_5668_, 2, v_stop_5612_);
v___x_5628_ = v_reuseFailAlloc_5668_;
goto v_reusejp_5627_;
}
v_reusejp_5627_:
{
uint8_t v___x_5629_; 
v___x_5629_ = lean_nat_dec_lt(v_start_5622_, v_stop_5623_);
if (v___x_5629_ == 0)
{
lean_object* v___x_5631_; 
lean_dec(v___x_5624_);
if (v_isShared_5609_ == 0)
{
lean_ctor_set(v___x_5608_, 1, v___x_5628_);
v___x_5631_ = v___x_5608_;
goto v_reusejp_5630_;
}
else
{
lean_object* v_reuseFailAlloc_5633_; 
v_reuseFailAlloc_5633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5633_, 0, v_fst_5606_);
lean_ctor_set(v_reuseFailAlloc_5633_, 1, v___x_5628_);
v___x_5631_ = v_reuseFailAlloc_5633_;
goto v_reusejp_5630_;
}
v_reusejp_5630_:
{
uint8_t v_tag_5632_; 
v_tag_5632_ = 0;
struct lean_results_1 _res = {v___x_5631_, v_tag_5632_};
return _res;
}
}
else
{
lean_object* v___x_5635_; uint8_t v_isShared_5636_; uint8_t v_isSharedCheck_5664_; 
lean_inc(v_stop_5623_);
lean_inc(v_start_5622_);
lean_inc_ref(v_array_5621_);
v_isSharedCheck_5664_ = !lean_is_exclusive(v_fst_5606_);
if (v_isSharedCheck_5664_ == 0)
{
lean_object* v_unused_5665_; lean_object* v_unused_5666_; lean_object* v_unused_5667_; 
v_unused_5665_ = lean_ctor_get(v_fst_5606_, 2);
lean_dec(v_unused_5665_);
v_unused_5666_ = lean_ctor_get(v_fst_5606_, 1);
lean_dec(v_unused_5666_);
v_unused_5667_ = lean_ctor_get(v_fst_5606_, 0);
lean_dec(v_unused_5667_);
v___x_5635_ = v_fst_5606_;
v_isShared_5636_ = v_isSharedCheck_5664_;
goto v_resetjp_5634_;
}
else
{
lean_dec(v_fst_5606_);
v___x_5635_ = lean_box(0);
v_isShared_5636_ = v_isSharedCheck_5664_;
goto v_resetjp_5634_;
}
v_resetjp_5634_:
{
lean_object* v___f_5637_; lean_object* v___x_5638_; lean_object* v_a_5639_; lean_object* v___x_5640_; lean_object* v___y_5641_; lean_object* v___x_5642_; lean_object* v___x_5644_; 
v___f_5637_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__0));
v___x_5638_ = lean_box(0);
v_a_5639_ = lean_array_uget_borrowed(v_as_5594_, v_i_5596_);
v___x_5640_ = lean_array_fget_borrowed(v_array_5621_, v_start_5622_);
lean_inc(v___x_5640_);
v___y_5641_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___lam__4___boxed), 10, 3);
lean_closure_set(v___y_5641_, 0, v___x_5624_);
lean_closure_set(v___y_5641_, 1, v___x_5640_);
lean_closure_set(v___y_5641_, 2, v___x_5638_);
v___x_5642_ = lean_nat_add(v_start_5622_, v___x_5625_);
lean_dec(v_start_5622_);
if (v_isShared_5636_ == 0)
{
lean_ctor_set(v___x_5635_, 1, v___x_5642_);
v___x_5644_ = v___x_5635_;
goto v_reusejp_5643_;
}
else
{
lean_object* v_reuseFailAlloc_5663_; 
v_reuseFailAlloc_5663_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5663_, 0, v_array_5621_);
lean_ctor_set(v_reuseFailAlloc_5663_, 1, v___x_5642_);
lean_ctor_set(v_reuseFailAlloc_5663_, 2, v_stop_5623_);
v___x_5644_ = v_reuseFailAlloc_5663_;
goto v_reusejp_5643_;
}
v_reusejp_5643_:
{
lean_object* v___x_5645_; lean_object* v___x_5646_; lean_object* v___x_5647_; lean_object* v___x_5648_; uint8_t v___x_5649_; lean_object* v___x_5650_; lean_object* v___x_5651_; lean_object* v___x_5652_; lean_object* v___y_5653_; uint8_t v___y_5654_; 
lean_inc(v_a_5639_);
v___x_5645_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_withDeclName___boxed), 10, 3);
lean_closure_set(v___x_5645_, 0, lean_box(0));
lean_closure_set(v___x_5645_, 1, v_a_5639_);
lean_closure_set(v___x_5645_, 2, v___y_5641_);
v___x_5646_ = lean_box(0);
v___x_5647_ = lean_box(0);
v___x_5648_ = lean_box(1);
v___x_5649_ = 0;
v___x_5650_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__1));
v___x_5651_ = lean_alloc_ctor(0, 8, 10);
lean_ctor_set(v___x_5651_, 0, v___x_5646_);
lean_ctor_set(v___x_5651_, 1, v___x_5647_);
lean_ctor_set(v___x_5651_, 2, v___x_5646_);
lean_ctor_set(v___x_5651_, 3, v___f_5637_);
lean_ctor_set(v___x_5651_, 4, v___x_5648_);
lean_ctor_set(v___x_5651_, 5, v___x_5648_);
lean_ctor_set(v___x_5651_, 6, v___x_5646_);
lean_ctor_set(v___x_5651_, 7, v___x_5650_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8, v___x_5629_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 1, v___x_5629_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 2, v___x_5629_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 3, v___x_5629_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 4, v___x_5649_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 5, v___x_5649_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 6, v___x_5649_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 7, v___x_5649_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 8, v___x_5629_);
lean_ctor_set_uint8(v___x_5651_, sizeof(void*)*8 + 9, v___x_5649_);
v___x_5652_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___closed__2);
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_run___redArg(v___x_5645_, v___x_5651_, v___x_5652_, v___y_5598_, v___y_5599_, v___y_5600_, v___y_5601_);
v___y_5653_ = _res.v0;
v___y_5654_ = _res.v1;
}
if (v___y_5654_ == 0)
{
lean_object* v___x_5656_; 
lean_dec(v___y_5653_);
if (v_isShared_5609_ == 0)
{
lean_ctor_set(v___x_5608_, 1, v___x_5628_);
lean_ctor_set(v___x_5608_, 0, v___x_5644_);
v___x_5656_ = v___x_5608_;
goto v_reusejp_5655_;
}
else
{
lean_object* v_reuseFailAlloc_5661_; 
v_reuseFailAlloc_5661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5661_, 0, v___x_5644_);
lean_ctor_set(v_reuseFailAlloc_5661_, 1, v___x_5628_);
v___x_5656_ = v_reuseFailAlloc_5661_;
goto v_reusejp_5655_;
}
v_reusejp_5655_:
{
size_t v___x_5657_; size_t v___x_5658_; 
v___x_5657_ = ((size_t)1ULL);
v___x_5658_ = lean_usize_add(v_i_5596_, v___x_5657_);
v_i_5596_ = v___x_5658_;
v_b_5597_ = v___x_5656_;
goto _start;
}
}
else
{
uint8_t v_tag_5662_; 
lean_dec_ref(v___x_5644_);
lean_dec_ref(v___x_5628_);
lean_del_object(v___x_5608_);
v_tag_5662_ = 1;
struct lean_results_1 _res = {v___y_5653_, v_tag_5662_};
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6___boxed(lean_object* v_as_5674_, lean_object* v_sz_5675_, lean_object* v_i_5676_, lean_object* v_b_5677_, lean_object* v___y_5678_, lean_object* v___y_5679_, lean_object* v___y_5680_, lean_object* v___y_5681_, lean_object* v___y_5682_){
_start:
{
size_t v_sz_boxed_5683_; size_t v_i_boxed_5684_; lean_object* v_res_5685_; 
v_sz_boxed_5683_ = lean_unbox_usize(v_sz_5675_);
lean_dec(v_sz_5675_);
v_i_boxed_5684_ = lean_unbox_usize(v_i_5676_);
lean_dec(v_i_5676_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6(v_as_5674_, v_sz_boxed_5683_, v_i_boxed_5684_, v_b_5677_, v___y_5678_, v___y_5679_, v___y_5680_, v___y_5681_);
v_res_5685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5685_, 0, _res.v0);
}
lean_dec(v___y_5681_);
lean_dec_ref(v___y_5680_);
lean_dec(v___y_5679_);
lean_dec_ref(v___y_5678_);
lean_dec_ref(v_as_5674_);
return v_res_5685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_solveDecreasingGoals___lam__0(lean_object* v_value_5686_, lean_object* v_decrTactics_5687_, lean_object* v_argsPacker_5688_, lean_object* v_funNames_5689_, lean_object* v___y_5690_, lean_object* v___y_5691_, lean_object* v___y_5692_, lean_object* v___y_5693_){
_start:
{
lean_object* v___y_5695_; uint8_t v___y_5696_; 
lean_inc_ref(v_value_5686_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVarsNoDelayed(v_value_5686_, v___y_5690_, v___y_5691_, v___y_5692_, v___y_5693_);
v___y_5695_ = _res.v0;
v___y_5696_ = _res.v1;
}
if (v___y_5696_ == 0)
{
lean_object* v___y_5697_; uint8_t v___y_5698_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_assignSubsumed(v___y_5695_, v___y_5690_, v___y_5691_, v___y_5692_, v___y_5693_);
v___y_5697_ = _res.v0;
v___y_5698_ = _res.v1;
}
lean_dec(v___y_5695_);
if (v___y_5698_ == 0)
{
lean_object* v___x_5699_; lean_object* v___y_5700_; uint8_t v___y_5701_; 
v___x_5699_ = lean_array_get_size(v_decrTactics_5687_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_groupGoalsByFunction(v_argsPacker_5688_, v___x_5699_, v___y_5697_, v___y_5690_, v___y_5691_, v___y_5692_, v___y_5693_);
v___y_5700_ = _res.v0;
v___y_5701_ = _res.v1;
}
lean_dec(v___y_5697_);
if (v___y_5701_ == 0)
{
lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; lean_object* v___x_5705_; lean_object* v___x_5706_; size_t v_sz_5707_; size_t v___x_5708_; lean_object* v___y_5709_; uint8_t v___y_5710_; 
v___x_5702_ = lean_unsigned_to_nat(0u);
v___x_5703_ = lean_array_get_size(v___y_5700_);
v___x_5704_ = l_Array_toSubarray___redArg(v___y_5700_, v___x_5702_, v___x_5703_);
v___x_5705_ = l_Array_toSubarray___redArg(v_decrTactics_5687_, v___x_5702_, v___x_5699_);
v___x_5706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5706_, 0, v___x_5704_);
lean_ctor_set(v___x_5706_, 1, v___x_5705_);
v_sz_5707_ = lean_array_size(v_funNames_5689_);
v___x_5708_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_solveDecreasingGoals_spec__6(v_funNames_5689_, v_sz_5707_, v___x_5708_, v___x_5706_, v___y_5690_, v___y_5691_, v___y_5692_, v___y_5693_);
v___y_5709_ = _res.v0;
v___y_5710_ = _res.v1;
}
if (v___y_5710_ == 0)
{
lean_dec(v___y_5709_);
return l_Lean_instantiateMVars___at___00Lean_Elab_WF_solveDecreasingGoals_spec__7___redArg(v_value_5686_, v___y_5691_);
}
else
{
uint8_t v_tag_5713_; 
lean_dec_ref(v_value_5686_);
v_tag_5713_ = 1;
struct lean_results_1 _res = {v___y_5709_, v_tag_5713_};
return _res;
}
}
else
{
uint8_t v_tag_5714_; 
lean_dec_ref(v_decrTactics_5687_);
lean_dec_ref(v_value_5686_);
v_tag_5714_ = 1;
struct lean_results_1 _res = {v___y_5700_, v_tag_5714_};
return _res;
}
}
else
{
uint8_t v_tag_5715_; 
lean_dec_ref(v_decrTactics_5687_);
lean_dec_ref(v_value_5686_);
v_tag_5715_ = 1;
struct lean_results_1 _res = {v___y_5697_, v_tag_5715_};
return _res;
}
}
else
{
uint8_t v_tag_5716_; 
lean_dec_ref(v_decrTactics_5687_);
lean_dec_ref(v_value_5686_);
v_tag_5716_ = 1;
struct lean_results_1 _res = {v___y_5695_, v_tag_5716_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_solveDecreasingGoals___lam__0___boxed(lean_object* v_value_5717_, lean_object* v_decrTactics_5718_, lean_object* v_argsPacker_5719_, lean_object* v_funNames_5720_, lean_object* v___y_5721_, lean_object* v___y_5722_, lean_object* v___y_5723_, lean_object* v___y_5724_, lean_object* v___y_5725_){
_start:
{
lean_object* v_res_5726_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_solveDecreasingGoals___lam__0(v_value_5717_, v_decrTactics_5718_, v_argsPacker_5719_, v_funNames_5720_, v___y_5721_, v___y_5722_, v___y_5723_, v___y_5724_);
v_res_5726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5726_, 0, _res.v0);
}
lean_dec(v___y_5724_);
lean_dec_ref(v___y_5723_);
lean_dec(v___y_5722_);
lean_dec_ref(v___y_5721_);
lean_dec_ref(v_funNames_5720_);
lean_dec_ref(v_argsPacker_5719_);
return v_res_5726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___lam__0(lean_object* v___y_5727_, uint8_t v_isExporting_5728_, lean_object* v___x_5729_, lean_object* v___y_5730_, lean_object* v___x_5731_, lean_object* v_a_x3f_5732_){
_start:
{
lean_object* v___x_5734_; lean_object* v_env_5735_; lean_object* v_nextMacroScope_5736_; lean_object* v_ngen_5737_; lean_object* v_auxDeclNGen_5738_; lean_object* v_traceState_5739_; lean_object* v_recordedDeps_5740_; lean_object* v_messages_5741_; lean_object* v_infoState_5742_; lean_object* v_snapshotTasks_5743_; lean_object* v___x_5745_; uint8_t v_isShared_5746_; uint8_t v_isSharedCheck_5768_; 
v___x_5734_ = lean_st_ref_take(v___y_5727_);
v_env_5735_ = lean_ctor_get(v___x_5734_, 0);
v_nextMacroScope_5736_ = lean_ctor_get(v___x_5734_, 1);
v_ngen_5737_ = lean_ctor_get(v___x_5734_, 2);
v_auxDeclNGen_5738_ = lean_ctor_get(v___x_5734_, 3);
v_traceState_5739_ = lean_ctor_get(v___x_5734_, 4);
v_recordedDeps_5740_ = lean_ctor_get(v___x_5734_, 6);
v_messages_5741_ = lean_ctor_get(v___x_5734_, 7);
v_infoState_5742_ = lean_ctor_get(v___x_5734_, 8);
v_snapshotTasks_5743_ = lean_ctor_get(v___x_5734_, 9);
v_isSharedCheck_5768_ = !lean_is_exclusive(v___x_5734_);
if (v_isSharedCheck_5768_ == 0)
{
lean_object* v_unused_5769_; 
v_unused_5769_ = lean_ctor_get(v___x_5734_, 5);
lean_dec(v_unused_5769_);
v___x_5745_ = v___x_5734_;
v_isShared_5746_ = v_isSharedCheck_5768_;
goto v_resetjp_5744_;
}
else
{
lean_inc(v_snapshotTasks_5743_);
lean_inc(v_infoState_5742_);
lean_inc(v_messages_5741_);
lean_inc(v_recordedDeps_5740_);
lean_inc(v_traceState_5739_);
lean_inc(v_auxDeclNGen_5738_);
lean_inc(v_ngen_5737_);
lean_inc(v_nextMacroScope_5736_);
lean_inc(v_env_5735_);
lean_dec(v___x_5734_);
v___x_5745_ = lean_box(0);
v_isShared_5746_ = v_isSharedCheck_5768_;
goto v_resetjp_5744_;
}
v_resetjp_5744_:
{
lean_object* v___x_5747_; lean_object* v___x_5749_; 
v___x_5747_ = l_Lean_Environment_setExporting(v_env_5735_, v_isExporting_5728_);
if (v_isShared_5746_ == 0)
{
lean_ctor_set(v___x_5745_, 5, v___x_5729_);
lean_ctor_set(v___x_5745_, 0, v___x_5747_);
v___x_5749_ = v___x_5745_;
goto v_reusejp_5748_;
}
else
{
lean_object* v_reuseFailAlloc_5767_; 
v_reuseFailAlloc_5767_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5767_, 0, v___x_5747_);
lean_ctor_set(v_reuseFailAlloc_5767_, 1, v_nextMacroScope_5736_);
lean_ctor_set(v_reuseFailAlloc_5767_, 2, v_ngen_5737_);
lean_ctor_set(v_reuseFailAlloc_5767_, 3, v_auxDeclNGen_5738_);
lean_ctor_set(v_reuseFailAlloc_5767_, 4, v_traceState_5739_);
lean_ctor_set(v_reuseFailAlloc_5767_, 5, v___x_5729_);
lean_ctor_set(v_reuseFailAlloc_5767_, 6, v_recordedDeps_5740_);
lean_ctor_set(v_reuseFailAlloc_5767_, 7, v_messages_5741_);
lean_ctor_set(v_reuseFailAlloc_5767_, 8, v_infoState_5742_);
lean_ctor_set(v_reuseFailAlloc_5767_, 9, v_snapshotTasks_5743_);
v___x_5749_ = v_reuseFailAlloc_5767_;
goto v_reusejp_5748_;
}
v_reusejp_5748_:
{
lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v_mctx_5752_; lean_object* v_zetaDeltaFVarIds_5753_; lean_object* v_postponed_5754_; lean_object* v_diag_5755_; lean_object* v___x_5757_; uint8_t v_isShared_5758_; uint8_t v_isSharedCheck_5765_; 
v___x_5750_ = lean_st_ref_put(v___y_5727_, v___x_5749_);
v___x_5751_ = lean_st_ref_take(v___y_5730_);
v_mctx_5752_ = lean_ctor_get(v___x_5751_, 0);
v_zetaDeltaFVarIds_5753_ = lean_ctor_get(v___x_5751_, 2);
v_postponed_5754_ = lean_ctor_get(v___x_5751_, 3);
v_diag_5755_ = lean_ctor_get(v___x_5751_, 4);
v_isSharedCheck_5765_ = !lean_is_exclusive(v___x_5751_);
if (v_isSharedCheck_5765_ == 0)
{
lean_object* v_unused_5766_; 
v_unused_5766_ = lean_ctor_get(v___x_5751_, 1);
lean_dec(v_unused_5766_);
v___x_5757_ = v___x_5751_;
v_isShared_5758_ = v_isSharedCheck_5765_;
goto v_resetjp_5756_;
}
else
{
lean_inc(v_diag_5755_);
lean_inc(v_postponed_5754_);
lean_inc(v_zetaDeltaFVarIds_5753_);
lean_inc(v_mctx_5752_);
lean_dec(v___x_5751_);
v___x_5757_ = lean_box(0);
v_isShared_5758_ = v_isSharedCheck_5765_;
goto v_resetjp_5756_;
}
v_resetjp_5756_:
{
lean_object* v___x_5759_; lean_object* v___x_5761_; 
v___x_5759_ = lean_box(0);
if (v_isShared_5758_ == 0)
{
lean_ctor_set(v___x_5757_, 1, v___x_5731_);
v___x_5761_ = v___x_5757_;
goto v_reusejp_5760_;
}
else
{
lean_object* v_reuseFailAlloc_5764_; 
v_reuseFailAlloc_5764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5764_, 0, v_mctx_5752_);
lean_ctor_set(v_reuseFailAlloc_5764_, 1, v___x_5731_);
lean_ctor_set(v_reuseFailAlloc_5764_, 2, v_zetaDeltaFVarIds_5753_);
lean_ctor_set(v_reuseFailAlloc_5764_, 3, v_postponed_5754_);
lean_ctor_set(v_reuseFailAlloc_5764_, 4, v_diag_5755_);
v___x_5761_ = v_reuseFailAlloc_5764_;
goto v_reusejp_5760_;
}
v_reusejp_5760_:
{
lean_object* v___x_5762_; uint8_t v_tag_5763_; 
v___x_5762_ = lean_st_ref_put(v___y_5730_, v___x_5761_);
v_tag_5763_ = 0;
struct lean_results_1 _res = {v___x_5759_, v_tag_5763_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___lam__0___boxed(lean_object* v___y_5770_, lean_object* v_isExporting_5771_, lean_object* v___x_5772_, lean_object* v___y_5773_, lean_object* v___x_5774_, lean_object* v_a_x3f_5775_, lean_object* v___y_5776_){
_start:
{
uint8_t v_isExporting_boxed_5777_; lean_object* v_res_5778_; 
v_isExporting_boxed_5777_ = lean_unbox(v_isExporting_5771_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___lam__0(v___y_5770_, v_isExporting_boxed_5777_, v___x_5772_, v___y_5773_, v___x_5774_, v_a_x3f_5775_);
v_res_5778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5778_, 0, _res.v0);
}
lean_dec(v_a_x3f_5775_);
lean_dec(v___y_5773_);
lean_dec(v___y_5770_);
return v_res_5778_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg___closed__0(void){
_start:
{
lean_object* v___x_5779_; lean_object* v___x_5780_; 
v___x_5779_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0);
v___x_5780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5780_, 0, v___x_5779_);
return v___x_5780_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg(){
_start:
{
lean_object* v___x_5782_; 
v___x_5782_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg___closed__0);
return v___x_5782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg___boxed(lean_object* v___dummy_5783_){
_start:
{
lean_object* v_res_5784_; 
v_res_5784_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg();
return v_res_5784_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg___closed__0(void){
_start:
{
lean_object* v___x_5785_; lean_object* v___x_5786_; 
v___x_5785_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0);
v___x_5786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5786_, 0, v___x_5785_);
return v___x_5786_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg(){
_start:
{
lean_object* v___x_5788_; 
v___x_5788_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg___closed__0);
return v___x_5788_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg___boxed(lean_object* v___dummy_5789_){
_start:
{
lean_object* v_res_5790_; 
v_res_5790_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg();
return v_res_5790_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_5791_; lean_object* v___x_5792_; 
v___x_5791_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps_loopGo_spec__13_spec__18_spec__21_spec__26_spec__28_spec__29_spec__30___redArg___closed__0);
v___x_5792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5792_, 0, v___x_5791_);
return v___x_5792_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__1(void){
_start:
{
lean_object* v___x_5793_; lean_object* v___x_5794_; 
v___x_5793_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0);
v___x_5794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5794_, 0, v___x_5793_);
lean_ctor_set(v___x_5794_, 1, v___x_5793_);
return v___x_5794_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2(void){
_start:
{
lean_object* v___x_5795_; 
v___x_5795_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13___redArg();
return v___x_5795_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__3(void){
_start:
{
lean_object* v___x_5796_; lean_object* v___x_5797_; 
v___x_5796_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0);
v___x_5797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5797_, 0, v___x_5796_);
lean_ctor_set(v___x_5797_, 1, v___x_5796_);
return v___x_5797_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__4(void){
_start:
{
lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; 
v___x_5798_ = lean_unsigned_to_nat(0u);
v___x_5799_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0);
v___x_5800_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5800_, 0, v___x_5799_);
lean_ctor_set(v___x_5800_, 1, v___x_5799_);
lean_ctor_set(v___x_5800_, 2, v___x_5798_);
return v___x_5800_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5(void){
_start:
{
lean_object* v___x_5801_; 
v___x_5801_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13___redArg();
return v___x_5801_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__6(void){
_start:
{
lean_object* v___x_5802_; lean_object* v___x_5803_; 
v___x_5802_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5);
v___x_5803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5803_, 0, v___x_5802_);
lean_ctor_set(v___x_5803_, 1, v___x_5802_);
return v___x_5803_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__7(void){
_start:
{
lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; lean_object* v___x_5807_; lean_object* v___x_5808_; lean_object* v___x_5809_; lean_object* v___x_5810_; 
v___x_5804_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5);
v___x_5805_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__6);
v___x_5806_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__4);
v___x_5807_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__3);
v___x_5808_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__0);
v___x_5809_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2);
v___x_5810_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_5810_, 0, v___x_5809_);
lean_ctor_set(v___x_5810_, 1, v___x_5808_);
lean_ctor_set(v___x_5810_, 2, v___x_5807_);
lean_ctor_set(v___x_5810_, 3, v___x_5808_);
lean_ctor_set(v___x_5810_, 4, v___x_5808_);
lean_ctor_set(v___x_5810_, 5, v___x_5808_);
lean_ctor_set(v___x_5810_, 6, v___x_5806_);
lean_ctor_set(v___x_5810_, 7, v___x_5805_);
lean_ctor_set(v___x_5810_, 8, v___x_5804_);
return v___x_5810_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg(lean_object* v_x_5811_, uint8_t v_isExporting_5812_, lean_object* v___y_5813_, lean_object* v___y_5814_, lean_object* v___y_5815_, lean_object* v___y_5816_){
_start:
{
lean_object* v___x_5818_; lean_object* v_env_5819_; lean_object* v___x_5820_; uint8_t v_isModule_5821_; 
v___x_5818_ = lean_st_ref_get(v___y_5816_);
v_env_5819_ = lean_ctor_get(v___x_5818_, 0);
lean_inc_ref(v_env_5819_);
lean_dec(v___x_5818_);
v___x_5820_ = l_Lean_Environment_header(v_env_5819_);
v_isModule_5821_ = lean_ctor_get_uint8(v___x_5820_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5820_);
if (v_isModule_5821_ == 0)
{
lean_object* v___x_5822_; 
lean_dec_ref(v_env_5819_);
lean_inc(v___y_5816_);
lean_inc_ref(v___y_5815_);
lean_inc(v___y_5814_);
lean_inc_ref(v___y_5813_);
v___x_5822_ = lean_apply_5(v_x_5811_, v___y_5813_, v___y_5814_, v___y_5815_, v___y_5816_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5822_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5822_);
lean_dec_ref(v___x_5822_);
return _res;
}
else
{
uint8_t v_isExporting_5823_; 
v_isExporting_5823_ = lean_ctor_get_uint8(v_env_5819_, sizeof(void*)*13);
lean_dec_ref(v_env_5819_);
if (v_isExporting_5812_ == 0)
{
if (v_isExporting_5823_ == 0)
{
lean_object* v___x_5878_; 
lean_inc(v___y_5816_);
lean_inc_ref(v___y_5815_);
lean_inc(v___y_5814_);
lean_inc_ref(v___y_5813_);
v___x_5878_ = lean_apply_5(v_x_5811_, v___y_5813_, v___y_5814_, v___y_5815_, v___y_5816_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5878_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5878_);
lean_dec_ref(v___x_5878_);
return _res;
}
else
{
goto v___jp_5824_;
}
}
else
{
if (v_isExporting_5823_ == 0)
{
goto v___jp_5824_;
}
else
{
lean_object* v___x_5879_; 
lean_inc(v___y_5816_);
lean_inc_ref(v___y_5815_);
lean_inc(v___y_5814_);
lean_inc_ref(v___y_5813_);
v___x_5879_ = lean_apply_5(v_x_5811_, v___y_5813_, v___y_5814_, v___y_5815_, v___y_5816_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5879_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5879_);
lean_dec_ref(v___x_5879_);
return _res;
}
}
v___jp_5824_:
{
lean_object* v___x_5825_; lean_object* v_env_5826_; lean_object* v_nextMacroScope_5827_; lean_object* v_ngen_5828_; lean_object* v_auxDeclNGen_5829_; lean_object* v_traceState_5830_; lean_object* v_recordedDeps_5831_; lean_object* v_messages_5832_; lean_object* v_infoState_5833_; lean_object* v_snapshotTasks_5834_; lean_object* v___x_5836_; uint8_t v_isShared_5837_; uint8_t v_isSharedCheck_5876_; 
v___x_5825_ = lean_st_ref_take(v___y_5816_);
v_env_5826_ = lean_ctor_get(v___x_5825_, 0);
v_nextMacroScope_5827_ = lean_ctor_get(v___x_5825_, 1);
v_ngen_5828_ = lean_ctor_get(v___x_5825_, 2);
v_auxDeclNGen_5829_ = lean_ctor_get(v___x_5825_, 3);
v_traceState_5830_ = lean_ctor_get(v___x_5825_, 4);
v_recordedDeps_5831_ = lean_ctor_get(v___x_5825_, 6);
v_messages_5832_ = lean_ctor_get(v___x_5825_, 7);
v_infoState_5833_ = lean_ctor_get(v___x_5825_, 8);
v_snapshotTasks_5834_ = lean_ctor_get(v___x_5825_, 9);
v_isSharedCheck_5876_ = !lean_is_exclusive(v___x_5825_);
if (v_isSharedCheck_5876_ == 0)
{
lean_object* v_unused_5877_; 
v_unused_5877_ = lean_ctor_get(v___x_5825_, 5);
lean_dec(v_unused_5877_);
v___x_5836_ = v___x_5825_;
v_isShared_5837_ = v_isSharedCheck_5876_;
goto v_resetjp_5835_;
}
else
{
lean_inc(v_snapshotTasks_5834_);
lean_inc(v_infoState_5833_);
lean_inc(v_messages_5832_);
lean_inc(v_recordedDeps_5831_);
lean_inc(v_traceState_5830_);
lean_inc(v_auxDeclNGen_5829_);
lean_inc(v_ngen_5828_);
lean_inc(v_nextMacroScope_5827_);
lean_inc(v_env_5826_);
lean_dec(v___x_5825_);
v___x_5836_ = lean_box(0);
v_isShared_5837_ = v_isSharedCheck_5876_;
goto v_resetjp_5835_;
}
v_resetjp_5835_:
{
lean_object* v___x_5838_; lean_object* v___x_5839_; lean_object* v___x_5841_; 
v___x_5838_ = l_Lean_Environment_setExporting(v_env_5826_, v_isExporting_5812_);
v___x_5839_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__1);
if (v_isShared_5837_ == 0)
{
lean_ctor_set(v___x_5836_, 5, v___x_5839_);
lean_ctor_set(v___x_5836_, 0, v___x_5838_);
v___x_5841_ = v___x_5836_;
goto v_reusejp_5840_;
}
else
{
lean_object* v_reuseFailAlloc_5875_; 
v_reuseFailAlloc_5875_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5875_, 0, v___x_5838_);
lean_ctor_set(v_reuseFailAlloc_5875_, 1, v_nextMacroScope_5827_);
lean_ctor_set(v_reuseFailAlloc_5875_, 2, v_ngen_5828_);
lean_ctor_set(v_reuseFailAlloc_5875_, 3, v_auxDeclNGen_5829_);
lean_ctor_set(v_reuseFailAlloc_5875_, 4, v_traceState_5830_);
lean_ctor_set(v_reuseFailAlloc_5875_, 5, v___x_5839_);
lean_ctor_set(v_reuseFailAlloc_5875_, 6, v_recordedDeps_5831_);
lean_ctor_set(v_reuseFailAlloc_5875_, 7, v_messages_5832_);
lean_ctor_set(v_reuseFailAlloc_5875_, 8, v_infoState_5833_);
lean_ctor_set(v_reuseFailAlloc_5875_, 9, v_snapshotTasks_5834_);
v___x_5841_ = v_reuseFailAlloc_5875_;
goto v_reusejp_5840_;
}
v_reusejp_5840_:
{
lean_object* v___x_5842_; lean_object* v___x_5843_; lean_object* v_mctx_5844_; lean_object* v_zetaDeltaFVarIds_5845_; lean_object* v_postponed_5846_; lean_object* v_diag_5847_; lean_object* v___x_5849_; uint8_t v_isShared_5850_; uint8_t v_isSharedCheck_5873_; 
v___x_5842_ = lean_st_ref_put(v___y_5816_, v___x_5841_);
v___x_5843_ = lean_st_ref_take(v___y_5814_);
v_mctx_5844_ = lean_ctor_get(v___x_5843_, 0);
v_zetaDeltaFVarIds_5845_ = lean_ctor_get(v___x_5843_, 2);
v_postponed_5846_ = lean_ctor_get(v___x_5843_, 3);
v_diag_5847_ = lean_ctor_get(v___x_5843_, 4);
v_isSharedCheck_5873_ = !lean_is_exclusive(v___x_5843_);
if (v_isSharedCheck_5873_ == 0)
{
lean_object* v_unused_5874_; 
v_unused_5874_ = lean_ctor_get(v___x_5843_, 1);
lean_dec(v_unused_5874_);
v___x_5849_ = v___x_5843_;
v_isShared_5850_ = v_isSharedCheck_5873_;
goto v_resetjp_5848_;
}
else
{
lean_inc(v_diag_5847_);
lean_inc(v_postponed_5846_);
lean_inc(v_zetaDeltaFVarIds_5845_);
lean_inc(v_mctx_5844_);
lean_dec(v___x_5843_);
v___x_5849_ = lean_box(0);
v_isShared_5850_ = v_isSharedCheck_5873_;
goto v_resetjp_5848_;
}
v_resetjp_5848_:
{
lean_object* v___x_5851_; lean_object* v___x_5853_; 
v___x_5851_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__7, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__7);
if (v_isShared_5850_ == 0)
{
lean_ctor_set(v___x_5849_, 1, v___x_5851_);
v___x_5853_ = v___x_5849_;
goto v_reusejp_5852_;
}
else
{
lean_object* v_reuseFailAlloc_5872_; 
v_reuseFailAlloc_5872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5872_, 0, v_mctx_5844_);
lean_ctor_set(v_reuseFailAlloc_5872_, 1, v___x_5851_);
lean_ctor_set(v_reuseFailAlloc_5872_, 2, v_zetaDeltaFVarIds_5845_);
lean_ctor_set(v_reuseFailAlloc_5872_, 3, v_postponed_5846_);
lean_ctor_set(v_reuseFailAlloc_5872_, 4, v_diag_5847_);
v___x_5853_ = v_reuseFailAlloc_5872_;
goto v_reusejp_5852_;
}
v_reusejp_5852_:
{
lean_object* v___x_5854_; lean_object* v_r_5855_; 
v___x_5854_ = lean_st_ref_put(v___y_5814_, v___x_5853_);
lean_inc(v___y_5816_);
lean_inc_ref(v___y_5815_);
lean_inc(v___y_5814_);
lean_inc_ref(v___y_5813_);
v_r_5855_ = lean_apply_5(v_x_5811_, v___y_5813_, v___y_5814_, v___y_5815_, v___y_5816_, lean_box(0));
if (lean_ptr_tag(v_r_5855_) == 0)
{
lean_object* v_a_5856_; lean_object* v___x_5858_; uint8_t v_isShared_5859_; uint8_t v_isSharedCheck_5866_; 
v_a_5856_ = lean_ctor_get(v_r_5855_, 0);
v_isSharedCheck_5866_ = !lean_is_exclusive(v_r_5855_);
if (v_isSharedCheck_5866_ == 0)
{
v___x_5858_ = v_r_5855_;
v_isShared_5859_ = v_isSharedCheck_5866_;
goto v_resetjp_5857_;
}
else
{
lean_inc(v_a_5856_);
lean_dec(v_r_5855_);
v___x_5858_ = lean_box(0);
v_isShared_5859_ = v_isSharedCheck_5866_;
goto v_resetjp_5857_;
}
v_resetjp_5857_:
{
lean_object* v___x_5861_; 
lean_inc(v_a_5856_);
if (v_isShared_5859_ == 0)
{
lean_ctor_set_tag(v___x_5858_, 1);
v___x_5861_ = v___x_5858_;
goto v_reusejp_5860_;
}
else
{
lean_object* v_reuseFailAlloc_5865_; 
v_reuseFailAlloc_5865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5865_, 0, v_a_5856_);
v___x_5861_ = v_reuseFailAlloc_5865_;
goto v_reusejp_5860_;
}
v_reusejp_5860_:
{
lean_object* v___y_5862_; uint8_t v___y_5863_; uint8_t v_tag_5864_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___lam__0(v___y_5816_, v_isExporting_5823_, v___x_5839_, v___y_5814_, v___x_5851_, v___x_5861_);
v___y_5862_ = _res.v0;
v___y_5863_ = _res.v1;
}
lean_dec_ref(v___x_5861_);
lean_dec(v___y_5862_);
v_tag_5864_ = 0;
struct lean_results_1 _res = {v_a_5856_, v_tag_5864_};
return _res;
}
}
}
else
{
lean_object* v_a_5867_; lean_object* v___x_5868_; lean_object* v___y_5869_; uint8_t v___y_5870_; uint8_t v_tag_5871_; 
v_a_5867_ = lean_ctor_get(v_r_5855_, 0);
lean_inc(v_a_5867_);
lean_dec_ref_known(v_r_5855_, 1);
v___x_5868_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___lam__0(v___y_5816_, v_isExporting_5823_, v___x_5839_, v___y_5814_, v___x_5851_, v___x_5868_);
v___y_5869_ = _res.v0;
v___y_5870_ = _res.v1;
}
lean_dec(v___y_5869_);
v_tag_5871_ = 1;
struct lean_results_1 _res = {v_a_5867_, v_tag_5871_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___boxed(lean_object* v_x_5880_, lean_object* v_isExporting_5881_, lean_object* v___y_5882_, lean_object* v___y_5883_, lean_object* v___y_5884_, lean_object* v___y_5885_, lean_object* v___y_5886_){
_start:
{
uint8_t v_isExporting_boxed_5887_; lean_object* v_res_5888_; 
v_isExporting_boxed_5887_ = lean_unbox(v_isExporting_5881_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg(v_x_5880_, v_isExporting_boxed_5887_, v___y_5882_, v___y_5883_, v___y_5884_, v___y_5885_);
v_res_5888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5888_, 0, _res.v0);
}
lean_dec(v___y_5885_);
lean_dec_ref(v___y_5884_);
lean_dec(v___y_5883_);
lean_dec_ref(v___y_5882_);
return v_res_5888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___redArg(lean_object* v_x_5889_, uint8_t v_when_5890_, lean_object* v___y_5891_, lean_object* v___y_5892_, lean_object* v___y_5893_, lean_object* v___y_5894_){
_start:
{
if (v_when_5890_ == 0)
{
lean_object* v___x_5896_; 
lean_inc(v___y_5894_);
lean_inc_ref(v___y_5893_);
lean_inc(v___y_5892_);
lean_inc_ref(v___y_5891_);
v___x_5896_ = lean_apply_5(v_x_5889_, v___y_5891_, v___y_5892_, v___y_5893_, v___y_5894_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5896_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5896_);
lean_dec_ref(v___x_5896_);
return _res;
}
else
{
uint8_t v___x_5897_; 
v___x_5897_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg(v_x_5889_, v___x_5897_, v___y_5891_, v___y_5892_, v___y_5893_, v___y_5894_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___redArg___boxed(lean_object* v_x_5900_, lean_object* v_when_5901_, lean_object* v___y_5902_, lean_object* v___y_5903_, lean_object* v___y_5904_, lean_object* v___y_5905_, lean_object* v___y_5906_){
_start:
{
uint8_t v_when_boxed_5907_; lean_object* v_res_5908_; 
v_when_boxed_5907_ = lean_unbox(v_when_5901_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___redArg(v_x_5900_, v_when_boxed_5907_, v___y_5902_, v___y_5903_, v___y_5904_, v___y_5905_);
v_res_5908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5908_, 0, _res.v0);
}
lean_dec(v___y_5905_);
lean_dec_ref(v___y_5904_);
lean_dec(v___y_5903_);
lean_dec_ref(v___y_5902_);
return v_res_5908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_solveDecreasingGoals(lean_object* v_funNames_5909_, lean_object* v_argsPacker_5910_, lean_object* v_decrTactics_5911_, lean_object* v_value_5912_, lean_object* v_a_5913_, lean_object* v_a_5914_, lean_object* v_a_5915_, lean_object* v_a_5916_){
_start:
{
lean_object* v___f_5918_; uint8_t v___x_5919_; 
v___f_5918_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_solveDecreasingGoals___lam__0___boxed), 9, 4);
lean_closure_set(v___f_5918_, 0, v_value_5912_);
lean_closure_set(v___f_5918_, 1, v_decrTactics_5911_);
lean_closure_set(v___f_5918_, 2, v_argsPacker_5910_);
lean_closure_set(v___f_5918_, 3, v_funNames_5909_);
v___x_5919_ = 1;
return l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___redArg(v___f_5918_, v___x_5919_, v_a_5913_, v_a_5914_, v_a_5915_, v_a_5916_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_solveDecreasingGoals___boxed(lean_object* v_funNames_5922_, lean_object* v_argsPacker_5923_, lean_object* v_decrTactics_5924_, lean_object* v_value_5925_, lean_object* v_a_5926_, lean_object* v_a_5927_, lean_object* v_a_5928_, lean_object* v_a_5929_, lean_object* v_a_5930_){
_start:
{
lean_object* v_res_5931_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_solveDecreasingGoals(v_funNames_5922_, v_argsPacker_5923_, v_decrTactics_5924_, v_value_5925_, v_a_5926_, v_a_5927_, v_a_5928_, v_a_5929_);
v_res_5931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5931_, 0, _res.v0);
}
lean_dec(v_a_5929_);
lean_dec_ref(v_a_5928_);
lean_dec(v_a_5927_);
lean_dec_ref(v_a_5926_);
return v_res_5931_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1(lean_object* v_00_u03b1_5932_, lean_object* v_msg_5933_, lean_object* v___y_5934_, lean_object* v___y_5935_, lean_object* v___y_5936_, lean_object* v___y_5937_, lean_object* v___y_5938_, lean_object* v___y_5939_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___redArg(v_msg_5933_, v___y_5934_, v___y_5935_, v___y_5936_, v___y_5937_, v___y_5938_, v___y_5939_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1___boxed(lean_object* v_00_u03b1_5943_, lean_object* v_msg_5944_, lean_object* v___y_5945_, lean_object* v___y_5946_, lean_object* v___y_5947_, lean_object* v___y_5948_, lean_object* v___y_5949_, lean_object* v___y_5950_, lean_object* v___y_5951_){
_start:
{
lean_object* v_res_5952_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1(v_00_u03b1_5943_, v_msg_5944_, v___y_5945_, v___y_5946_, v___y_5947_, v___y_5948_, v___y_5949_, v___y_5950_);
v_res_5952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5952_, 0, _res.v0);
}
lean_dec(v___y_5950_);
lean_dec_ref(v___y_5949_);
lean_dec(v___y_5948_);
lean_dec_ref(v___y_5947_);
lean_dec(v___y_5946_);
lean_dec_ref(v___y_5945_);
return v_res_5952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4(lean_object* v___y_5953_, lean_object* v___y_5954_, lean_object* v___y_5955_, lean_object* v___y_5956_, lean_object* v___y_5957_, lean_object* v___y_5958_, lean_object* v___y_5959_, lean_object* v___y_5960_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___redArg(v___y_5960_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4___boxed(lean_object* v___y_5964_, lean_object* v___y_5965_, lean_object* v___y_5966_, lean_object* v___y_5967_, lean_object* v___y_5968_, lean_object* v___y_5969_, lean_object* v___y_5970_, lean_object* v___y_5971_, lean_object* v___y_5972_){
_start:
{
lean_object* v_res_5973_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3_spec__4(v___y_5964_, v___y_5965_, v___y_5966_, v___y_5967_, v___y_5968_, v___y_5969_, v___y_5970_, v___y_5971_);
v_res_5973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5973_, 0, _res.v0);
}
lean_dec(v___y_5971_);
lean_dec_ref(v___y_5970_);
lean_dec(v___y_5969_);
lean_dec_ref(v___y_5968_);
lean_dec(v___y_5967_);
lean_dec_ref(v___y_5966_);
lean_dec(v___y_5965_);
lean_dec_ref(v___y_5964_);
return v_res_5973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3(lean_object* v_00_u03b1_5974_, lean_object* v_x_5975_, lean_object* v_mkInfoTree_5976_, lean_object* v___y_5977_, lean_object* v___y_5978_, lean_object* v___y_5979_, lean_object* v___y_5980_, lean_object* v___y_5981_, lean_object* v___y_5982_, lean_object* v___y_5983_, lean_object* v___y_5984_){
_start:
{
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___redArg(v_x_5975_, v_mkInfoTree_5976_, v___y_5977_, v___y_5978_, v___y_5979_, v___y_5980_, v___y_5981_, v___y_5982_, v___y_5983_, v___y_5984_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3___boxed(lean_object* v_00_u03b1_5988_, lean_object* v_x_5989_, lean_object* v_mkInfoTree_5990_, lean_object* v___y_5991_, lean_object* v___y_5992_, lean_object* v___y_5993_, lean_object* v___y_5994_, lean_object* v___y_5995_, lean_object* v___y_5996_, lean_object* v___y_5997_, lean_object* v___y_5998_, lean_object* v___y_5999_){
_start:
{
lean_object* v_res_6000_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_WF_solveDecreasingGoals_spec__3(v_00_u03b1_5988_, v_x_5989_, v_mkInfoTree_5990_, v___y_5991_, v___y_5992_, v___y_5993_, v___y_5994_, v___y_5995_, v___y_5996_, v___y_5997_, v___y_5998_);
v_res_6000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6000_, 0, _res.v0);
}
lean_dec(v___y_5998_);
lean_dec_ref(v___y_5997_);
lean_dec(v___y_5996_);
lean_dec_ref(v___y_5995_);
lean_dec(v___y_5994_);
lean_dec_ref(v___y_5993_);
lean_dec(v___y_5992_);
lean_dec_ref(v___y_5991_);
return v_res_6000_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5(lean_object* v_as_6001_, size_t v_i_6002_, size_t v_stop_6003_, lean_object* v_b_6004_, lean_object* v___y_6005_, lean_object* v___y_6006_, lean_object* v___y_6007_, lean_object* v___y_6008_, lean_object* v___y_6009_, lean_object* v___y_6010_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___redArg(v_as_6001_, v_i_6002_, v_stop_6003_, v_b_6004_, v___y_6007_, v___y_6008_, v___y_6009_, v___y_6010_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5___boxed(lean_object* v_as_6014_, lean_object* v_i_6015_, lean_object* v_stop_6016_, lean_object* v_b_6017_, lean_object* v___y_6018_, lean_object* v___y_6019_, lean_object* v___y_6020_, lean_object* v___y_6021_, lean_object* v___y_6022_, lean_object* v___y_6023_, lean_object* v___y_6024_){
_start:
{
size_t v_i_boxed_6025_; size_t v_stop_boxed_6026_; lean_object* v_res_6027_; 
v_i_boxed_6025_ = lean_unbox_usize(v_i_6015_);
lean_dec(v_i_6015_);
v_stop_boxed_6026_ = lean_unbox_usize(v_stop_6016_);
lean_dec(v_stop_6016_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_WF_solveDecreasingGoals_spec__5(v_as_6014_, v_i_boxed_6025_, v_stop_boxed_6026_, v_b_6017_, v___y_6018_, v___y_6019_, v___y_6020_, v___y_6021_, v___y_6022_, v___y_6023_);
v_res_6027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6027_, 0, _res.v0);
}
lean_dec(v___y_6023_);
lean_dec_ref(v___y_6022_);
lean_dec(v___y_6021_);
lean_dec_ref(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec_ref(v___y_6018_);
lean_dec_ref(v_as_6014_);
return v_res_6027_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8(lean_object* v_00_u03b1_6028_, lean_object* v_x_6029_, uint8_t v_when_6030_, lean_object* v___y_6031_, lean_object* v___y_6032_, lean_object* v___y_6033_, lean_object* v___y_6034_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___redArg(v_x_6029_, v_when_6030_, v___y_6031_, v___y_6032_, v___y_6033_, v___y_6034_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8___boxed(lean_object* v_00_u03b1_6038_, lean_object* v_x_6039_, lean_object* v_when_6040_, lean_object* v___y_6041_, lean_object* v___y_6042_, lean_object* v___y_6043_, lean_object* v___y_6044_, lean_object* v___y_6045_){
_start:
{
uint8_t v_when_boxed_6046_; lean_object* v_res_6047_; 
v_when_boxed_6046_ = lean_unbox(v_when_6040_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8(v_00_u03b1_6038_, v_x_6039_, v_when_boxed_6046_, v___y_6041_, v___y_6042_, v___y_6043_, v___y_6044_);
v_res_6047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6047_, 0, _res.v0);
}
lean_dec(v___y_6044_);
lean_dec_ref(v___y_6043_);
lean_dec(v___y_6042_);
lean_dec_ref(v___y_6041_);
return v_res_6047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1(lean_object* v_msgData_6048_, lean_object* v_macroStack_6049_, lean_object* v___y_6050_, lean_object* v___y_6051_, lean_object* v___y_6052_, lean_object* v___y_6053_, lean_object* v___y_6054_, lean_object* v___y_6055_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___redArg(v_msgData_6048_, v_macroStack_6049_, v___y_6054_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1___boxed(lean_object* v_msgData_6059_, lean_object* v_macroStack_6060_, lean_object* v___y_6061_, lean_object* v___y_6062_, lean_object* v___y_6063_, lean_object* v___y_6064_, lean_object* v___y_6065_, lean_object* v___y_6066_, lean_object* v___y_6067_){
_start:
{
lean_object* v_res_6068_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_WF_solveDecreasingGoals_spec__1_spec__1(v_msgData_6059_, v_macroStack_6060_, v___y_6061_, v___y_6062_, v___y_6063_, v___y_6064_, v___y_6065_, v___y_6066_);
v_res_6068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6068_, 0, _res.v0);
}
lean_dec(v___y_6066_);
lean_dec_ref(v___y_6065_);
lean_dec(v___y_6064_);
lean_dec_ref(v___y_6063_);
lean_dec(v___y_6062_);
lean_dec_ref(v___y_6061_);
return v_res_6068_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__13(lean_object* v_00_u03b2_6069_){
_start:
{
lean_object* v___x_6070_; 
v___x_6070_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__5);
return v___x_6070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10(lean_object* v_00_u03b1_6071_, lean_object* v_x_6072_, uint8_t v_isExporting_6073_, lean_object* v___y_6074_, lean_object* v___y_6075_, lean_object* v___y_6076_, lean_object* v___y_6077_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg(v_x_6072_, v_isExporting_6073_, v___y_6074_, v___y_6075_, v___y_6076_, v___y_6077_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___boxed(lean_object* v_00_u03b1_6081_, lean_object* v_x_6082_, lean_object* v_isExporting_6083_, lean_object* v___y_6084_, lean_object* v___y_6085_, lean_object* v___y_6086_, lean_object* v___y_6087_, lean_object* v___y_6088_){
_start:
{
uint8_t v_isExporting_boxed_6089_; lean_object* v_res_6090_; 
v_isExporting_boxed_6089_ = lean_unbox(v_isExporting_6083_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10(v_00_u03b1_6081_, v_x_6082_, v_isExporting_boxed_6089_, v___y_6084_, v___y_6085_, v___y_6086_, v___y_6087_);
v_res_6090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6090_, 0, _res.v0);
}
lean_dec(v___y_6087_);
lean_dec_ref(v___y_6086_);
lean_dec(v___y_6085_);
lean_dec_ref(v___y_6084_);
return v_res_6090_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12_spec__13(lean_object* v_00_u03b2_6091_){
_start:
{
lean_object* v___x_6092_; 
v___x_6092_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2);
return v___x_6092_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12___redArg(){
_start:
{
lean_object* v___x_6094_; 
v___x_6094_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2);
return v___x_6094_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12___redArg___boxed(lean_object* v___dummy_6095_){
_start:
{
lean_object* v_res_6096_; 
v_res_6096_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12___redArg();
return v_res_6096_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10_spec__12(lean_object* v_00_u03b2_6097_){
_start:
{
lean_object* v___x_6098_; 
v___x_6098_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_solveDecreasingGoals_spec__8_spec__10___redArg___closed__2);
return v___x_6098_;
}
}
static lean_object* _init_l_Lean_Elab_WF_isNatLtWF___closed__5(void){
_start:
{
lean_object* v___x_6107_; lean_object* v___x_6108_; lean_object* v___x_6109_; 
v___x_6107_ = lean_box(0);
v___x_6108_ = ((lean_object*)(l_Lean_Elab_WF_isNatLtWF___closed__4));
v___x_6109_ = l_Lean_mkConst(v___x_6108_, v___x_6107_);
return v___x_6109_;
}
}
static lean_object* _init_l_Lean_Elab_WF_isNatLtWF___closed__8(void){
_start:
{
lean_object* v___x_6114_; lean_object* v___x_6115_; lean_object* v___x_6116_; 
v___x_6114_ = lean_box(0);
v___x_6115_ = ((lean_object*)(l_Lean_Elab_WF_isNatLtWF___closed__7));
v___x_6116_ = l_Lean_mkConst(v___x_6115_, v___x_6114_);
return v___x_6116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_isNatLtWF(lean_object* v_wfRel_6117_, lean_object* v_a_6118_, lean_object* v_a_6119_, lean_object* v_a_6120_, lean_object* v_a_6121_){
_start:
{
lean_object* v___y_6126_; uint8_t v___y_6127_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_wfRel_6117_, v_a_6119_);
v___y_6126_ = _res.v0;
v___y_6127_ = _res.v1;
}
if (v___y_6127_ == 0)
{
lean_object* v___x_6128_; uint8_t v___x_6129_; 
v___x_6128_ = l_Lean_Expr_cleanupAnnotations(v___y_6126_);
lean_dec(v___y_6126_);
v___x_6129_ = l_Lean_Expr_isApp(v___x_6128_);
if (v___x_6129_ == 0)
{
lean_dec_ref(v___x_6128_);
goto v___jp_6123_;
}
else
{
lean_object* v___x_6130_; uint8_t v___x_6131_; 
v___x_6130_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6128_);
v___x_6131_ = l_Lean_Expr_isApp(v___x_6130_);
if (v___x_6131_ == 0)
{
lean_dec_ref(v___x_6130_);
lean_dec_ref(v___x_6128_);
goto v___jp_6123_;
}
else
{
lean_object* v___x_6132_; uint8_t v___x_6133_; 
v___x_6132_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6130_);
v___x_6133_ = l_Lean_Expr_isApp(v___x_6132_);
if (v___x_6133_ == 0)
{
lean_dec_ref(v___x_6132_);
lean_dec_ref(v___x_6130_);
lean_dec_ref(v___x_6128_);
goto v___jp_6123_;
}
else
{
lean_object* v___x_6134_; uint8_t v___x_6135_; 
v___x_6134_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6132_);
v___x_6135_ = l_Lean_Expr_isApp(v___x_6134_);
if (v___x_6135_ == 0)
{
lean_dec_ref(v___x_6134_);
lean_dec_ref(v___x_6132_);
lean_dec_ref(v___x_6130_);
lean_dec_ref(v___x_6128_);
goto v___jp_6123_;
}
else
{
lean_object* v___x_6136_; lean_object* v___x_6137_; uint8_t v___x_6138_; 
v___x_6136_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6134_);
lean_dec_ref(v___x_6134_);
v___x_6137_ = ((lean_object*)(l_Lean_Elab_WF_isNatLtWF___closed__2));
v___x_6138_ = l_Lean_Expr_isConstOf(v___x_6136_, v___x_6137_);
lean_dec_ref(v___x_6136_);
if (v___x_6138_ == 0)
{
lean_dec_ref(v___x_6132_);
lean_dec_ref(v___x_6130_);
lean_dec_ref(v___x_6128_);
goto v___jp_6123_;
}
else
{
lean_object* v_arg_6139_; lean_object* v_arg_6140_; lean_object* v_arg_6141_; lean_object* v___x_6142_; lean_object* v___y_6143_; uint8_t v___y_6144_; 
v_arg_6139_ = lean_ctor_get(v___x_6128_, 1);
lean_inc_ref(v_arg_6139_);
lean_dec_ref(v___x_6128_);
v_arg_6140_ = lean_ctor_get(v___x_6130_, 1);
lean_inc_ref(v_arg_6140_);
lean_dec_ref(v___x_6130_);
v_arg_6141_ = lean_ctor_get(v___x_6132_, 1);
lean_inc_ref(v_arg_6141_);
lean_dec_ref(v___x_6132_);
v___x_6142_ = lean_obj_once(&l_Lean_Elab_WF_isNatLtWF___closed__5, &l_Lean_Elab_WF_isNatLtWF___closed__5_once, _init_l_Lean_Elab_WF_isNatLtWF___closed__5);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_arg_6141_, v___x_6142_, v_a_6118_, v_a_6119_, v_a_6120_, v_a_6121_);
v___y_6143_ = _res.v0;
v___y_6144_ = _res.v1;
}
if (v___y_6144_ == 0)
{
uint8_t v___x_6145_; 
v___x_6145_ = lean_unbox(v___y_6143_);
lean_dec(v___y_6143_);
if (v___x_6145_ == 0)
{
lean_object* v___x_6146_; uint8_t v_tag_6147_; 
lean_dec_ref(v_arg_6140_);
lean_dec_ref(v_arg_6139_);
v___x_6146_ = lean_box(0);
v_tag_6147_ = 0;
struct lean_results_1 _res = {v___x_6146_, v_tag_6147_};
return _res;
}
else
{
lean_object* v___x_6148_; lean_object* v___y_6149_; uint8_t v___y_6150_; 
v___x_6148_ = lean_obj_once(&l_Lean_Elab_WF_isNatLtWF___closed__8, &l_Lean_Elab_WF_isNatLtWF___closed__8_once, _init_l_Lean_Elab_WF_isNatLtWF___closed__8);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_arg_6139_, v___x_6148_, v_a_6118_, v_a_6119_, v_a_6120_, v_a_6121_);
v___y_6149_ = _res.v0;
v___y_6150_ = _res.v1;
}
if (v___y_6150_ == 0)
{
uint8_t v___x_6151_; 
v___x_6151_ = lean_unbox(v___y_6149_);
lean_dec(v___y_6149_);
if (v___x_6151_ == 0)
{
lean_object* v___x_6152_; uint8_t v_tag_6153_; 
lean_dec_ref(v_arg_6140_);
v___x_6152_ = lean_box(0);
v_tag_6153_ = 0;
struct lean_results_1 _res = {v___x_6152_, v_tag_6153_};
return _res;
}
else
{
lean_object* v___x_6154_; uint8_t v_tag_6155_; 
v___x_6154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6154_, 0, v_arg_6140_);
v_tag_6155_ = 0;
struct lean_results_1 _res = {v___x_6154_, v_tag_6155_};
return _res;
}
}
else
{
uint8_t v_tag_6156_; 
lean_dec_ref(v_arg_6140_);
v_tag_6156_ = 1;
struct lean_results_1 _res = {v___y_6149_, v_tag_6156_};
return _res;
}
}
}
else
{
uint8_t v_tag_6157_; 
lean_dec_ref(v_arg_6140_);
lean_dec_ref(v_arg_6139_);
v_tag_6157_ = 1;
struct lean_results_1 _res = {v___y_6143_, v_tag_6157_};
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
uint8_t v_tag_6158_; 
v_tag_6158_ = 1;
struct lean_results_1 _res = {v___y_6126_, v_tag_6158_};
return _res;
}
v___jp_6123_:
{
lean_object* v___x_6124_; uint8_t v_tag_6125_; 
v___x_6124_ = lean_box(0);
v_tag_6125_ = 0;
struct lean_results_1 _res = {v___x_6124_, v_tag_6125_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_isNatLtWF___boxed(lean_object* v_wfRel_6159_, lean_object* v_a_6160_, lean_object* v_a_6161_, lean_object* v_a_6162_, lean_object* v_a_6163_, lean_object* v_a_6164_){
_start:
{
lean_object* v_res_6165_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_isNatLtWF(v_wfRel_6159_, v_a_6160_, v_a_6161_, v_a_6162_, v_a_6163_);
v_res_6165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6165_, 0, _res.v0);
}
lean_dec(v_a_6163_);
lean_dec_ref(v_a_6162_);
lean_dec(v_a_6161_);
lean_dec_ref(v_a_6160_);
return v_res_6165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___redArg(lean_object* v_type_6166_, lean_object* v_maxFVars_x3f_6167_, lean_object* v_k_6168_, uint8_t v_cleanupAnnotations_6169_, uint8_t v_whnfType_6170_, lean_object* v___y_6171_, lean_object* v___y_6172_, lean_object* v___y_6173_, lean_object* v___y_6174_, lean_object* v___y_6175_, lean_object* v___y_6176_){
_start:
{
lean_object* v___f_6178_; lean_object* v___y_6179_; uint8_t v___y_6180_; 
lean_inc(v___y_6172_);
lean_inc_ref(v___y_6171_);
v___f_6178_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn_spec__1___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_6178_, 0, v_k_6168_);
lean_closure_set(v___f_6178_, 1, v___y_6171_);
lean_closure_set(v___f_6178_, 2, v___y_6172_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_6166_, v_maxFVars_x3f_6167_, v___f_6178_, v_cleanupAnnotations_6169_, v_whnfType_6170_, v___y_6173_, v___y_6174_, v___y_6175_, v___y_6176_);
v___y_6179_ = _res.v0;
v___y_6180_ = _res.v1;
}
if (v___y_6180_ == 0)
{
struct lean_results_1 _res = {v___y_6179_, v___y_6180_};
return _res;
}
else
{
uint8_t v_tag_6181_; 
v_tag_6181_ = 1;
struct lean_results_1 _res = {v___y_6179_, v_tag_6181_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___redArg___boxed(lean_object* v_type_6182_, lean_object* v_maxFVars_x3f_6183_, lean_object* v_k_6184_, lean_object* v_cleanupAnnotations_6185_, lean_object* v_whnfType_6186_, lean_object* v___y_6187_, lean_object* v___y_6188_, lean_object* v___y_6189_, lean_object* v___y_6190_, lean_object* v___y_6191_, lean_object* v___y_6192_, lean_object* v___y_6193_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_6194_; uint8_t v_whnfType_boxed_6195_; lean_object* v_res_6196_; 
v_cleanupAnnotations_boxed_6194_ = lean_unbox(v_cleanupAnnotations_6185_);
v_whnfType_boxed_6195_ = lean_unbox(v_whnfType_6186_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___redArg(v_type_6182_, v_maxFVars_x3f_6183_, v_k_6184_, v_cleanupAnnotations_boxed_6194_, v_whnfType_boxed_6195_, v___y_6187_, v___y_6188_, v___y_6189_, v___y_6190_, v___y_6191_, v___y_6192_);
v_res_6196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6196_, 0, _res.v0);
}
lean_dec(v___y_6192_);
lean_dec_ref(v___y_6191_);
lean_dec(v___y_6190_);
lean_dec_ref(v___y_6189_);
lean_dec(v___y_6188_);
lean_dec_ref(v___y_6187_);
return v_res_6196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0(lean_object* v_00_u03b1_6197_, lean_object* v_type_6198_, lean_object* v_maxFVars_x3f_6199_, lean_object* v_k_6200_, uint8_t v_cleanupAnnotations_6201_, uint8_t v_whnfType_6202_, lean_object* v___y_6203_, lean_object* v___y_6204_, lean_object* v___y_6205_, lean_object* v___y_6206_, lean_object* v___y_6207_, lean_object* v___y_6208_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___redArg(v_type_6198_, v_maxFVars_x3f_6199_, v_k_6200_, v_cleanupAnnotations_6201_, v_whnfType_6202_, v___y_6203_, v___y_6204_, v___y_6205_, v___y_6206_, v___y_6207_, v___y_6208_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___boxed(lean_object* v_00_u03b1_6212_, lean_object* v_type_6213_, lean_object* v_maxFVars_x3f_6214_, lean_object* v_k_6215_, lean_object* v_cleanupAnnotations_6216_, lean_object* v_whnfType_6217_, lean_object* v___y_6218_, lean_object* v___y_6219_, lean_object* v___y_6220_, lean_object* v___y_6221_, lean_object* v___y_6222_, lean_object* v___y_6223_, lean_object* v___y_6224_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_6225_; uint8_t v_whnfType_boxed_6226_; lean_object* v_res_6227_; 
v_cleanupAnnotations_boxed_6225_ = lean_unbox(v_cleanupAnnotations_6216_);
v_whnfType_boxed_6226_ = lean_unbox(v_whnfType_6217_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0(v_00_u03b1_6212_, v_type_6213_, v_maxFVars_x3f_6214_, v_k_6215_, v_cleanupAnnotations_boxed_6225_, v_whnfType_boxed_6226_, v___y_6218_, v___y_6219_, v___y_6220_, v___y_6221_, v___y_6222_, v___y_6223_);
v_res_6227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6227_, 0, _res.v0);
}
lean_dec(v___y_6223_);
lean_dec_ref(v___y_6222_);
lean_dec(v___y_6221_);
lean_dec_ref(v___y_6220_);
lean_dec(v___y_6219_);
lean_dec_ref(v___y_6218_);
return v_res_6227_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___redArg(lean_object* v_lctx_6228_, lean_object* v_x_6229_, lean_object* v___y_6230_, lean_object* v___y_6231_, lean_object* v___y_6232_, lean_object* v___y_6233_, lean_object* v___y_6234_, lean_object* v___y_6235_){
_start:
{
lean_object* v_keyedConfig_6237_; uint8_t v_trackZetaDelta_6238_; lean_object* v_zetaDeltaSet_6239_; lean_object* v_localInstances_6240_; lean_object* v_defEqCtx_x3f_6241_; lean_object* v_synthPendingDepth_6242_; lean_object* v_customCanUnfoldPredicate_x3f_6243_; uint8_t v_univApprox_6244_; uint8_t v_inTypeClassResolution_6245_; uint8_t v_cacheInferType_6246_; lean_object* v___x_6247_; lean_object* v___x_6248_; 
v_keyedConfig_6237_ = lean_ctor_get(v___y_6232_, 0);
v_trackZetaDelta_6238_ = lean_ctor_get_uint8(v___y_6232_, sizeof(void*)*7);
v_zetaDeltaSet_6239_ = lean_ctor_get(v___y_6232_, 1);
v_localInstances_6240_ = lean_ctor_get(v___y_6232_, 3);
v_defEqCtx_x3f_6241_ = lean_ctor_get(v___y_6232_, 4);
v_synthPendingDepth_6242_ = lean_ctor_get(v___y_6232_, 5);
v_customCanUnfoldPredicate_x3f_6243_ = lean_ctor_get(v___y_6232_, 6);
v_univApprox_6244_ = lean_ctor_get_uint8(v___y_6232_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6245_ = lean_ctor_get_uint8(v___y_6232_, sizeof(void*)*7 + 2);
v_cacheInferType_6246_ = lean_ctor_get_uint8(v___y_6232_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_6243_);
lean_inc(v_synthPendingDepth_6242_);
lean_inc(v_defEqCtx_x3f_6241_);
lean_inc_ref(v_localInstances_6240_);
lean_inc(v_zetaDeltaSet_6239_);
lean_inc_ref(v_keyedConfig_6237_);
v___x_6247_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6247_, 0, v_keyedConfig_6237_);
lean_ctor_set(v___x_6247_, 1, v_zetaDeltaSet_6239_);
lean_ctor_set(v___x_6247_, 2, v_lctx_6228_);
lean_ctor_set(v___x_6247_, 3, v_localInstances_6240_);
lean_ctor_set(v___x_6247_, 4, v_defEqCtx_x3f_6241_);
lean_ctor_set(v___x_6247_, 5, v_synthPendingDepth_6242_);
lean_ctor_set(v___x_6247_, 6, v_customCanUnfoldPredicate_x3f_6243_);
lean_ctor_set_uint8(v___x_6247_, sizeof(void*)*7, v_trackZetaDelta_6238_);
lean_ctor_set_uint8(v___x_6247_, sizeof(void*)*7 + 1, v_univApprox_6244_);
lean_ctor_set_uint8(v___x_6247_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6245_);
lean_ctor_set_uint8(v___x_6247_, sizeof(void*)*7 + 3, v_cacheInferType_6246_);
lean_inc(v___y_6235_);
lean_inc_ref(v___y_6234_);
lean_inc(v___y_6233_);
lean_inc(v___y_6231_);
lean_inc_ref(v___y_6230_);
v___x_6248_ = lean_apply_7(v_x_6229_, v___y_6230_, v___y_6231_, v___x_6247_, v___y_6233_, v___y_6234_, v___y_6235_, lean_box(0));
if (lean_ptr_tag(v___x_6248_) == 0)
{
lean_object* v_a_6249_; uint8_t v_tag_6250_; 
v_a_6249_ = lean_ctor_get(v___x_6248_, 0);
lean_inc(v_a_6249_);
lean_dec_ref_known(v___x_6248_, 1);
v_tag_6250_ = 0;
struct lean_results_1 _res = {v_a_6249_, v_tag_6250_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_6248_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_6248_);
lean_dec_ref(v___x_6248_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___redArg___boxed(lean_object* v_lctx_6251_, lean_object* v_x_6252_, lean_object* v___y_6253_, lean_object* v___y_6254_, lean_object* v___y_6255_, lean_object* v___y_6256_, lean_object* v___y_6257_, lean_object* v___y_6258_, lean_object* v___y_6259_){
_start:
{
lean_object* v_res_6260_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___redArg(v_lctx_6251_, v_x_6252_, v___y_6253_, v___y_6254_, v___y_6255_, v___y_6256_, v___y_6257_, v___y_6258_);
v_res_6260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6260_, 0, _res.v0);
}
lean_dec(v___y_6258_);
lean_dec_ref(v___y_6257_);
lean_dec(v___y_6256_);
lean_dec_ref(v___y_6255_);
lean_dec(v___y_6254_);
lean_dec_ref(v___y_6253_);
return v_res_6260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1(lean_object* v_00_u03b1_6261_, lean_object* v_lctx_6262_, lean_object* v_x_6263_, lean_object* v___y_6264_, lean_object* v___y_6265_, lean_object* v___y_6266_, lean_object* v___y_6267_, lean_object* v___y_6268_, lean_object* v___y_6269_){
_start:
{
return l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___redArg(v_lctx_6262_, v_x_6263_, v___y_6264_, v___y_6265_, v___y_6266_, v___y_6267_, v___y_6268_, v___y_6269_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___boxed(lean_object* v_00_u03b1_6273_, lean_object* v_lctx_6274_, lean_object* v_x_6275_, lean_object* v___y_6276_, lean_object* v___y_6277_, lean_object* v___y_6278_, lean_object* v___y_6279_, lean_object* v___y_6280_, lean_object* v___y_6281_, lean_object* v___y_6282_){
_start:
{
lean_object* v_res_6283_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1(v_00_u03b1_6273_, v_lctx_6274_, v_x_6275_, v___y_6276_, v___y_6277_, v___y_6278_, v___y_6279_, v___y_6280_, v___y_6281_);
v_res_6283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6283_, 0, _res.v0);
}
lean_dec(v___y_6281_);
lean_dec_ref(v___y_6280_);
lean_dec(v___y_6279_);
lean_dec_ref(v___y_6278_);
lean_dec(v___y_6277_);
lean_dec_ref(v___y_6276_);
return v_res_6283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix___lam__0(lean_object* v_prefixArgs_6284_, lean_object* v_declName_6285_, lean_object* v_x_6286_, lean_object* v_F_6287_, lean_object* v_val_6288_, lean_object* v___y_6289_, lean_object* v___y_6290_, lean_object* v___y_6291_, lean_object* v___y_6292_, lean_object* v___y_6293_, lean_object* v___y_6294_){
_start:
{
lean_object* v___x_6296_; lean_object* v___x_6297_; 
v___x_6296_ = lean_array_get_size(v_prefixArgs_6284_);
v___x_6297_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_replaceRecApps___boxed), 11, 2);
lean_closure_set(v___x_6297_, 0, v_declName_6285_);
lean_closure_set(v___x_6297_, 1, v___x_6296_);
return l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processPSigmaCasesOn(v_x_6286_, v_F_6287_, v_val_6288_, v___x_6297_, v___y_6289_, v___y_6290_, v___y_6291_, v___y_6292_, v___y_6293_, v___y_6294_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___lam__0___boxed(lean_object* v_prefixArgs_6300_, lean_object* v_declName_6301_, lean_object* v_x_6302_, lean_object* v_F_6303_, lean_object* v_val_6304_, lean_object* v___y_6305_, lean_object* v___y_6306_, lean_object* v___y_6307_, lean_object* v___y_6308_, lean_object* v___y_6309_, lean_object* v___y_6310_, lean_object* v___y_6311_){
_start:
{
lean_object* v_res_6312_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkFix___lam__0(v_prefixArgs_6300_, v_declName_6301_, v_x_6302_, v_F_6303_, v_val_6304_, v___y_6305_, v___y_6306_, v___y_6307_, v___y_6308_, v___y_6309_, v___y_6310_);
v_res_6312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6312_, 0, _res.v0);
}
lean_dec(v___y_6310_);
lean_dec_ref(v___y_6309_);
lean_dec(v___y_6308_);
lean_dec_ref(v___y_6307_);
lean_dec(v___y_6306_);
lean_dec_ref(v___y_6305_);
lean_dec_ref(v_prefixArgs_6300_);
return v_res_6312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix___lam__1(lean_object* v___x_6332_, lean_object* v___x_6333_, lean_object* v_wfRel_6334_, lean_object* v_x_6335_, lean_object* v_type_6336_, lean_object* v___y_6337_, lean_object* v___y_6338_, lean_object* v___y_6339_, lean_object* v___y_6340_, lean_object* v___y_6341_, lean_object* v___y_6342_){
_start:
{
lean_object* v___x_6344_; lean_object* v___x_6345_; lean_object* v___x_6346_; lean_object* v___y_6347_; uint8_t v___y_6348_; 
v___x_6344_ = lean_unsigned_to_nat(0u);
v___x_6345_ = lean_array_get_borrowed(v___x_6332_, v_x_6335_, v___x_6344_);
v___x_6346_ = l_Lean_Expr_fvarId_x21(v___x_6345_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_6346_, v___y_6339_, v___y_6341_, v___y_6342_);
v___y_6347_ = _res.v0;
v___y_6348_ = _res.v1;
}
if (v___y_6348_ == 0)
{
lean_object* v___x_6349_; 
lean_inc(v___x_6345_);
v___x_6349_ = lean_infer_type(v___x_6345_, v___y_6339_, v___y_6340_, v___y_6341_, v___y_6342_);
if (lean_ptr_tag(v___x_6349_) == 0)
{
lean_object* v_a_6350_; lean_object* v___y_6351_; uint8_t v___y_6352_; 
v_a_6350_ = lean_ctor_get(v___x_6349_, 0);
lean_inc_n(v_a_6350_, 2);
lean_dec_ref_known(v___x_6349_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_6350_, v___y_6339_, v___y_6340_, v___y_6341_, v___y_6342_);
v___y_6351_ = _res.v0;
v___y_6352_ = _res.v1;
}
if (v___y_6352_ == 0)
{
lean_object* v___y_6353_; uint8_t v___y_6354_; 
lean_inc_ref(v_type_6336_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_type_6336_, v___y_6339_, v___y_6340_, v___y_6341_, v___y_6342_);
v___y_6353_ = _res.v0;
v___y_6354_ = _res.v1;
}
if (v___y_6354_ == 0)
{
lean_object* v___x_6355_; lean_object* v___x_6356_; uint8_t v___x_6357_; uint8_t v___x_6358_; uint8_t v___x_6359_; lean_object* v___y_6360_; uint8_t v___y_6361_; 
v___x_6355_ = lean_mk_empty_array_with_capacity(v___x_6333_);
lean_inc(v___x_6345_);
lean_inc_ref(v___x_6355_);
v___x_6356_ = lean_array_push(v___x_6355_, v___x_6345_);
v___x_6357_ = 0;
v___x_6358_ = 1;
v___x_6359_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_6356_, v_type_6336_, v___x_6357_, v___x_6358_, v___x_6357_, v___x_6358_, v___x_6359_, v___y_6339_, v___y_6340_, v___y_6341_, v___y_6342_);
v___y_6360_ = _res.v0;
v___y_6361_ = _res.v1;
}
lean_dec_ref(v___x_6356_);
if (v___y_6361_ == 0)
{
lean_object* v___y_6362_; uint8_t v___y_6363_; 
lean_inc_ref(v_wfRel_6334_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_isNatLtWF(v_wfRel_6334_, v___y_6339_, v___y_6340_, v___y_6341_, v___y_6342_);
v___y_6362_ = _res.v0;
v___y_6363_ = _res.v1;
}
if (v___y_6363_ == 0)
{
if (lean_obj_tag(v___y_6362_) == 1)
{
lean_object* v_val_6364_; lean_object* v___x_6365_; lean_object* v___x_6366_; lean_object* v___x_6367_; lean_object* v___x_6368_; lean_object* v___x_6369_; lean_object* v___x_6370_; lean_object* v___x_6371_; uint8_t v_tag_6372_; 
lean_dec_ref(v___x_6355_);
lean_dec_ref(v_wfRel_6334_);
lean_dec(v___x_6333_);
v_val_6364_ = lean_ctor_get(v___y_6362_, 0);
lean_inc(v_val_6364_);
lean_dec_ref_known(v___y_6362_, 1);
v___x_6365_ = ((lean_object*)(l_Lean_Elab_WF_mkFix___lam__1___closed__2));
v___x_6366_ = lean_box(0);
v___x_6367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6367_, 0, v___y_6353_);
lean_ctor_set(v___x_6367_, 1, v___x_6366_);
v___x_6368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6368_, 0, v___y_6351_);
lean_ctor_set(v___x_6368_, 1, v___x_6367_);
v___x_6369_ = l_Lean_mkConst(v___x_6365_, v___x_6368_);
v___x_6370_ = l_Lean_mkApp3(v___x_6369_, v_a_6350_, v___y_6360_, v_val_6364_);
v___x_6371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6371_, 0, v___x_6370_);
lean_ctor_set(v___x_6371_, 1, v___y_6347_);
v_tag_6372_ = 0;
struct lean_results_1 _res = {v___x_6371_, v_tag_6372_};
return _res;
}
else
{
lean_object* v___x_6373_; lean_object* v___x_6374_; lean_object* v___x_6375_; lean_object* v___x_6376_; lean_object* v___x_6377_; lean_object* v___x_6378_; lean_object* v___x_6379_; lean_object* v___x_6380_; lean_object* v___x_6381_; lean_object* v___y_6382_; uint8_t v___y_6383_; 
lean_dec(v___y_6362_);
v___x_6373_ = ((lean_object*)(l_Lean_Elab_WF_mkFix___lam__1___closed__4));
v___x_6374_ = lean_box(0);
lean_inc(v___y_6351_);
v___x_6375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6375_, 0, v___y_6351_);
lean_ctor_set(v___x_6375_, 1, v___x_6374_);
v___x_6376_ = l_Lean_mkConst(v___x_6373_, v___x_6375_);
lean_inc_ref(v_wfRel_6334_);
lean_inc(v_a_6350_);
v___x_6377_ = l_Lean_mkAppB(v___x_6376_, v_a_6350_, v_wfRel_6334_);
v___x_6378_ = ((lean_object*)(l_Lean_Elab_WF_mkFix___lam__1___closed__5));
v___x_6379_ = l_Lean_mkProj(v___x_6378_, v___x_6333_, v_wfRel_6334_);
v___x_6380_ = ((lean_object*)(l_Lean_Elab_WF_mkFix___lam__1___closed__7));
v___x_6381_ = lean_array_push(v___x_6355_, v___x_6379_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_6380_, v___x_6381_, v___y_6339_, v___y_6340_, v___y_6341_, v___y_6342_);
v___y_6382_ = _res.v0;
v___y_6383_ = _res.v1;
}
if (v___y_6383_ == 0)
{
lean_object* v___x_6384_; lean_object* v___x_6385_; lean_object* v___x_6386_; lean_object* v___x_6387_; lean_object* v___x_6388_; lean_object* v___x_6389_; uint8_t v_tag_6390_; 
v___x_6384_ = ((lean_object*)(l_Lean_Elab_WF_mkFix___lam__1___closed__8));
v___x_6385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6385_, 0, v___y_6353_);
lean_ctor_set(v___x_6385_, 1, v___x_6374_);
v___x_6386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6386_, 0, v___y_6351_);
lean_ctor_set(v___x_6386_, 1, v___x_6385_);
v___x_6387_ = l_Lean_mkConst(v___x_6384_, v___x_6386_);
v___x_6388_ = l_Lean_mkApp4(v___x_6387_, v_a_6350_, v___y_6360_, v___x_6377_, v___y_6382_);
v___x_6389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6389_, 0, v___x_6388_);
lean_ctor_set(v___x_6389_, 1, v___y_6347_);
v_tag_6390_ = 0;
struct lean_results_1 _res = {v___x_6389_, v_tag_6390_};
return _res;
}
else
{
uint8_t v_tag_6391_; 
lean_dec_ref(v___x_6377_);
lean_dec(v___y_6360_);
lean_dec(v___y_6353_);
lean_dec(v___y_6351_);
lean_dec(v_a_6350_);
lean_dec(v___y_6347_);
v_tag_6391_ = 1;
struct lean_results_1 _res = {v___y_6382_, v_tag_6391_};
return _res;
}
}
}
else
{
uint8_t v_tag_6392_; 
lean_dec(v___y_6360_);
lean_dec_ref(v___x_6355_);
lean_dec(v___y_6353_);
lean_dec(v___y_6351_);
lean_dec(v_a_6350_);
lean_dec(v___y_6347_);
lean_dec_ref(v_wfRel_6334_);
lean_dec(v___x_6333_);
v_tag_6392_ = 1;
struct lean_results_1 _res = {v___y_6362_, v_tag_6392_};
return _res;
}
}
else
{
uint8_t v_tag_6393_; 
lean_dec_ref(v___x_6355_);
lean_dec(v___y_6353_);
lean_dec(v___y_6351_);
lean_dec(v_a_6350_);
lean_dec(v___y_6347_);
lean_dec_ref(v_wfRel_6334_);
lean_dec(v___x_6333_);
v_tag_6393_ = 1;
struct lean_results_1 _res = {v___y_6360_, v_tag_6393_};
return _res;
}
}
else
{
uint8_t v_tag_6394_; 
lean_dec(v___y_6351_);
lean_dec(v_a_6350_);
lean_dec(v___y_6347_);
lean_dec_ref(v_type_6336_);
lean_dec_ref(v_wfRel_6334_);
lean_dec(v___x_6333_);
v_tag_6394_ = 1;
struct lean_results_1 _res = {v___y_6353_, v_tag_6394_};
return _res;
}
}
else
{
uint8_t v_tag_6395_; 
lean_dec(v_a_6350_);
lean_dec(v___y_6347_);
lean_dec_ref(v_type_6336_);
lean_dec_ref(v_wfRel_6334_);
lean_dec(v___x_6333_);
v_tag_6395_ = 1;
struct lean_results_1 _res = {v___y_6351_, v_tag_6395_};
return _res;
}
}
else
{
lean_object* v_a_6396_; uint8_t v_tag_6397_; 
lean_dec(v___y_6347_);
lean_dec_ref(v_type_6336_);
lean_dec_ref(v_wfRel_6334_);
lean_dec(v___x_6333_);
v_a_6396_ = lean_ctor_get(v___x_6349_, 0);
lean_inc(v_a_6396_);
lean_dec_ref_known(v___x_6349_, 1);
v_tag_6397_ = 1;
struct lean_results_1 _res = {v_a_6396_, v_tag_6397_};
return _res;
}
}
else
{
uint8_t v_tag_6398_; 
lean_dec_ref(v_type_6336_);
lean_dec_ref(v_wfRel_6334_);
lean_dec(v___x_6333_);
v_tag_6398_ = 1;
struct lean_results_1 _res = {v___y_6347_, v_tag_6398_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___lam__1___boxed(lean_object* v___x_6399_, lean_object* v___x_6400_, lean_object* v_wfRel_6401_, lean_object* v_x_6402_, lean_object* v_type_6403_, lean_object* v___y_6404_, lean_object* v___y_6405_, lean_object* v___y_6406_, lean_object* v___y_6407_, lean_object* v___y_6408_, lean_object* v___y_6409_, lean_object* v___y_6410_){
_start:
{
lean_object* v_res_6411_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkFix___lam__1(v___x_6399_, v___x_6400_, v_wfRel_6401_, v_x_6402_, v_type_6403_, v___y_6404_, v___y_6405_, v___y_6406_, v___y_6407_, v___y_6408_, v___y_6409_);
v_res_6411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6411_, 0, _res.v0);
}
lean_dec(v___y_6409_);
lean_dec_ref(v___y_6408_);
lean_dec(v___y_6407_);
lean_dec_ref(v___y_6406_);
lean_dec(v___y_6405_);
lean_dec_ref(v___y_6404_);
lean_dec_ref(v_x_6402_);
lean_dec_ref(v___x_6399_);
return v_res_6411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix___lam__2(lean_object* v___x_6412_, lean_object* v___x_6413_, lean_object* v___x_6414_, lean_object* v___f_6415_, lean_object* v_funNames_6416_, lean_object* v_argsPacker_6417_, lean_object* v_decrTactics_6418_, uint8_t v___x_6419_, lean_object* v_fst_6420_, lean_object* v_prefixArgs_6421_, lean_object* v___y_6422_, lean_object* v___y_6423_, lean_object* v___y_6424_, lean_object* v___y_6425_, lean_object* v___y_6426_, lean_object* v___y_6427_){
_start:
{
lean_object* v___y_6429_; uint8_t v___y_6430_; 
lean_inc_ref(v___x_6413_);
lean_inc_ref(v___x_6412_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_processSumCasesOn(v___x_6412_, v___x_6413_, v___x_6414_, v___f_6415_, v___y_6422_, v___y_6423_, v___y_6424_, v___y_6425_, v___y_6426_, v___y_6427_);
v___y_6429_ = _res.v0;
v___y_6430_ = _res.v1;
}
if (v___y_6430_ == 0)
{
lean_object* v___y_6431_; uint8_t v___y_6432_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_solveDecreasingGoals(v_funNames_6416_, v_argsPacker_6417_, v_decrTactics_6418_, v___y_6429_, v___y_6424_, v___y_6425_, v___y_6426_, v___y_6427_);
v___y_6431_ = _res.v0;
v___y_6432_ = _res.v1;
}
if (v___y_6432_ == 0)
{
lean_object* v___x_6433_; lean_object* v___x_6434_; lean_object* v___x_6435_; lean_object* v___x_6436_; uint8_t v___x_6437_; uint8_t v___x_6438_; lean_object* v___y_6439_; uint8_t v___y_6440_; 
v___x_6433_ = lean_unsigned_to_nat(2u);
v___x_6434_ = lean_mk_empty_array_with_capacity(v___x_6433_);
v___x_6435_ = lean_array_push(v___x_6434_, v___x_6412_);
v___x_6436_ = lean_array_push(v___x_6435_, v___x_6413_);
v___x_6437_ = 1;
v___x_6438_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_6436_, v___y_6431_, v___x_6419_, v___x_6437_, v___x_6419_, v___x_6437_, v___x_6438_, v___y_6424_, v___y_6425_, v___y_6426_, v___y_6427_);
v___y_6439_ = _res.v0;
v___y_6440_ = _res.v1;
}
lean_dec_ref(v___x_6436_);
if (v___y_6440_ == 0)
{
lean_object* v___x_6441_; 
v___x_6441_ = l_Lean_Expr_app___override(v_fst_6420_, v___y_6439_);
return l_Lean_Meta_mkLambdaFVars(v_prefixArgs_6421_, v___x_6441_, v___x_6419_, v___x_6437_, v___x_6419_, v___x_6437_, v___x_6438_, v___y_6424_, v___y_6425_, v___y_6426_, v___y_6427_);
}
else
{
lean_dec_ref(v_fst_6420_);
struct lean_results_1 _res = {v___y_6439_, v___y_6440_};
return _res;
}
}
else
{
lean_dec_ref(v_fst_6420_);
lean_dec_ref(v___x_6413_);
lean_dec_ref(v___x_6412_);
struct lean_results_1 _res = {v___y_6431_, v___y_6432_};
return _res;
}
}
else
{
lean_dec_ref(v_fst_6420_);
lean_dec_ref(v_decrTactics_6418_);
lean_dec_ref(v_argsPacker_6417_);
lean_dec_ref(v_funNames_6416_);
lean_dec_ref(v___x_6413_);
lean_dec_ref(v___x_6412_);
struct lean_results_1 _res = {v___y_6429_, v___y_6430_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___lam__2___boxed(lean_object** _args){
lean_object* v___x_6444_ = _args[0];
lean_object* v___x_6445_ = _args[1];
lean_object* v___x_6446_ = _args[2];
lean_object* v___f_6447_ = _args[3];
lean_object* v_funNames_6448_ = _args[4];
lean_object* v_argsPacker_6449_ = _args[5];
lean_object* v_decrTactics_6450_ = _args[6];
lean_object* v___x_6451_ = _args[7];
lean_object* v_fst_6452_ = _args[8];
lean_object* v_prefixArgs_6453_ = _args[9];
lean_object* v___y_6454_ = _args[10];
lean_object* v___y_6455_ = _args[11];
lean_object* v___y_6456_ = _args[12];
lean_object* v___y_6457_ = _args[13];
lean_object* v___y_6458_ = _args[14];
lean_object* v___y_6459_ = _args[15];
lean_object* v___y_6460_ = _args[16];
_start:
{
uint8_t v___x_5426__boxed_6461_; lean_object* v_res_6462_; 
v___x_5426__boxed_6461_ = lean_unbox(v___x_6451_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkFix___lam__2(v___x_6444_, v___x_6445_, v___x_6446_, v___f_6447_, v_funNames_6448_, v_argsPacker_6449_, v_decrTactics_6450_, v___x_5426__boxed_6461_, v_fst_6452_, v_prefixArgs_6453_, v___y_6454_, v___y_6455_, v___y_6456_, v___y_6457_, v___y_6458_, v___y_6459_);
v_res_6462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6462_, 0, _res.v0);
}
lean_dec(v___y_6459_);
lean_dec_ref(v___y_6458_);
lean_dec(v___y_6457_);
lean_dec_ref(v___y_6456_);
lean_dec(v___y_6455_);
lean_dec_ref(v___y_6454_);
lean_dec_ref(v_prefixArgs_6453_);
return v_res_6462_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix___lam__3(lean_object* v___x_6463_, lean_object* v_snd_6464_, lean_object* v___x_6465_, lean_object* v_prefixArgs_6466_, lean_object* v_value_6467_, lean_object* v___f_6468_, lean_object* v_funNames_6469_, lean_object* v_argsPacker_6470_, lean_object* v_decrTactics_6471_, uint8_t v___x_6472_, lean_object* v_fst_6473_, lean_object* v_xs_6474_, lean_object* v_x_6475_, lean_object* v___y_6476_, lean_object* v___y_6477_, lean_object* v___y_6478_, lean_object* v___y_6479_, lean_object* v___y_6480_, lean_object* v___y_6481_){
_start:
{
lean_object* v_lctx_6483_; lean_object* v___x_6484_; lean_object* v___x_6485_; lean_object* v___x_6486_; lean_object* v___x_6487_; lean_object* v___x_6488_; lean_object* v___x_6489_; lean_object* v___x_6490_; lean_object* v___x_6491_; lean_object* v___f_6492_; 
v_lctx_6483_ = lean_ctor_get(v___y_6478_, 2);
v___x_6484_ = lean_unsigned_to_nat(0u);
v___x_6485_ = lean_array_get_borrowed(v___x_6463_, v_xs_6474_, v___x_6484_);
v___x_6486_ = l_Lean_Expr_fvarId_x21(v___x_6485_);
lean_inc_ref(v_lctx_6483_);
v___x_6487_ = l_Lean_LocalContext_setUserName(v_lctx_6483_, v___x_6486_, v_snd_6464_);
lean_dec(v___x_6486_);
v___x_6488_ = lean_array_get_borrowed(v___x_6463_, v_xs_6474_, v___x_6465_);
lean_inc_n(v___x_6485_, 2);
lean_inc_ref(v_prefixArgs_6466_);
v___x_6489_ = lean_array_push(v_prefixArgs_6466_, v___x_6485_);
v___x_6490_ = l_Lean_Expr_beta(v_value_6467_, v___x_6489_);
v___x_6491_ = lean_box(v___x_6472_);
lean_inc(v___x_6488_);
v___f_6492_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_mkFix___lam__2___boxed), 17, 10);
lean_closure_set(v___f_6492_, 0, v___x_6485_);
lean_closure_set(v___f_6492_, 1, v___x_6488_);
lean_closure_set(v___f_6492_, 2, v___x_6490_);
lean_closure_set(v___f_6492_, 3, v___f_6468_);
lean_closure_set(v___f_6492_, 4, v_funNames_6469_);
lean_closure_set(v___f_6492_, 5, v_argsPacker_6470_);
lean_closure_set(v___f_6492_, 6, v_decrTactics_6471_);
lean_closure_set(v___f_6492_, 7, v___x_6491_);
lean_closure_set(v___f_6492_, 8, v_fst_6473_);
lean_closure_set(v___f_6492_, 9, v_prefixArgs_6466_);
return l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_WF_mkFix_spec__1___redArg(v___x_6487_, v___f_6492_, v___y_6476_, v___y_6477_, v___y_6478_, v___y_6479_, v___y_6480_, v___y_6481_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___lam__3___boxed(lean_object** _args){
lean_object* v___x_6495_ = _args[0];
lean_object* v_snd_6496_ = _args[1];
lean_object* v___x_6497_ = _args[2];
lean_object* v_prefixArgs_6498_ = _args[3];
lean_object* v_value_6499_ = _args[4];
lean_object* v___f_6500_ = _args[5];
lean_object* v_funNames_6501_ = _args[6];
lean_object* v_argsPacker_6502_ = _args[7];
lean_object* v_decrTactics_6503_ = _args[8];
lean_object* v___x_6504_ = _args[9];
lean_object* v_fst_6505_ = _args[10];
lean_object* v_xs_6506_ = _args[11];
lean_object* v_x_6507_ = _args[12];
lean_object* v___y_6508_ = _args[13];
lean_object* v___y_6509_ = _args[14];
lean_object* v___y_6510_ = _args[15];
lean_object* v___y_6511_ = _args[16];
lean_object* v___y_6512_ = _args[17];
lean_object* v___y_6513_ = _args[18];
lean_object* v___y_6514_ = _args[19];
_start:
{
uint8_t v___x_5497__boxed_6515_; lean_object* v_res_6516_; 
v___x_5497__boxed_6515_ = lean_unbox(v___x_6504_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkFix___lam__3(v___x_6495_, v_snd_6496_, v___x_6497_, v_prefixArgs_6498_, v_value_6499_, v___f_6500_, v_funNames_6501_, v_argsPacker_6502_, v_decrTactics_6503_, v___x_5497__boxed_6515_, v_fst_6505_, v_xs_6506_, v_x_6507_, v___y_6508_, v___y_6509_, v___y_6510_, v___y_6511_, v___y_6512_, v___y_6513_);
v_res_6516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6516_, 0, _res.v0);
}
lean_dec(v___y_6513_);
lean_dec_ref(v___y_6512_);
lean_dec(v___y_6511_);
lean_dec_ref(v___y_6510_);
lean_dec(v___y_6509_);
lean_dec_ref(v___y_6508_);
lean_dec_ref(v_x_6507_);
lean_dec_ref(v_xs_6506_);
lean_dec(v___x_6497_);
lean_dec_ref(v___x_6495_);
return v_res_6516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkFix(lean_object* v_preDef_6521_, lean_object* v_prefixArgs_6522_, lean_object* v_argsPacker_6523_, lean_object* v_wfRel_6524_, lean_object* v_funNames_6525_, lean_object* v_decrTactics_6526_, lean_object* v_a_6527_, lean_object* v_a_6528_, lean_object* v_a_6529_, lean_object* v_a_6530_, lean_object* v_a_6531_, lean_object* v_a_6532_){
_start:
{
lean_object* v_declName_6534_; lean_object* v_type_6535_; lean_object* v_value_6536_; lean_object* v___f_6537_; lean_object* v___x_6538_; lean_object* v___y_6539_; uint8_t v___y_6540_; 
v_declName_6534_ = lean_ctor_get(v_preDef_6521_, 3);
lean_inc(v_declName_6534_);
v_type_6535_ = lean_ctor_get(v_preDef_6521_, 6);
lean_inc_ref(v_type_6535_);
v_value_6536_ = lean_ctor_get(v_preDef_6521_, 7);
lean_inc_ref(v_value_6536_);
lean_dec_ref(v_preDef_6521_);
lean_inc_ref(v_prefixArgs_6522_);
v___f_6537_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_mkFix___lam__0___boxed), 12, 2);
lean_closure_set(v___f_6537_, 0, v_prefixArgs_6522_);
lean_closure_set(v___f_6537_, 1, v_declName_6534_);
v___x_6538_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_type_6535_, v_prefixArgs_6522_, v_a_6529_, v_a_6530_, v_a_6531_, v_a_6532_);
v___y_6539_ = _res.v0;
v___y_6540_ = _res.v1;
}
if (v___y_6540_ == 0)
{
lean_object* v___x_6541_; lean_object* v___f_6542_; lean_object* v___x_6543_; uint8_t v___x_6544_; lean_object* v___y_6545_; uint8_t v___y_6546_; 
v___x_6541_ = lean_unsigned_to_nat(1u);
v___f_6542_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_mkFix___lam__1___boxed), 12, 3);
lean_closure_set(v___f_6542_, 0, v___x_6538_);
lean_closure_set(v___f_6542_, 1, v___x_6541_);
lean_closure_set(v___f_6542_, 2, v_wfRel_6524_);
v___x_6543_ = ((lean_object*)(l_Lean_Elab_WF_mkFix___closed__0));
v___x_6544_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___redArg(v___y_6539_, v___x_6543_, v___f_6542_, v___x_6544_, v___x_6544_, v_a_6527_, v_a_6528_, v_a_6529_, v_a_6530_, v_a_6531_, v_a_6532_);
v___y_6545_ = _res.v0;
v___y_6546_ = _res.v1;
}
if (v___y_6546_ == 0)
{
lean_object* v_fst_6547_; lean_object* v_snd_6548_; lean_object* v___x_6549_; lean_object* v___f_6550_; lean_object* v___x_6551_; 
v_fst_6547_ = lean_ctor_get(v___y_6545_, 0);
lean_inc_n(v_fst_6547_, 2);
v_snd_6548_ = lean_ctor_get(v___y_6545_, 1);
lean_inc(v_snd_6548_);
lean_dec(v___y_6545_);
v___x_6549_ = lean_box(v___x_6544_);
v___f_6550_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_mkFix___lam__3___boxed), 20, 11);
lean_closure_set(v___f_6550_, 0, v___x_6538_);
lean_closure_set(v___f_6550_, 1, v_snd_6548_);
lean_closure_set(v___f_6550_, 2, v___x_6541_);
lean_closure_set(v___f_6550_, 3, v_prefixArgs_6522_);
lean_closure_set(v___f_6550_, 4, v_value_6536_);
lean_closure_set(v___f_6550_, 5, v___f_6537_);
lean_closure_set(v___f_6550_, 6, v_funNames_6525_);
lean_closure_set(v___f_6550_, 7, v_argsPacker_6523_);
lean_closure_set(v___f_6550_, 8, v_decrTactics_6526_);
lean_closure_set(v___f_6550_, 9, v___x_6549_);
lean_closure_set(v___f_6550_, 10, v_fst_6547_);
v___x_6551_ = lean_infer_type(v_fst_6547_, v_a_6529_, v_a_6530_, v_a_6531_, v_a_6532_);
if (lean_ptr_tag(v___x_6551_) == 0)
{
lean_object* v_a_6552_; lean_object* v___x_6553_; 
v_a_6552_ = lean_ctor_get(v___x_6551_, 0);
lean_inc(v_a_6552_);
lean_dec_ref_known(v___x_6551_, 1);
v___x_6553_ = lean_whnf(v_a_6552_, v_a_6529_, v_a_6530_, v_a_6531_, v_a_6532_);
if (lean_ptr_tag(v___x_6553_) == 0)
{
lean_object* v_a_6554_; lean_object* v___x_6555_; lean_object* v___x_6556_; 
v_a_6554_ = lean_ctor_get(v___x_6553_, 0);
lean_inc(v_a_6554_);
lean_dec_ref_known(v___x_6553_, 1);
v___x_6555_ = l_Lean_Expr_bindingDomain_x21(v_a_6554_);
lean_dec(v_a_6554_);
v___x_6556_ = ((lean_object*)(l_Lean_Elab_WF_mkFix___closed__1));
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_mkFix_spec__0___redArg(v___x_6555_, v___x_6556_, v___f_6550_, v___x_6544_, v___x_6544_, v_a_6527_, v_a_6528_, v_a_6529_, v_a_6530_, v_a_6531_, v_a_6532_);
}
else
{
lean_dec_ref(v___f_6550_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_6553_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_6553_);
lean_dec_ref(v___x_6553_);
return _res;
}
}
else
{
lean_dec_ref(v___f_6550_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_6551_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_6551_);
lean_dec_ref(v___x_6551_);
return _res;
}
}
else
{
uint8_t v_tag_6559_; 
lean_dec_ref(v___f_6537_);
lean_dec_ref(v_value_6536_);
lean_dec_ref(v_decrTactics_6526_);
lean_dec_ref(v_funNames_6525_);
lean_dec_ref(v_argsPacker_6523_);
lean_dec_ref(v_prefixArgs_6522_);
v_tag_6559_ = 1;
struct lean_results_1 _res = {v___y_6545_, v_tag_6559_};
return _res;
}
}
else
{
lean_dec_ref(v___f_6537_);
lean_dec_ref(v_value_6536_);
lean_dec_ref(v_decrTactics_6526_);
lean_dec_ref(v_funNames_6525_);
lean_dec_ref(v_wfRel_6524_);
lean_dec_ref(v_argsPacker_6523_);
lean_dec_ref(v_prefixArgs_6522_);
struct lean_results_1 _res = {v___y_6539_, v___y_6540_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkFix___boxed(lean_object* v_preDef_6560_, lean_object* v_prefixArgs_6561_, lean_object* v_argsPacker_6562_, lean_object* v_wfRel_6563_, lean_object* v_funNames_6564_, lean_object* v_decrTactics_6565_, lean_object* v_a_6566_, lean_object* v_a_6567_, lean_object* v_a_6568_, lean_object* v_a_6569_, lean_object* v_a_6570_, lean_object* v_a_6571_, lean_object* v_a_6572_){
_start:
{
lean_object* v_res_6573_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkFix(v_preDef_6560_, v_prefixArgs_6561_, v_argsPacker_6562_, v_wfRel_6563_, v_funNames_6564_, v_decrTactics_6565_, v_a_6566_, v_a_6567_, v_a_6568_, v_a_6569_, v_a_6570_, v_a_6571_);
v_res_6573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6573_, 0, _res.v0);
}
lean_dec(v_a_6571_);
lean_dec_ref(v_a_6570_);
lean_dec(v_a_6569_);
lean_dec_ref(v_a_6568_);
lean_dec(v_a_6567_);
lean_dec_ref(v_a_6566_);
return v_res_6573_;
}
}
lean_object* runtime_initialize_Lean_Data_Array(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_ArgsPacker(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_HasConstCache(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Fix(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ArgsPacker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cleanup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_HasConstCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Fix_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Fix_34085118____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_WF_debug_definition_wf_replaceRecApps = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_WF_debug_definition_wf_replaceRecApps);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_WF_Fix(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Array(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_ArgsPacker(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin);
lean_object* initialize_Lean_Util_HasConstCache(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_WF_Fix(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_ArgsPacker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cleanup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_HasConstCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Fix(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_WF_Fix(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_WF_Fix(builtin);
}
#ifdef __cplusplus
}
#endif
