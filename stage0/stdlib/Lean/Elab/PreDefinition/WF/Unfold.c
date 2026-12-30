// Lean compiler output
// Module: Lean.Elab.PreDefinition.WF.Unfold
// Imports: public import Lean.Elab.PreDefinition.Basic public import Lean.Meta.Tactic.Simp.Types import Lean.Elab.PreDefinition.EqnsUtils import Lean.Meta.Tactic.Split import Lean.Meta.Tactic.Simp.Main import Lean.Meta.Tactic.Delta import Lean.Meta.Tactic.Refl import Init.Simproc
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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_Eqns_deltaLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_inferDefEqAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_applyConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_addExtraArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_delta_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_SimprocsArray_add(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simpTarget(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_MVarId_refl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_mkCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_applySimpResultToTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Expr_isForall(lean_object*);
uint8_t l_Lean_Meta_isMatcherAppCore(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_arity(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getMotivePos(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_numAlts(lean_object*);
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
extern lean_object* l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_instInhabitedSimpM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingName_x21(lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_altNumParams(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Meta_Split_splitMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Level_isZero(lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
struct lean_results_1 l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Meta_tactic_hygienic;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinSimproc(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_unfoldThmSuffix;
lean_object* l_Lean_Meta_mkEqLikeNameFor(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Elab.PreDefinition.WF.Unfold"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.rwFixEq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__3_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__5;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__6_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rwFixEq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__7_value),LEAN_SCALAR_PTR_LITERAL(216, 129, 81, 44, 19, 93, 163, 124)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__8 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__8_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "expected saturated fixed-point application in "};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__9 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__9_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__10;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "WellFounded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__11 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__11_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__12 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__12_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fix"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__13 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__11_value),LEAN_SCALAR_PTR_LITERAL(153, 177, 70, 214, 156, 62, 227, 219)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__12_value),LEAN_SCALAR_PTR_LITERAL(209, 126, 194, 128, 117, 36, 224, 78)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__14_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__13_value),LEAN_SCALAR_PTR_LITERAL(196, 0, 160, 225, 119, 146, 123, 62)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__14 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__11_value),LEAN_SCALAR_PTR_LITERAL(153, 177, 70, 214, 156, 62, 227, 219)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__13_value),LEAN_SCALAR_PTR_LITERAL(172, 133, 211, 204, 28, 206, 53, 233)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__15 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__15_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "fix_eq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__16 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__11_value),LEAN_SCALAR_PTR_LITERAL(153, 177, 70, 214, 156, 62, 227, 219)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__16_value),LEAN_SCALAR_PTR_LITERAL(69, 110, 168, 55, 181, 1, 128, 191)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__17 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__17_value;
static const lean_array_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__18 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__18_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__11_value),LEAN_SCALAR_PTR_LITERAL(153, 177, 70, 214, 156, 62, 227, 219)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__12_value),LEAN_SCALAR_PTR_LITERAL(209, 126, 194, 128, 117, 36, 224, 78)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__19_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__16_value),LEAN_SCALAR_PTR_LITERAL(173, 254, 168, 75, 13, 175, 61, 73)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__19 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__19_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "rwFixEq: cannot delta-reduce "};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__20 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__20_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__21;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.splitMatchOrCasesOn"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "assertion violation: discr.isFVar\n    "};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__2;
static const lean_array_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "y"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 55, 55, 9, 143, 73, 230, 150)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.mkMatchArgPusher"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "assertion violation: altBodyType.isForall\n          "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__3(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "unexpected matcher application for "};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = ", motive is not a proposition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rel"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 17, 233, 98, 131, 1, 46, 199)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___boxed(lean_object**);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "f"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 183, 24, 128, 148, 178, 23)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__2_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___boxed(lean_object**);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "β"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 67, 89, 131, 111, 186, 232, 248)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___boxed(lean_object**);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "u"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 178, 247, 241, 102, 42, 87, 174)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "v"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 108, 188, 174, 117, 112, 110, 72)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__3_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "α"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__4_value),LEAN_SCALAR_PTR_LITERAL(102, 24, 27, 80, 217, 159, 184, 13)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__11(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_arg_pusher"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__1_value),LEAN_SCALAR_PTR_LITERAL(67, 93, 110, 193, 138, 112, 221, 105)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Cannot create match arg pusher for "};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Simp_instInhabitedSimpM___redArg___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___lam__0(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.Match.MatcherApp.Basic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.matchMatcherApp\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected constructor"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__0;
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__1;
static const lean_ctor_object l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__2 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "matcherPushArg: expected equality:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__2;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.matcherPushArg"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__4_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "assertion violation: fExprType.isForall\n  "};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "PreDefinition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(7, 172, 242, 185, 134, 214, 81, 182)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "WF"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(231, 60, 146, 67, 170, 35, 9, 50)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Unfold"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(107, 60, 73, 44, 205, 78, 214, 55)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(214, 186, 22, 181, 135, 89, 255, 35)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(127, 174, 101, 137, 114, 200, 12, 182)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(33, 93, 149, 86, 9, 247, 3, 182)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(177, 93, 103, 123, 232, 207, 165, 166)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "matcherPushArg"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__17_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(225, 113, 246, 21, 195, 5, 15, 220)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__17_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__17_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
static const lean_array_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__0;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "failed to finish proof for equational theorem for `"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 32, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 1, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 1, 1, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__0_value;
static const lean_array_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__2;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__3;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__4;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_WF_mkUnfoldEq_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_WF_mkUnfoldEq_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "wf"};
static const lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(235, 76, 232, 241, 91, 21, 77, 227)}};
static const lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5;
static const lean_string_object l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "mkUnfoldEq defined "};
static const lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__6 = (const lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__6_value;
static lean_once_cell_t l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkUnfoldEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__6;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4_spec__5(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkUnfoldEq___lam__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_mkUnfoldEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Cannot derive unfold equation "};
static const lean_object* l_Lean_Elab_WF_mkUnfoldEq___closed__0 = (const lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___closed__0_value;
static lean_once_cell_t l_Lean_Elab_WF_mkUnfoldEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_mkUnfoldEq___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkUnfoldEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4(lean_object*);
static const lean_string_object l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "mkBinaryUnfoldEq defined "};
static const lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__1;
static const lean_ctor_object l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Failed to apply `"};
static const lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__4;
static const lean_string_object l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "` to `"};
static const lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Cannot derive "};
static const lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__0 = (const lean_object*)&l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__0_value;
static lean_once_cell_t l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__1;
static const lean_string_object l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " from "};
static const lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__2 = (const lean_object*)&l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__2_value;
static lean_once_cell_t l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkBinaryUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "eqns"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value_aux_1),((lean_object*)&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(235, 76, 232, 241, 91, 21, 77, 227)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(77, 14, 28, 10, 226, 95, 51, 62)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(8, 26, 119, 163, 229, 120, 15, 205)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(57, 120, 226, 204, 0, 34, 252, 196)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(156, 125, 245, 250, 214, 234, 210, 86)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(150, 57, 156, 205, 162, 224, 99, 74)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(201, 193, 43, 137, 57, 227, 113, 35)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(41, 253, 77, 165, 5, 71, 84, 139)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(133, 113, 198, 34, 182, 132, 253, 5)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)(((size_t)(417821031) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(25, 31, 165, 159, 161, 54, 57, 238)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(74, 149, 109, 35, 113, 129, 96, 22)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(118, 3, 149, 243, 10, 45, 240, 255)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(247, 102, 107, 61, 251, 143, 49, 202)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0(lean_object* v_msg_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___f_8_; lean_object* v___x_3350__overap_9_; lean_object* v___x_10_; 
v___f_8_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0___closed__0));
v___x_3350__overap_9_ = lean_panic_fn_borrowed(v___f_8_, v_msg_2_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
v___x_10_ = lean_apply_5(v___x_3350__overap_9_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_10_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_10_);
lean_dec_ref(v___x_10_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0___boxed(lean_object* v_msg_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
lean_object* v_res_17_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0(v_msg_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
v_res_17_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_17_, 0, _res.v0);
}
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
lean_dec(v___y_13_);
lean_dec_ref(v___y_12_);
return v_res_17_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0(lean_object* v_k_18_, lean_object* v_b_19_, lean_object* v_c_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v___x_26_; 
lean_inc(v___y_24_);
lean_inc_ref(v___y_23_);
lean_inc(v___y_22_);
lean_inc_ref(v___y_21_);
v___x_26_ = lean_apply_7(v_k_18_, v_b_19_, v_c_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_26_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_26_);
lean_dec_ref(v___x_26_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0___boxed(lean_object* v_k_27_, lean_object* v_b_28_, lean_object* v_c_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
lean_object* v_res_35_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0(v_k_27_, v_b_28_, v_c_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
v_res_35_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_35_, 0, _res.v0);
}
lean_dec(v___y_33_);
lean_dec_ref(v___y_32_);
lean_dec(v___y_31_);
lean_dec_ref(v___y_30_);
return v_res_35_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(lean_object* v_type_36_, lean_object* v_maxFVars_x3f_37_, lean_object* v_k_38_, uint8_t v_cleanupAnnotations_39_, uint8_t v_whnfType_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_){
_start:
{
lean_object* v___f_46_; lean_object* v___y_47_; uint8_t v___y_48_; 
v___f_46_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_46_, 0, v_k_38_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_36_, v_maxFVars_x3f_37_, v___f_46_, v_cleanupAnnotations_39_, v_whnfType_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
if (v___y_48_ == 0)
{
uint8_t v_tag_49_; 
v_tag_49_ = 0;
struct lean_results_1 _res = {v___y_47_, v_tag_49_};
return _res;
}
else
{
uint8_t v_tag_50_; 
v_tag_50_ = 1;
struct lean_results_1 _res = {v___y_47_, v_tag_50_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___boxed(lean_object* v_type_51_, lean_object* v_maxFVars_x3f_52_, lean_object* v_k_53_, lean_object* v_cleanupAnnotations_54_, lean_object* v_whnfType_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_61_; uint8_t v_whnfType_boxed_62_; lean_object* v_res_63_; 
v_cleanupAnnotations_boxed_61_ = lean_unbox(v_cleanupAnnotations_54_);
v_whnfType_boxed_62_ = lean_unbox(v_whnfType_55_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(v_type_51_, v_maxFVars_x3f_52_, v_k_53_, v_cleanupAnnotations_boxed_61_, v_whnfType_boxed_62_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1(lean_object* v_00_u03b1_64_, lean_object* v_type_65_, lean_object* v_maxFVars_x3f_66_, lean_object* v_k_67_, uint8_t v_cleanupAnnotations_68_, uint8_t v_whnfType_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(v_type_65_, v_maxFVars_x3f_66_, v_k_67_, v_cleanupAnnotations_68_, v_whnfType_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___boxed(lean_object* v_00_u03b1_77_, lean_object* v_type_78_, lean_object* v_maxFVars_x3f_79_, lean_object* v_k_80_, lean_object* v_cleanupAnnotations_81_, lean_object* v_whnfType_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_88_; uint8_t v_whnfType_boxed_89_; lean_object* v_res_90_; 
v_cleanupAnnotations_boxed_88_ = lean_unbox(v_cleanupAnnotations_81_);
v_whnfType_boxed_89_ = lean_unbox(v_whnfType_82_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1(v_00_u03b1_77_, v_type_78_, v_maxFVars_x3f_79_, v_k_80_, v_cleanupAnnotations_boxed_88_, v_whnfType_boxed_89_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
lean_dec(v___y_84_);
lean_dec_ref(v___y_83_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___redArg(lean_object* v_mvarId_91_, lean_object* v_x_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v___y_98_; uint8_t v___y_99_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_91_, v_x_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v___y_98_ = _res.v0;
v___y_99_ = _res.v1;
}
if (v___y_99_ == 0)
{
uint8_t v_tag_100_; 
v_tag_100_ = 0;
struct lean_results_1 _res = {v___y_98_, v_tag_100_};
return _res;
}
else
{
uint8_t v_tag_101_; 
v_tag_101_ = 1;
struct lean_results_1 _res = {v___y_98_, v_tag_101_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___redArg___boxed(lean_object* v_mvarId_102_, lean_object* v_x_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___redArg(v_mvarId_102_, v_x_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
return v_res_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4(lean_object* v_00_u03b1_110_, lean_object* v_mvarId_111_, lean_object* v_x_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___redArg(v_mvarId_111_, v_x_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___boxed(lean_object* v_00_u03b1_120_, lean_object* v_mvarId_121_, lean_object* v_x_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4(v_00_u03b1_120_, v_mvarId_121_, v_x_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_);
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
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__0(uint8_t v___x_129_, lean_object* v_x_130_){
_start:
{
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__0___boxed(lean_object* v___x_131_, lean_object* v_x_132_){
_start:
{
uint8_t v___x_5262__boxed_133_; uint8_t v_res_134_; lean_object* v_r_135_; 
v___x_5262__boxed_133_ = lean_unbox(v___x_131_);
v_res_134_ = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__0(v___x_5262__boxed_133_, v_x_132_);
lean_dec(v_x_132_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__1(lean_object* v___x_136_, lean_object* v___x_137_, uint8_t v___x_138_, uint8_t v___x_139_, lean_object* v_ys_140_, lean_object* v_x_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_147_ = l_Lean_Expr_appFn_x21(v___x_136_);
v___x_148_ = lean_unsigned_to_nat(0u);
v___x_149_ = lean_array_get_borrowed(v___x_137_, v_ys_140_, v___x_148_);
lean_inc(v___x_149_);
v___x_150_ = l_Lean_Expr_app___override(v___x_147_, v___x_149_);
v___x_151_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_ys_140_, v___x_150_, v___x_138_, v___x_139_, v___x_138_, v___x_139_, v___x_151_, v___y_142_, v___y_143_, v___y_144_, v___y_145_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__1___boxed(lean_object* v___x_154_, lean_object* v___x_155_, lean_object* v___x_156_, lean_object* v___x_157_, lean_object* v_ys_158_, lean_object* v_x_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
uint8_t v___x_5272__boxed_165_; uint8_t v___x_5273__boxed_166_; lean_object* v_res_167_; 
v___x_5272__boxed_165_ = lean_unbox(v___x_156_);
v___x_5273__boxed_166_ = lean_unbox(v___x_157_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__1(v___x_154_, v___x_155_, v___x_5272__boxed_165_, v___x_5273__boxed_166_, v_ys_158_, v_x_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
lean_dec_ref(v_x_159_);
lean_dec_ref(v_ys_158_);
lean_dec_ref(v___x_155_);
lean_dec_ref(v___x_154_);
return v_res_167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3_spec__4(lean_object* v_msgData_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
lean_object* v___x_174_; lean_object* v_env_175_; uint8_t v___x_176_; lean_object* v_env_177_; lean_object* v___x_178_; lean_object* v_toCold_179_; lean_object* v_mctx_180_; lean_object* v_lctx_181_; lean_object* v_options_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v_tag_185_; 
v___x_174_ = lean_st_ref_get(v___y_172_);
v_env_175_ = lean_ctor_get(v___x_174_, 0);
lean_inc_ref(v_env_175_);
lean_dec(v___x_174_);
v___x_176_ = 0;
v_env_177_ = l_Lean_Environment_setRecordingDeps(v_env_175_, v___x_176_);
v___x_178_ = lean_st_ref_get(v___y_170_);
v_toCold_179_ = lean_ctor_get(v___y_171_, 0);
v_mctx_180_ = lean_ctor_get(v___x_178_, 0);
lean_inc_ref(v_mctx_180_);
lean_dec(v___x_178_);
v_lctx_181_ = lean_ctor_get(v___y_169_, 2);
v_options_182_ = lean_ctor_get(v_toCold_179_, 2);
lean_inc_ref(v_options_182_);
lean_inc_ref(v_lctx_181_);
v___x_183_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_183_, 0, v_env_177_);
lean_ctor_set(v___x_183_, 1, v_mctx_180_);
lean_ctor_set(v___x_183_, 2, v_lctx_181_);
lean_ctor_set(v___x_183_, 3, v_options_182_);
v___x_184_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
lean_ctor_set(v___x_184_, 1, v_msgData_168_);
v_tag_185_ = 0;
struct lean_results_1 _res = {v___x_184_, v_tag_185_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3_spec__4___boxed(lean_object* v_msgData_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
lean_object* v_res_192_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3_spec__4(v_msgData_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_);
v_res_192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_192_, 0, _res.v0);
}
lean_dec(v___y_190_);
lean_dec_ref(v___y_189_);
lean_dec(v___y_188_);
lean_dec_ref(v___y_187_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg(lean_object* v_msg_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
lean_object* v_ref_199_; lean_object* v___y_200_; uint8_t v___y_201_; lean_object* v___x_202_; uint8_t v_tag_203_; 
v_ref_199_ = lean_ctor_get(v___y_196_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3_spec__4(v_msg_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
v___y_200_ = _res.v0;
v___y_201_ = _res.v1;
}
lean_inc(v_ref_199_);
v___x_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_202_, 0, v_ref_199_);
lean_ctor_set(v___x_202_, 1, v___y_200_);
v_tag_203_ = 1;
struct lean_results_1 _res = {v___x_202_, v_tag_203_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg___boxed(lean_object* v_msg_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg(v_msg_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7_spec__8___redArg(lean_object* v_x_211_, lean_object* v_x_212_, lean_object* v_x_213_, lean_object* v_x_214_){
_start:
{
lean_object* v_ks_215_; lean_object* v_vs_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_240_; 
v_ks_215_ = lean_ctor_get(v_x_211_, 0);
v_vs_216_ = lean_ctor_get(v_x_211_, 1);
v_isSharedCheck_240_ = !lean_is_exclusive(v_x_211_);
if (v_isSharedCheck_240_ == 0)
{
v___x_218_ = v_x_211_;
v_isShared_219_ = v_isSharedCheck_240_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_vs_216_);
lean_inc(v_ks_215_);
lean_dec(v_x_211_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_240_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_220_; uint8_t v___x_221_; 
v___x_220_ = lean_array_get_size(v_ks_215_);
v___x_221_ = lean_nat_dec_lt(v_x_212_, v___x_220_);
if (v___x_221_ == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_225_; 
lean_dec(v_x_212_);
v___x_222_ = lean_array_push(v_ks_215_, v_x_213_);
v___x_223_ = lean_array_push(v_vs_216_, v_x_214_);
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 1, v___x_223_);
lean_ctor_set(v___x_218_, 0, v___x_222_);
v___x_225_ = v___x_218_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_222_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v___x_223_);
v___x_225_ = v_reuseFailAlloc_226_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
return v___x_225_;
}
}
else
{
lean_object* v_k_x27_227_; uint8_t v___x_228_; 
v_k_x27_227_ = lean_array_fget_borrowed(v_ks_215_, v_x_212_);
v___x_228_ = l_Lean_instBEqMVarId_beq(v_x_213_, v_k_x27_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_230_; 
if (v_isShared_219_ == 0)
{
v___x_230_ = v___x_218_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v_ks_215_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_vs_216_);
v___x_230_ = v_reuseFailAlloc_234_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = lean_nat_add(v_x_212_, v___x_231_);
lean_dec(v_x_212_);
v_x_211_ = v___x_230_;
v_x_212_ = v___x_232_;
goto _start;
}
}
else
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_235_ = lean_array_fset(v_ks_215_, v_x_212_, v_x_213_);
v___x_236_ = lean_array_fset(v_vs_216_, v_x_212_, v_x_214_);
lean_dec(v_x_212_);
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 1, v___x_236_);
lean_ctor_set(v___x_218_, 0, v___x_235_);
v___x_238_ = v___x_218_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v___x_236_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7___redArg(lean_object* v_n_241_, lean_object* v_k_242_, lean_object* v_v_243_){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_244_ = lean_unsigned_to_nat(0u);
v___x_245_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7_spec__8___redArg(v_n_241_, v___x_244_, v_k_242_, v_v_243_);
return v___x_245_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg(lean_object* v_x_247_, size_t v_x_248_, size_t v_x_249_, lean_object* v_x_250_, lean_object* v_x_251_){
_start:
{
if (lean_ptr_tag(v_x_247_) == 0)
{
lean_object* v_es_252_; size_t v___x_253_; size_t v___x_254_; lean_object* v_j_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
v_es_252_ = lean_ctor_get(v_x_247_, 0);
v___x_253_ = ((size_t)31ULL);
v___x_254_ = lean_usize_land(v_x_248_, v___x_253_);
v_j_255_ = lean_usize_to_nat(v___x_254_);
v___x_256_ = lean_array_get_size(v_es_252_);
v___x_257_ = lean_nat_dec_lt(v_j_255_, v___x_256_);
if (v___x_257_ == 0)
{
lean_dec(v_j_255_);
lean_dec(v_x_251_);
lean_dec(v_x_250_);
return v_x_247_;
}
else
{
lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_297_; 
lean_inc_ref(v_es_252_);
v_isSharedCheck_297_ = !lean_is_exclusive(v_x_247_);
if (v_isSharedCheck_297_ == 0)
{
lean_object* v_unused_298_; 
v_unused_298_ = lean_ctor_get(v_x_247_, 0);
lean_dec(v_unused_298_);
v___x_259_ = v_x_247_;
v_isShared_260_ = v_isSharedCheck_297_;
goto v_resetjp_258_;
}
else
{
lean_dec(v_x_247_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_297_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v_xs_261_; lean_object* v_v_262_; lean_object* v___x_263_; lean_object* v_xs_x27_264_; lean_object* v___y_266_; 
v_xs_261_ = lean_ensure_exclusive_array(v_es_252_);
v_v_262_ = lean_array_fget_borrowed(v_xs_261_, v_j_255_);
v___x_263_ = lean_box(0);
v_xs_x27_264_ = lean_array_fset_exclusive_no_dec(v_xs_261_, v_j_255_, v___x_263_);
switch(lean_obj_tag(v_v_262_))
{
case 0:
{
lean_object* v_key_271_; lean_object* v_val_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_282_; 
v_key_271_ = lean_ctor_get(v_v_262_, 0);
v_val_272_ = lean_ctor_get(v_v_262_, 1);
v_isSharedCheck_282_ = !lean_is_exclusive(v_v_262_);
if (v_isSharedCheck_282_ == 0)
{
v___x_274_ = v_v_262_;
v_isShared_275_ = v_isSharedCheck_282_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_val_272_);
lean_inc(v_key_271_);
lean_dec(v_v_262_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_282_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
uint8_t v___x_276_; 
v___x_276_ = l_Lean_instBEqMVarId_beq(v_x_250_, v_key_271_);
if (v___x_276_ == 0)
{
lean_object* v___x_277_; lean_object* v___x_278_; 
lean_del_object(v___x_274_);
v___x_277_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_271_, v_val_272_, v_x_250_, v_x_251_);
v___x_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
v___y_266_ = v___x_278_;
goto v___jp_265_;
}
else
{
lean_object* v___x_280_; 
lean_dec(v_val_272_);
lean_dec(v_key_271_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v_x_251_);
lean_ctor_set(v___x_274_, 0, v_x_250_);
v___x_280_ = v___x_274_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_x_250_);
lean_ctor_set(v_reuseFailAlloc_281_, 1, v_x_251_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
v___y_266_ = v___x_280_;
goto v___jp_265_;
}
}
}
}
case 1:
{
lean_object* v_node_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_295_; 
v_node_283_ = lean_ctor_get(v_v_262_, 0);
v_isSharedCheck_295_ = !lean_is_exclusive(v_v_262_);
if (v_isSharedCheck_295_ == 0)
{
v___x_285_ = v_v_262_;
v_isShared_286_ = v_isSharedCheck_295_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_node_283_);
lean_dec(v_v_262_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_295_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
size_t v___x_287_; size_t v___x_288_; size_t v___x_289_; size_t v___x_290_; lean_object* v___x_291_; lean_object* v___x_293_; 
v___x_287_ = ((size_t)5ULL);
v___x_288_ = lean_usize_shift_right(v_x_248_, v___x_287_);
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_add(v_x_249_, v___x_289_);
v___x_291_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg(v_node_283_, v___x_288_, v___x_290_, v_x_250_, v_x_251_);
if (v_isShared_286_ == 0)
{
lean_ctor_set(v___x_285_, 0, v___x_291_);
v___x_293_ = v___x_285_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v___x_291_);
v___x_293_ = v_reuseFailAlloc_294_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
v___y_266_ = v___x_293_;
goto v___jp_265_;
}
}
}
case 2:
{
lean_object* v___x_296_; 
v___x_296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_296_, 0, v_x_250_);
lean_ctor_set(v___x_296_, 1, v_x_251_);
v___y_266_ = v___x_296_;
goto v___jp_265_;
}
default: LEAN_UNREACHABLE();
}
v___jp_265_:
{
lean_object* v___x_267_; lean_object* v___x_269_; 
v___x_267_ = lean_array_fset(v_xs_x27_264_, v_j_255_, v___y_266_);
lean_dec(v_j_255_);
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 0, v___x_267_);
v___x_269_ = v___x_259_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v___x_267_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
}
}
else
{
lean_object* v_ks_299_; lean_object* v_vs_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_318_; 
v_ks_299_ = lean_ctor_get(v_x_247_, 0);
v_vs_300_ = lean_ctor_get(v_x_247_, 1);
v_isSharedCheck_318_ = !lean_is_exclusive(v_x_247_);
if (v_isSharedCheck_318_ == 0)
{
v___x_302_ = v_x_247_;
v_isShared_303_ = v_isSharedCheck_318_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_vs_300_);
lean_inc(v_ks_299_);
lean_dec(v_x_247_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_318_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_305_; 
if (v_isShared_303_ == 0)
{
v___x_305_ = v___x_302_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_ks_299_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_vs_300_);
v___x_305_ = v_reuseFailAlloc_317_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
lean_object* v_newNode_306_; size_t v___x_307_; uint8_t v___x_308_; 
v_newNode_306_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7___redArg(v___x_305_, v_x_250_, v_x_251_);
v___x_307_ = ((size_t)7ULL);
v___x_308_ = lean_usize_dec_le(v___x_307_, v_x_249_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_309_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_306_);
v___x_310_ = lean_unsigned_to_nat(4u);
v___x_311_ = lean_nat_dec_lt(v___x_309_, v___x_310_);
lean_dec(v___x_309_);
if (v___x_311_ == 0)
{
lean_object* v_ks_312_; lean_object* v_vs_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v_ks_312_ = lean_ctor_get(v_newNode_306_, 0);
lean_inc_ref(v_ks_312_);
v_vs_313_ = lean_ctor_get(v_newNode_306_, 1);
lean_inc_ref(v_vs_313_);
lean_dec_ref(v_newNode_306_);
v___x_314_ = lean_unsigned_to_nat(0u);
v___x_315_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg___closed__0);
v___x_316_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___redArg(v_x_249_, v_ks_312_, v_vs_313_, v___x_314_, v___x_315_);
lean_dec_ref(v_vs_313_);
lean_dec_ref(v_ks_312_);
return v___x_316_;
}
else
{
return v_newNode_306_;
}
}
else
{
return v_newNode_306_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___redArg(size_t v_depth_319_, lean_object* v_keys_320_, lean_object* v_vals_321_, lean_object* v_i_322_, lean_object* v_entries_323_){
_start:
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = lean_array_get_size(v_keys_320_);
v___x_325_ = lean_nat_dec_lt(v_i_322_, v___x_324_);
if (v___x_325_ == 0)
{
lean_dec(v_i_322_);
return v_entries_323_;
}
else
{
lean_object* v_k_326_; lean_object* v_v_327_; uint64_t v___x_328_; size_t v_h_329_; size_t v___x_330_; lean_object* v___x_331_; size_t v___x_332_; size_t v___x_333_; size_t v___x_334_; size_t v_h_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v_k_326_ = lean_array_fget_borrowed(v_keys_320_, v_i_322_);
v_v_327_ = lean_array_fget_borrowed(v_vals_321_, v_i_322_);
v___x_328_ = l_Lean_instHashableMVarId_hash(v_k_326_);
v_h_329_ = lean_uint64_to_usize(v___x_328_);
v___x_330_ = ((size_t)5ULL);
v___x_331_ = lean_unsigned_to_nat(1u);
v___x_332_ = ((size_t)1ULL);
v___x_333_ = lean_usize_sub(v_depth_319_, v___x_332_);
v___x_334_ = lean_usize_mul(v___x_330_, v___x_333_);
v_h_335_ = lean_usize_shift_right(v_h_329_, v___x_334_);
v___x_336_ = lean_nat_add(v_i_322_, v___x_331_);
lean_dec(v_i_322_);
lean_inc(v_v_327_);
lean_inc(v_k_326_);
v___x_337_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg(v_entries_323_, v_h_335_, v_depth_319_, v_k_326_, v_v_327_);
v_i_322_ = v___x_336_;
v_entries_323_ = v___x_337_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___redArg___boxed(lean_object* v_depth_339_, lean_object* v_keys_340_, lean_object* v_vals_341_, lean_object* v_i_342_, lean_object* v_entries_343_){
_start:
{
size_t v_depth_boxed_344_; lean_object* v_res_345_; 
v_depth_boxed_344_ = lean_unbox_usize(v_depth_339_);
lean_dec(v_depth_339_);
v_res_345_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___redArg(v_depth_boxed_344_, v_keys_340_, v_vals_341_, v_i_342_, v_entries_343_);
lean_dec_ref(v_vals_341_);
lean_dec_ref(v_keys_340_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg___boxed(lean_object* v_x_346_, lean_object* v_x_347_, lean_object* v_x_348_, lean_object* v_x_349_, lean_object* v_x_350_){
_start:
{
size_t v_x_5445__boxed_351_; size_t v_x_5446__boxed_352_; lean_object* v_res_353_; 
v_x_5445__boxed_351_ = lean_unbox_usize(v_x_347_);
lean_dec(v_x_347_);
v_x_5446__boxed_352_ = lean_unbox_usize(v_x_348_);
lean_dec(v_x_348_);
v_res_353_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg(v_x_346_, v_x_5445__boxed_351_, v_x_5446__boxed_352_, v_x_349_, v_x_350_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2___redArg(lean_object* v_x_354_, lean_object* v_x_355_, lean_object* v_x_356_){
_start:
{
uint64_t v___x_357_; size_t v___x_358_; size_t v___x_359_; lean_object* v___x_360_; 
v___x_357_ = l_Lean_instHashableMVarId_hash(v_x_355_);
v___x_358_ = lean_uint64_to_usize(v___x_357_);
v___x_359_ = ((size_t)1ULL);
v___x_360_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg(v_x_354_, v___x_358_, v___x_359_, v_x_355_, v_x_356_);
return v___x_360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___redArg(lean_object* v_mvarId_361_, lean_object* v_val_362_, lean_object* v___y_363_){
_start:
{
lean_object* v___x_365_; lean_object* v_mctx_366_; lean_object* v_cache_367_; lean_object* v_zetaDeltaFVarIds_368_; lean_object* v_postponed_369_; lean_object* v_diag_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_399_; 
v___x_365_ = lean_st_ref_take(v___y_363_);
v_mctx_366_ = lean_ctor_get(v___x_365_, 0);
v_cache_367_ = lean_ctor_get(v___x_365_, 1);
v_zetaDeltaFVarIds_368_ = lean_ctor_get(v___x_365_, 2);
v_postponed_369_ = lean_ctor_get(v___x_365_, 3);
v_diag_370_ = lean_ctor_get(v___x_365_, 4);
v_isSharedCheck_399_ = !lean_is_exclusive(v___x_365_);
if (v_isSharedCheck_399_ == 0)
{
v___x_372_ = v___x_365_;
v_isShared_373_ = v_isSharedCheck_399_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_diag_370_);
lean_inc(v_postponed_369_);
lean_inc(v_zetaDeltaFVarIds_368_);
lean_inc(v_cache_367_);
lean_inc(v_mctx_366_);
lean_dec(v___x_365_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_399_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v_depth_374_; lean_object* v_levelAssignDepth_375_; lean_object* v_lmvarCounter_376_; lean_object* v_mvarCounter_377_; lean_object* v_lDecls_378_; lean_object* v_decls_379_; lean_object* v_userNames_380_; lean_object* v_lAssignment_381_; lean_object* v_eAssignment_382_; lean_object* v_dAssignment_383_; lean_object* v_instanceTypedMVars_384_; lean_object* v___x_386_; uint8_t v_isShared_387_; uint8_t v_isSharedCheck_398_; 
v_depth_374_ = lean_ctor_get(v_mctx_366_, 0);
v_levelAssignDepth_375_ = lean_ctor_get(v_mctx_366_, 1);
v_lmvarCounter_376_ = lean_ctor_get(v_mctx_366_, 2);
v_mvarCounter_377_ = lean_ctor_get(v_mctx_366_, 3);
v_lDecls_378_ = lean_ctor_get(v_mctx_366_, 4);
v_decls_379_ = lean_ctor_get(v_mctx_366_, 5);
v_userNames_380_ = lean_ctor_get(v_mctx_366_, 6);
v_lAssignment_381_ = lean_ctor_get(v_mctx_366_, 7);
v_eAssignment_382_ = lean_ctor_get(v_mctx_366_, 8);
v_dAssignment_383_ = lean_ctor_get(v_mctx_366_, 9);
v_instanceTypedMVars_384_ = lean_ctor_get(v_mctx_366_, 10);
v_isSharedCheck_398_ = !lean_is_exclusive(v_mctx_366_);
if (v_isSharedCheck_398_ == 0)
{
v___x_386_ = v_mctx_366_;
v_isShared_387_ = v_isSharedCheck_398_;
goto v_resetjp_385_;
}
else
{
lean_inc(v_instanceTypedMVars_384_);
lean_inc(v_dAssignment_383_);
lean_inc(v_eAssignment_382_);
lean_inc(v_lAssignment_381_);
lean_inc(v_userNames_380_);
lean_inc(v_decls_379_);
lean_inc(v_lDecls_378_);
lean_inc(v_mvarCounter_377_);
lean_inc(v_lmvarCounter_376_);
lean_inc(v_levelAssignDepth_375_);
lean_inc(v_depth_374_);
lean_dec(v_mctx_366_);
v___x_386_ = lean_box(0);
v_isShared_387_ = v_isSharedCheck_398_;
goto v_resetjp_385_;
}
v_resetjp_385_:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_391_; 
v___x_388_ = lean_box(0);
v___x_389_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2___redArg(v_eAssignment_382_, v_mvarId_361_, v_val_362_);
if (v_isShared_387_ == 0)
{
lean_ctor_set(v___x_386_, 8, v___x_389_);
v___x_391_ = v___x_386_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_depth_374_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_levelAssignDepth_375_);
lean_ctor_set(v_reuseFailAlloc_397_, 2, v_lmvarCounter_376_);
lean_ctor_set(v_reuseFailAlloc_397_, 3, v_mvarCounter_377_);
lean_ctor_set(v_reuseFailAlloc_397_, 4, v_lDecls_378_);
lean_ctor_set(v_reuseFailAlloc_397_, 5, v_decls_379_);
lean_ctor_set(v_reuseFailAlloc_397_, 6, v_userNames_380_);
lean_ctor_set(v_reuseFailAlloc_397_, 7, v_lAssignment_381_);
lean_ctor_set(v_reuseFailAlloc_397_, 8, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_397_, 9, v_dAssignment_383_);
lean_ctor_set(v_reuseFailAlloc_397_, 10, v_instanceTypedMVars_384_);
v___x_391_ = v_reuseFailAlloc_397_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
lean_object* v___x_393_; 
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 0, v___x_391_);
v___x_393_ = v___x_372_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_391_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_cache_367_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_zetaDeltaFVarIds_368_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v_postponed_369_);
lean_ctor_set(v_reuseFailAlloc_396_, 4, v_diag_370_);
v___x_393_ = v_reuseFailAlloc_396_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v___x_394_; uint8_t v_tag_395_; 
v___x_394_ = lean_st_ref_put(v___y_363_, v___x_393_);
v_tag_395_ = 0;
struct lean_results_1 _res = {v___x_388_, v_tag_395_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___redArg___boxed(lean_object* v_mvarId_400_, lean_object* v_val_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v_res_404_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___redArg(v_mvarId_400_, v_val_401_, v___y_402_);
v_res_404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_404_, 0, _res.v0);
}
lean_dec(v___y_402_);
return v_res_404_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__5(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_411_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__4));
v___x_412_ = lean_unsigned_to_nat(41u);
v___x_413_ = lean_unsigned_to_nat(34u);
v___x_414_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__3));
v___x_415_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__2));
v___x_416_ = l_mkPanicMessageWithDecl(v___x_415_, v___x_414_, v___x_413_, v___x_412_, v___x_411_);
return v___x_416_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__10(void){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__9));
v___x_424_ = l_Lean_stringToMessageData(v___x_423_);
return v___x_424_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__21(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__20));
v___x_447_ = l_Lean_stringToMessageData(v___x_446_);
return v___x_447_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2(lean_object* v_mvarId_448_, lean_object* v___x_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v___y_455_; uint8_t v___y_456_; 
lean_inc(v_mvarId_448_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_448_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___y_455_ = _res.v0;
v___y_456_ = _res.v1;
}
if (v___y_456_ == 0)
{
lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v___x_457_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__1));
v___x_458_ = lean_unsigned_to_nat(3u);
v___x_459_ = l_Lean_Expr_isAppOfArity(v___y_455_, v___x_457_, v___x_458_);
if (v___x_459_ == 0)
{
lean_object* v___x_460_; 
lean_dec(v___y_455_);
lean_dec_ref(v___x_449_);
lean_dec(v_mvarId_448_);
v___x_460_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__5, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__5);
return l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0(v___x_460_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
}
else
{
lean_object* v___x_463_; lean_object* v___f_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; uint8_t v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___f_471_; lean_object* v___y_472_; uint8_t v___y_473_; 
v___x_463_ = lean_box(v___x_459_);
v___f_464_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__0___boxed), 2, 1);
lean_closure_set(v___f_464_, 0, v___x_463_);
v___x_465_ = l_Lean_Expr_appFn_x21(v___y_455_);
v___x_466_ = l_Lean_Expr_appArg_x21(v___x_465_);
lean_dec_ref(v___x_465_);
v___x_467_ = l_Lean_Expr_appArg_x21(v___y_455_);
lean_dec(v___y_455_);
v___x_468_ = 0;
v___x_469_ = lean_box(v___x_468_);
v___x_470_ = lean_box(v___x_459_);
lean_inc_ref(v___x_466_);
v___f_471_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__1___boxed), 11, 4);
lean_closure_set(v___f_471_, 0, v___x_466_);
lean_closure_set(v___f_471_, 1, v___x_449_);
lean_closure_set(v___f_471_, 2, v___x_469_);
lean_closure_set(v___f_471_, 3, v___x_470_);
{
struct lean_results_1 _res = l_Lean_Meta_delta_x3f(v___x_466_, v___f_464_, v___x_468_, v___y_452_, v___y_453_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
if (v___y_473_ == 0)
{
if (lean_obj_tag(v___y_472_) == 1)
{
lean_object* v_val_474_; lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_570_; 
lean_dec_ref(v___x_466_);
v_val_474_ = lean_ctor_get(v___y_472_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___y_472_);
if (v_isSharedCheck_570_ == 0)
{
v___x_476_ = v___y_472_;
v_isShared_477_ = v_isSharedCheck_570_;
goto v_resetjp_475_;
}
else
{
lean_inc(v_val_474_);
lean_dec(v___y_472_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_570_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v_h_479_; lean_object* v___y_480_; lean_object* v___y_481_; lean_object* v___y_482_; lean_object* v___y_483_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___y_515_; lean_object* v___y_516_; lean_object* v___y_528_; uint8_t v___y_529_; 
lean_inc(v_val_474_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_val_474_, v___y_451_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
if (v___y_529_ == 0)
{
lean_object* v___x_530_; uint8_t v___x_531_; 
v___x_530_ = l_Lean_Expr_cleanupAnnotations(v___y_528_);
lean_dec(v___y_528_);
v___x_531_ = l_Lean_Expr_isApp(v___x_530_);
if (v___x_531_ == 0)
{
lean_dec_ref(v___x_530_);
v___y_513_ = v___y_450_;
v___y_514_ = v___y_451_;
v___y_515_ = v___y_452_;
v___y_516_ = v___y_453_;
goto v___jp_512_;
}
else
{
lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_532_ = l_Lean_Expr_appFnCleanup___redArg(v___x_530_);
lean_dec_ref(v___x_530_);
v___x_533_ = l_Lean_Expr_isApp(v___x_532_);
if (v___x_533_ == 0)
{
lean_dec_ref(v___x_532_);
v___y_513_ = v___y_450_;
v___y_514_ = v___y_451_;
v___y_515_ = v___y_452_;
v___y_516_ = v___y_453_;
goto v___jp_512_;
}
else
{
lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_534_ = l_Lean_Expr_appFnCleanup___redArg(v___x_532_);
lean_dec_ref(v___x_532_);
v___x_535_ = l_Lean_Expr_isApp(v___x_534_);
if (v___x_535_ == 0)
{
lean_dec_ref(v___x_534_);
v___y_513_ = v___y_450_;
v___y_514_ = v___y_451_;
v___y_515_ = v___y_452_;
v___y_516_ = v___y_453_;
goto v___jp_512_;
}
else
{
lean_object* v___x_536_; uint8_t v___x_537_; 
v___x_536_ = l_Lean_Expr_appFnCleanup___redArg(v___x_534_);
lean_dec_ref(v___x_534_);
v___x_537_ = l_Lean_Expr_isApp(v___x_536_);
if (v___x_537_ == 0)
{
lean_dec_ref(v___x_536_);
v___y_513_ = v___y_450_;
v___y_514_ = v___y_451_;
v___y_515_ = v___y_452_;
v___y_516_ = v___y_453_;
goto v___jp_512_;
}
else
{
lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_538_ = l_Lean_Expr_appFnCleanup___redArg(v___x_536_);
lean_dec_ref(v___x_536_);
v___x_539_ = l_Lean_Expr_isApp(v___x_538_);
if (v___x_539_ == 0)
{
lean_dec_ref(v___x_538_);
v___y_513_ = v___y_450_;
v___y_514_ = v___y_451_;
v___y_515_ = v___y_452_;
v___y_516_ = v___y_453_;
goto v___jp_512_;
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; uint8_t v___x_542_; 
v___x_540_ = l_Lean_Expr_appFnCleanup___redArg(v___x_538_);
lean_dec_ref(v___x_538_);
v___x_541_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__14));
v___x_542_ = l_Lean_Expr_isConstOf(v___x_540_, v___x_541_);
if (v___x_542_ == 0)
{
uint8_t v___x_543_; 
v___x_543_ = l_Lean_Expr_isApp(v___x_540_);
if (v___x_543_ == 0)
{
lean_dec_ref(v___x_540_);
v___y_513_ = v___y_450_;
v___y_514_ = v___y_451_;
v___y_515_ = v___y_452_;
v___y_516_ = v___y_453_;
goto v___jp_512_;
}
else
{
lean_object* v___x_544_; lean_object* v___x_545_; uint8_t v___x_546_; 
v___x_544_ = l_Lean_Expr_appFnCleanup___redArg(v___x_540_);
lean_dec_ref(v___x_540_);
v___x_545_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__15));
v___x_546_ = l_Lean_Expr_isConstOf(v___x_544_, v___x_545_);
lean_dec_ref(v___x_544_);
if (v___x_546_ == 0)
{
v___y_513_ = v___y_450_;
v___y_514_ = v___y_451_;
v___y_515_ = v___y_452_;
v___y_516_ = v___y_453_;
goto v___jp_512_;
}
else
{
lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___y_552_; uint8_t v___x_554_; 
lean_del_object(v___x_476_);
v___x_547_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__17));
v___x_548_ = l_Lean_Expr_getAppFn(v_val_474_);
v___x_549_ = l_Lean_Expr_constLevels_x21(v___x_548_);
lean_dec_ref(v___x_548_);
v___x_550_ = l_Lean_mkConst(v___x_547_, v___x_549_);
v___x_554_ = l_Lean_Expr_isApp(v_val_474_);
if (v___x_554_ == 0)
{
lean_object* v___x_555_; 
v___x_555_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__18));
v___y_552_ = v___x_555_;
goto v___jp_551_;
}
else
{
lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_556_ = l_Lean_Expr_getAppNumArgs(v_val_474_);
v___x_557_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_556_, v_val_474_);
lean_dec(v___x_556_);
v___y_552_ = v___x_557_;
goto v___jp_551_;
}
v___jp_551_:
{
lean_object* v___x_553_; 
v___x_553_ = l_Lean_mkAppN(v___x_550_, v___y_552_);
lean_dec_ref(v___y_552_);
v_h_479_ = v___x_553_;
v___y_480_ = v___y_450_;
v___y_481_ = v___y_451_;
v___y_482_ = v___y_452_;
v___y_483_ = v___y_453_;
goto v___jp_478_;
}
}
}
}
else
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___y_563_; uint8_t v___x_565_; 
lean_dec_ref(v___x_540_);
lean_del_object(v___x_476_);
v___x_558_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__19));
v___x_559_ = l_Lean_Expr_getAppFn(v_val_474_);
v___x_560_ = l_Lean_Expr_constLevels_x21(v___x_559_);
lean_dec_ref(v___x_559_);
v___x_561_ = l_Lean_mkConst(v___x_558_, v___x_560_);
v___x_565_ = l_Lean_Expr_isApp(v_val_474_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; 
v___x_566_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__18));
v___y_563_ = v___x_566_;
goto v___jp_562_;
}
else
{
lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_567_ = l_Lean_Expr_getAppNumArgs(v_val_474_);
v___x_568_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_567_, v_val_474_);
lean_dec(v___x_567_);
v___y_563_ = v___x_568_;
goto v___jp_562_;
}
v___jp_562_:
{
lean_object* v___x_564_; 
v___x_564_ = l_Lean_mkAppN(v___x_561_, v___y_563_);
lean_dec_ref(v___y_563_);
v_h_479_ = v___x_564_;
v___y_480_ = v___y_450_;
v___y_481_ = v___y_451_;
v___y_482_ = v___y_452_;
v___y_483_ = v___y_453_;
goto v___jp_478_;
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
uint8_t v_tag_569_; 
lean_del_object(v___x_476_);
lean_dec(v_val_474_);
lean_dec_ref(v___f_471_);
lean_dec_ref(v___x_467_);
lean_dec(v_mvarId_448_);
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_528_, v_tag_569_};
return _res;
}
v___jp_478_:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_484_ = l_Lean_Expr_appFn_x21(v_val_474_);
v___x_485_ = l_Lean_Expr_appArg_x21(v___x_484_);
lean_dec_ref(v___x_484_);
v___x_486_ = l_Lean_Expr_appArg_x21(v_val_474_);
lean_dec(v_val_474_);
lean_inc_ref(v___x_486_);
lean_inc_ref(v___x_485_);
v___x_487_ = l_Lean_Expr_app___override(v___x_485_, v___x_486_);
v___x_488_ = lean_infer_type(v___x_487_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
if (lean_ptr_tag(v___x_488_) == 0)
{
lean_object* v_a_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___y_492_; uint8_t v___y_493_; 
v_a_489_ = lean_ctor_get(v___x_488_, 0);
lean_inc(v_a_489_);
lean_dec_ref_known(v___x_488_, 1);
v___x_490_ = l_Lean_Expr_bindingDomain_x21(v_a_489_);
lean_dec(v_a_489_);
v___x_491_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__6));
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(v___x_490_, v___x_491_, v___f_471_, v___x_468_, v___x_468_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
if (v___y_493_ == 0)
{
lean_object* v___x_494_; lean_object* v___y_495_; uint8_t v___y_496_; 
v___x_494_ = l_Lean_mkAppB(v___x_485_, v___x_486_, v___y_492_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_494_, v___x_467_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v___y_495_ = _res.v0;
v___y_496_ = _res.v1;
}
if (v___y_496_ == 0)
{
lean_object* v___x_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
v___x_497_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_495_, v___x_497_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
lean_object* v___y_500_; uint8_t v___y_501_; 
lean_inc(v___y_498_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v_h_479_, v___y_498_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
lean_object* v___y_502_; uint8_t v___y_503_; lean_object* v___x_504_; uint8_t v_tag_505_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___redArg(v_mvarId_448_, v___y_500_, v___y_481_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
lean_dec(v___y_502_);
v___x_504_ = l_Lean_Expr_mvarId_x21(v___y_498_);
lean_dec(v___y_498_);
v_tag_505_ = 0;
struct lean_results_1 _res = {v___x_504_, v_tag_505_};
return _res;
}
else
{
uint8_t v_tag_506_; 
lean_dec(v___y_498_);
lean_dec(v_mvarId_448_);
v_tag_506_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_506_};
return _res;
}
}
else
{
uint8_t v_tag_507_; 
lean_dec_ref(v_h_479_);
lean_dec(v_mvarId_448_);
v_tag_507_ = 1;
struct lean_results_1 _res = {v___y_498_, v_tag_507_};
return _res;
}
}
else
{
uint8_t v_tag_508_; 
lean_dec_ref(v_h_479_);
lean_dec(v_mvarId_448_);
v_tag_508_ = 1;
struct lean_results_1 _res = {v___y_495_, v_tag_508_};
return _res;
}
}
else
{
uint8_t v_tag_509_; 
lean_dec_ref(v___x_486_);
lean_dec_ref(v___x_485_);
lean_dec_ref(v_h_479_);
lean_dec_ref(v___x_467_);
lean_dec(v_mvarId_448_);
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_492_, v_tag_509_};
return _res;
}
}
else
{
lean_object* v_a_510_; uint8_t v_tag_511_; 
lean_dec_ref(v___x_486_);
lean_dec_ref(v___x_485_);
lean_dec_ref(v_h_479_);
lean_dec_ref(v___f_471_);
lean_dec_ref(v___x_467_);
lean_dec(v_mvarId_448_);
v_a_510_ = lean_ctor_get(v___x_488_, 0);
lean_inc(v_a_510_);
lean_dec_ref_known(v___x_488_, 1);
v_tag_511_ = 1;
struct lean_results_1 _res = {v_a_510_, v_tag_511_};
return _res;
}
}
v___jp_512_:
{
lean_object* v___x_517_; lean_object* v___x_519_; 
v___x_517_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__8));
lean_inc(v_mvarId_448_);
if (v_isShared_477_ == 0)
{
lean_ctor_set(v___x_476_, 0, v_mvarId_448_);
v___x_519_ = v___x_476_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_mvarId_448_);
v___x_519_ = v_reuseFailAlloc_527_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___y_524_; uint8_t v___y_525_; 
v___x_520_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__10, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__10);
lean_inc(v_val_474_);
v___x_521_ = l_Lean_MessageData_ofExpr(v_val_474_);
v___x_522_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_522_, 0, v___x_520_);
lean_ctor_set(v___x_522_, 1, v___x_521_);
v___x_523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_517_, v___x_519_, v___x_523_, v___y_513_, v___y_514_, v___y_515_, v___y_516_);
v___y_524_ = _res.v0;
v___y_525_ = _res.v1;
}
lean_dec_ref_known(v___x_523_, 1);
if (v___y_525_ == 0)
{
v_h_479_ = v___y_524_;
v___y_480_ = v___y_513_;
v___y_481_ = v___y_514_;
v___y_482_ = v___y_515_;
v___y_483_ = v___y_516_;
goto v___jp_478_;
}
else
{
uint8_t v_tag_526_; 
lean_dec(v_val_474_);
lean_dec_ref(v___f_471_);
lean_dec_ref(v___x_467_);
lean_dec(v_mvarId_448_);
v_tag_526_ = 1;
struct lean_results_1 _res = {v___y_524_, v_tag_526_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
lean_dec(v___y_472_);
lean_dec_ref(v___f_471_);
lean_dec_ref(v___x_467_);
lean_dec(v_mvarId_448_);
v___x_571_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__21, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__21_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__21);
v___x_572_ = l_Lean_MessageData_ofExpr(v___x_466_);
v___x_573_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_573_, 0, v___x_571_);
lean_ctor_set(v___x_573_, 1, v___x_572_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg(v___x_573_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
}
}
else
{
uint8_t v_tag_576_; 
lean_dec_ref(v___f_471_);
lean_dec_ref(v___x_467_);
lean_dec_ref(v___x_466_);
lean_dec(v_mvarId_448_);
v_tag_576_ = 1;
struct lean_results_1 _res = {v___y_472_, v_tag_576_};
return _res;
}
}
}
else
{
uint8_t v_tag_577_; 
lean_dec_ref(v___x_449_);
lean_dec(v_mvarId_448_);
v_tag_577_ = 1;
struct lean_results_1 _res = {v___y_455_, v_tag_577_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___boxed(lean_object* v_mvarId_578_, lean_object* v___x_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_){
_start:
{
lean_object* v_res_585_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2(v_mvarId_578_, v___x_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_);
v_res_585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_585_, 0, _res.v0);
}
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
return v_res_585_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq(lean_object* v_mvarId_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_){
_start:
{
lean_object* v___x_592_; lean_object* v___f_593_; 
v___x_592_ = l_Lean_instInhabitedExpr;
lean_inc(v_mvarId_586_);
v___f_593_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___boxed), 7, 2);
lean_closure_set(v___f_593_, 0, v_mvarId_586_);
lean_closure_set(v___f_593_, 1, v___x_592_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__4___redArg(v_mvarId_586_, v___f_593_, v_a_587_, v_a_588_, v_a_589_, v_a_590_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___boxed(lean_object* v_mvarId_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_){
_start:
{
lean_object* v_res_602_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq(v_mvarId_596_, v_a_597_, v_a_598_, v_a_599_, v_a_600_);
v_res_602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_602_, 0, _res.v0);
}
lean_dec(v_a_600_);
lean_dec_ref(v_a_599_);
lean_dec(v_a_598_);
lean_dec_ref(v_a_597_);
return v_res_602_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2(lean_object* v_mvarId_603_, lean_object* v_val_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___redArg(v_mvarId_603_, v_val_604_, v___y_606_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2___boxed(lean_object* v_mvarId_612_, lean_object* v_val_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2(v_mvarId_612_, v_val_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v_res_619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_619_, 0, _res.v0);
}
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
return v_res_619_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3(lean_object* v_00_u03b1_620_, lean_object* v_msg_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg(v_msg_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___boxed(lean_object* v_00_u03b1_629_, lean_object* v_msg_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
lean_object* v_res_636_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3(v_00_u03b1_629_, v_msg_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec(v___y_634_);
lean_dec_ref(v___y_633_);
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2(lean_object* v_00_u03b2_637_, lean_object* v_x_638_, lean_object* v_x_639_, lean_object* v_x_640_){
_start:
{
lean_object* v___x_641_; 
v___x_641_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2___redArg(v_x_638_, v_x_639_, v_x_640_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4(lean_object* v_00_u03b2_642_, lean_object* v_x_643_, size_t v_x_644_, size_t v_x_645_, lean_object* v_x_646_, lean_object* v_x_647_){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___redArg(v_x_643_, v_x_644_, v_x_645_, v_x_646_, v_x_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4___boxed(lean_object* v_00_u03b2_649_, lean_object* v_x_650_, lean_object* v_x_651_, lean_object* v_x_652_, lean_object* v_x_653_, lean_object* v_x_654_){
_start:
{
size_t v_x_6147__boxed_655_; size_t v_x_6148__boxed_656_; lean_object* v_res_657_; 
v_x_6147__boxed_655_ = lean_unbox_usize(v_x_651_);
lean_dec(v_x_651_);
v_x_6148__boxed_656_ = lean_unbox_usize(v_x_652_);
lean_dec(v_x_652_);
v_res_657_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4(v_00_u03b2_649_, v_x_650_, v_x_6147__boxed_655_, v_x_6148__boxed_656_, v_x_653_, v_x_654_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_658_, lean_object* v_n_659_, lean_object* v_k_660_, lean_object* v_v_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7___redArg(v_n_659_, v_k_660_, v_v_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_663_, size_t v_depth_664_, lean_object* v_keys_665_, lean_object* v_vals_666_, lean_object* v_heq_667_, lean_object* v_i_668_, lean_object* v_entries_669_){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___redArg(v_depth_664_, v_keys_665_, v_vals_666_, v_i_668_, v_entries_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8___boxed(lean_object* v_00_u03b2_671_, lean_object* v_depth_672_, lean_object* v_keys_673_, lean_object* v_vals_674_, lean_object* v_heq_675_, lean_object* v_i_676_, lean_object* v_entries_677_){
_start:
{
size_t v_depth_boxed_678_; lean_object* v_res_679_; 
v_depth_boxed_678_ = lean_unbox_usize(v_depth_672_);
lean_dec(v_depth_672_);
v_res_679_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__8(v_00_u03b2_671_, v_depth_boxed_678_, v_keys_673_, v_vals_674_, v_heq_675_, v_i_676_, v_entries_677_);
lean_dec_ref(v_vals_674_);
lean_dec_ref(v_keys_673_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7_spec__8(lean_object* v_00_u03b2_680_, lean_object* v_x_681_, lean_object* v_x_682_, lean_object* v_x_683_, lean_object* v_x_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__2_spec__2_spec__4_spec__7_spec__8___redArg(v_x_681_, v_x_682_, v_x_683_, v_x_684_);
return v___x_685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___redArg(lean_object* v_e_686_, lean_object* v_maxFVars_687_, lean_object* v_k_688_, uint8_t v_cleanupAnnotations_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
lean_object* v___f_695_; uint8_t v___x_696_; uint8_t v___x_697_; lean_object* v___x_698_; lean_object* v___y_699_; uint8_t v___y_700_; 
v___f_695_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_695_, 0, v_k_688_);
v___x_696_ = 1;
v___x_697_ = 0;
v___x_698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_698_, 0, v_maxFVars_687_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_686_, v___x_696_, v___x_697_, v___x_696_, v___x_697_, v___x_698_, v___f_695_, v_cleanupAnnotations_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_);
v___y_699_ = _res.v0;
v___y_700_ = _res.v1;
}
lean_dec_ref_known(v___x_698_, 1);
if (v___y_700_ == 0)
{
uint8_t v_tag_701_; 
v_tag_701_ = 0;
struct lean_results_1 _res = {v___y_699_, v_tag_701_};
return _res;
}
else
{
uint8_t v_tag_702_; 
v_tag_702_ = 1;
struct lean_results_1 _res = {v___y_699_, v_tag_702_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___redArg___boxed(lean_object* v_e_703_, lean_object* v_maxFVars_704_, lean_object* v_k_705_, lean_object* v_cleanupAnnotations_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_712_; lean_object* v_res_713_; 
v_cleanupAnnotations_boxed_712_ = lean_unbox(v_cleanupAnnotations_706_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___redArg(v_e_703_, v_maxFVars_704_, v_k_705_, v_cleanupAnnotations_boxed_712_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v_res_713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_713_, 0, _res.v0);
}
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
return v_res_713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0(lean_object* v_00_u03b1_714_, lean_object* v_e_715_, lean_object* v_maxFVars_716_, lean_object* v_k_717_, uint8_t v_cleanupAnnotations_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_){
_start:
{
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___redArg(v_e_715_, v_maxFVars_716_, v_k_717_, v_cleanupAnnotations_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___boxed(lean_object* v_00_u03b1_726_, lean_object* v_e_727_, lean_object* v_maxFVars_728_, lean_object* v_k_729_, lean_object* v_cleanupAnnotations_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_736_; lean_object* v_res_737_; 
v_cleanupAnnotations_boxed_736_ = lean_unbox(v_cleanupAnnotations_730_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0(v_00_u03b1_726_, v_e_727_, v_maxFVars_728_, v_k_729_, v_cleanupAnnotations_boxed_736_, v___y_731_, v___y_732_, v___y_733_, v___y_734_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
lean_dec(v___y_734_);
lean_dec_ref(v___y_733_);
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive___lam__0(lean_object* v___x_738_, lean_object* v_xs_739_, lean_object* v_t_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_){
_start:
{
lean_object* v___x_749_; uint8_t v___x_750_; 
v___x_749_ = lean_array_get_size(v_xs_739_);
v___x_750_ = lean_nat_dec_eq(v___x_749_, v___x_738_);
if (v___x_750_ == 0)
{
goto v___jp_746_;
}
else
{
uint8_t v___x_751_; 
v___x_751_ = l_Lean_Expr_isForall(v_t_740_);
if (v___x_751_ == 0)
{
goto v___jp_746_;
}
else
{
lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_752_ = l_Lean_Expr_bindingBody_x21(v_t_740_);
v___x_753_ = lean_unsigned_to_nat(0u);
v___x_754_ = lean_expr_has_loose_bvar(v___x_752_, v___x_753_);
if (v___x_754_ == 0)
{
uint8_t v___x_755_; lean_object* v___y_756_; uint8_t v___y_757_; 
v___x_755_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_739_, v___x_752_, v___x_754_, v___x_751_, v___x_754_, v___x_751_, v___x_755_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
v___y_756_ = _res.v0;
v___y_757_ = _res.v1;
}
if (v___y_757_ == 0)
{
lean_object* v___x_758_; uint8_t v_tag_759_; 
v___x_758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_758_, 0, v___y_756_);
v_tag_759_ = 0;
struct lean_results_1 _res = {v___x_758_, v_tag_759_};
return _res;
}
else
{
uint8_t v_tag_760_; 
v_tag_760_ = 1;
struct lean_results_1 _res = {v___y_756_, v_tag_760_};
return _res;
}
}
else
{
lean_dec_ref(v___x_752_);
goto v___jp_746_;
}
}
}
v___jp_746_:
{
lean_object* v___x_747_; uint8_t v_tag_748_; 
v___x_747_ = lean_box(0);
v_tag_748_ = 0;
struct lean_results_1 _res = {v___x_747_, v_tag_748_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive___lam__0___boxed(lean_object* v___x_761_, lean_object* v_xs_762_, lean_object* v_t_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
lean_object* v_res_769_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive___lam__0(v___x_761_, v_xs_762_, v_t_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v_res_769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_769_, 0, _res.v0);
}
lean_dec(v___y_767_);
lean_dec_ref(v___y_766_);
lean_dec(v___y_765_);
lean_dec_ref(v___y_764_);
lean_dec_ref(v_t_763_);
lean_dec_ref(v_xs_762_);
lean_dec(v___x_761_);
return v_res_769_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive(lean_object* v_matcherApp_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_){
_start:
{
lean_object* v_motive_776_; lean_object* v_discrs_777_; lean_object* v___x_778_; lean_object* v___f_779_; uint8_t v___x_780_; 
v_motive_776_ = lean_ctor_get(v_matcherApp_770_, 4);
lean_inc_ref(v_motive_776_);
v_discrs_777_ = lean_ctor_get(v_matcherApp_770_, 5);
lean_inc_ref(v_discrs_777_);
lean_dec_ref(v_matcherApp_770_);
v___x_778_ = lean_array_get_size(v_discrs_777_);
lean_dec_ref(v_discrs_777_);
v___f_779_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive___lam__0___boxed), 8, 1);
lean_closure_set(v___f_779_, 0, v___x_778_);
v___x_780_ = 0;
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___redArg(v_motive_776_, v___x_778_, v___f_779_, v___x_780_, v_a_771_, v_a_772_, v_a_773_, v_a_774_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive___boxed(lean_object* v_matcherApp_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_){
_start:
{
lean_object* v_res_789_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive(v_matcherApp_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_);
v_res_789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_789_, 0, _res.v0);
}
lean_dec(v_a_787_);
lean_dec_ref(v_a_786_);
lean_dec(v_a_785_);
lean_dec_ref(v_a_784_);
return v_res_789_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___redArg(lean_object* v_e_790_, lean_object* v___y_791_){
_start:
{
lean_object* v___x_793_; lean_object* v_env_794_; uint8_t v___x_795_; uint8_t v_tag_796_; lean_object* v___x_797_; 
v___x_793_ = lean_st_ref_get(v___y_791_);
v_env_794_ = lean_ctor_get(v___x_793_, 0);
lean_inc_ref(v_env_794_);
lean_dec(v___x_793_);
v___x_795_ = l_Lean_Meta_isMatcherAppCore(v_env_794_, v_e_790_);
lean_dec_ref(v_env_794_);
v_tag_796_ = 0;
v___x_797_ = lean_box(v___x_795_);
struct lean_results_1 _res = {v___x_797_, v_tag_796_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___redArg___boxed(lean_object* v_e_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v_res_801_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___redArg(v_e_798_, v___y_799_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v___y_799_);
lean_dec_ref(v_e_798_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0(lean_object* v_e_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_){
_start:
{
return l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___redArg(v_e_802_, v___y_806_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___boxed(lean_object* v_e_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
lean_object* v_res_816_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0(v_e_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_);
v_res_816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_816_, 0, _res.v0);
}
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec_ref(v_e_810_);
return v_res_816_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__1(lean_object* v_msg_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
lean_object* v___f_823_; lean_object* v___x_413__overap_824_; lean_object* v___x_825_; 
v___f_823_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0___closed__0));
v___x_413__overap_824_ = lean_panic_fn_borrowed(v___f_823_, v_msg_817_);
lean_inc(v___y_821_);
lean_inc_ref(v___y_820_);
lean_inc(v___y_819_);
lean_inc_ref(v___y_818_);
v___x_825_ = lean_apply_5(v___x_413__overap_824_, v___y_818_, v___y_819_, v___y_820_, v___y_821_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_825_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_825_);
lean_dec_ref(v___x_825_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__1___boxed(lean_object* v_msg_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_){
_start:
{
lean_object* v_res_832_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__1(v_msg_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
v_res_832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_832_, 0, _res.v0);
}
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__2(size_t v_sz_833_, size_t v_i_834_, lean_object* v_bs_835_){
_start:
{
uint8_t v___x_836_; 
v___x_836_ = lean_usize_dec_lt(v_i_834_, v_sz_833_);
if (v___x_836_ == 0)
{
return v_bs_835_;
}
else
{
lean_object* v_v_837_; lean_object* v_toInductionSubgoal_838_; lean_object* v_mvarId_839_; lean_object* v___x_840_; lean_object* v_bs_x27_841_; size_t v___x_842_; size_t v___x_843_; lean_object* v___x_844_; 
v_v_837_ = lean_array_uget_borrowed(v_bs_835_, v_i_834_);
v_toInductionSubgoal_838_ = lean_ctor_get(v_v_837_, 0);
v_mvarId_839_ = lean_ctor_get(v_toInductionSubgoal_838_, 0);
lean_inc(v_mvarId_839_);
v___x_840_ = lean_unsigned_to_nat(0u);
v_bs_x27_841_ = lean_array_uset(v_bs_835_, v_i_834_, v___x_840_);
v___x_842_ = ((size_t)1ULL);
v___x_843_ = lean_usize_add(v_i_834_, v___x_842_);
v___x_844_ = lean_array_uset(v_bs_x27_841_, v_i_834_, v_mvarId_839_);
v_i_834_ = v___x_843_;
v_bs_835_ = v___x_844_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__2___boxed(lean_object* v_sz_846_, lean_object* v_i_847_, lean_object* v_bs_848_){
_start:
{
size_t v_sz_boxed_849_; size_t v_i_boxed_850_; lean_object* v_res_851_; 
v_sz_boxed_849_ = lean_unbox_usize(v_sz_846_);
lean_dec(v_sz_846_);
v_i_boxed_850_ = lean_unbox_usize(v_i_847_);
lean_dec(v_i_847_);
v_res_851_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__2(v_sz_boxed_849_, v_i_boxed_850_, v_bs_848_);
return v_res_851_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__2(void){
_start:
{
lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_854_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__1));
v___x_855_ = lean_unsigned_to_nat(4u);
v___x_856_ = lean_unsigned_to_nat(79u);
v___x_857_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__0));
v___x_858_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__2));
v___x_859_ = l_mkPanicMessageWithDecl(v___x_858_, v___x_857_, v___x_856_, v___x_855_, v___x_854_);
return v___x_859_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn(lean_object* v_mvarId_862_, lean_object* v_e_863_, lean_object* v_matcherInfo_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_){
_start:
{
lean_object* v___x_870_; lean_object* v___y_871_; uint8_t v___y_872_; lean_object* v___y_874_; uint8_t v___x_896_; 
v___x_870_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__0___redArg(v_e_863_, v_a_868_);
v___y_871_ = _res.v0;
v___y_872_ = _res.v1;
}
v___x_896_ = lean_unbox(v___y_871_);
if (v___x_896_ == 0)
{
uint8_t v___x_897_; 
v___x_897_ = l_Lean_Expr_isApp(v_e_863_);
if (v___x_897_ == 0)
{
lean_object* v___x_898_; 
lean_dec_ref(v_e_863_);
v___x_898_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__18));
v___y_874_ = v___x_898_;
goto v___jp_873_;
}
else
{
lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_899_ = l_Lean_Expr_getAppNumArgs(v_e_863_);
v___x_900_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_899_, v_e_863_);
lean_dec_ref(v_e_863_);
lean_dec(v___x_899_);
v___y_874_ = v___x_900_;
goto v___jp_873_;
}
}
else
{
lean_dec(v___y_871_);
return l_Lean_Meta_Split_splitMatch(v_mvarId_862_, v_e_863_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
}
v___jp_873_:
{
lean_object* v_numParams_875_; lean_object* v_numDiscrs_876_; lean_object* v___x_877_; lean_object* v___x_878_; uint8_t v___x_879_; 
v_numParams_875_ = lean_ctor_get(v_matcherInfo_864_, 0);
v_numDiscrs_876_ = lean_ctor_get(v_matcherInfo_864_, 1);
v___x_877_ = lean_nat_add(v_numParams_875_, v_numDiscrs_876_);
v___x_878_ = lean_array_get(v___x_870_, v___y_874_, v___x_877_);
lean_dec(v___x_877_);
lean_dec_ref(v___y_874_);
v___x_879_ = l_Lean_Expr_isFVar(v___x_878_);
if (v___x_879_ == 0)
{
lean_object* v___x_880_; 
lean_dec(v___x_878_);
lean_dec(v___y_871_);
lean_dec(v_mvarId_862_);
v___x_880_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__2, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__2);
return l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__1(v___x_880_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
}
else
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; uint8_t v___x_887_; lean_object* v___y_888_; uint8_t v___y_889_; 
v___x_883_ = l_Lean_Expr_fvarId_x21(v___x_878_);
lean_dec(v___x_878_);
v___x_884_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___closed__3));
v___x_885_ = lean_box(0);
v___x_886_ = lean_unbox(v___y_871_);
v___x_887_ = lean_unbox(v___y_871_);
lean_dec(v___y_871_);
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v_mvarId_862_, v___x_883_, v___x_884_, v___x_886_, v___x_885_, v___x_887_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
v___y_888_ = _res.v0;
v___y_889_ = _res.v1;
}
if (v___y_889_ == 0)
{
size_t v_sz_890_; size_t v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; uint8_t v_tag_894_; 
v_sz_890_ = lean_array_size(v___y_888_);
v___x_891_ = ((size_t)0ULL);
v___x_892_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn_spec__2(v_sz_890_, v___x_891_, v___y_888_);
v___x_893_ = lean_array_to_list(v___x_892_);
v_tag_894_ = 0;
struct lean_results_1 _res = {v___x_893_, v_tag_894_};
return _res;
}
else
{
uint8_t v_tag_895_; 
v_tag_895_ = 1;
struct lean_results_1 _res = {v___y_888_, v_tag_895_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn___boxed(lean_object* v_mvarId_903_, lean_object* v_e_904_, lean_object* v_matcherInfo_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_){
_start:
{
lean_object* v_res_911_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn(v_mvarId_903_, v_e_904_, v_matcherInfo_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_);
v_res_911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_911_, 0, _res.v0);
}
lean_dec(v_a_909_);
lean_dec_ref(v_a_908_);
lean_dec(v_a_907_);
lean_dec_ref(v_a_906_);
lean_dec_ref(v_matcherInfo_905_);
return v_res_911_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__1(lean_object* v_msg_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
lean_object* v___f_918_; lean_object* v___x_11092__overap_919_; lean_object* v___x_920_; 
v___f_918_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__0___closed__0));
v___x_11092__overap_919_ = lean_panic_fn_borrowed(v___f_918_, v_msg_912_);
lean_inc(v___y_916_);
lean_inc_ref(v___y_915_);
lean_inc(v___y_914_);
lean_inc_ref(v___y_913_);
v___x_920_ = lean_apply_5(v___x_11092__overap_919_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_920_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_920_);
lean_dec_ref(v___x_920_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__1___boxed(lean_object* v_msg_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
lean_object* v_res_927_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__1(v_msg_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
v_res_927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_927_, 0, _res.v0);
}
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
return v_res_927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___redArg(lean_object* v_type_928_, lean_object* v_k_929_, uint8_t v_cleanupAnnotations_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
lean_object* v___f_936_; uint8_t v___x_937_; lean_object* v___x_938_; lean_object* v___y_939_; uint8_t v___y_940_; 
v___f_936_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_936_, 0, v_k_929_);
v___x_937_ = 0;
v___x_938_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_937_, v___x_938_, v_type_928_, v___f_936_, v_cleanupAnnotations_930_, v___x_937_, v___y_931_, v___y_932_, v___y_933_, v___y_934_);
v___y_939_ = _res.v0;
v___y_940_ = _res.v1;
}
if (v___y_940_ == 0)
{
uint8_t v_tag_941_; 
v_tag_941_ = 0;
struct lean_results_1 _res = {v___y_939_, v_tag_941_};
return _res;
}
else
{
uint8_t v_tag_942_; 
v_tag_942_ = 1;
struct lean_results_1 _res = {v___y_939_, v_tag_942_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___redArg___boxed(lean_object* v_type_943_, lean_object* v_k_944_, lean_object* v_cleanupAnnotations_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_951_; lean_object* v_res_952_; 
v_cleanupAnnotations_boxed_951_ = lean_unbox(v_cleanupAnnotations_945_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___redArg(v_type_943_, v_k_944_, v_cleanupAnnotations_boxed_951_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
v_res_952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_952_, 0, _res.v0);
}
lean_dec(v___y_949_);
lean_dec_ref(v___y_948_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
return v_res_952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2(lean_object* v_00_u03b1_953_, lean_object* v_type_954_, lean_object* v_k_955_, uint8_t v_cleanupAnnotations_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___redArg(v_type_954_, v_k_955_, v_cleanupAnnotations_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___boxed(lean_object* v_00_u03b1_964_, lean_object* v_type_965_, lean_object* v_k_966_, lean_object* v_cleanupAnnotations_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_973_; lean_object* v_res_974_; 
v_cleanupAnnotations_boxed_973_ = lean_unbox(v_cleanupAnnotations_967_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2(v_00_u03b1_964_, v_type_965_, v_k_966_, v_cleanupAnnotations_boxed_973_, v___y_968_, v___y_969_, v___y_970_, v___y_971_);
v_res_974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_974_, 0, _res.v0);
}
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
return v_res_974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg(lean_object* v_e_975_, lean_object* v___y_976_){
_start:
{
uint8_t v___x_978_; 
v___x_978_ = l_Lean_Expr_hasMVar(v_e_975_);
if (v___x_978_ == 0)
{
uint8_t v_tag_979_; 
v_tag_979_ = 0;
struct lean_results_1 _res = {v_e_975_, v_tag_979_};
return _res;
}
else
{
lean_object* v___x_980_; lean_object* v_mctx_981_; lean_object* v___x_982_; lean_object* v_fst_983_; lean_object* v_snd_984_; lean_object* v___x_985_; lean_object* v_cache_986_; lean_object* v_zetaDeltaFVarIds_987_; lean_object* v_postponed_988_; lean_object* v_diag_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_998_; 
v___x_980_ = lean_st_ref_get(v___y_976_);
v_mctx_981_ = lean_ctor_get(v___x_980_, 0);
lean_inc_ref(v_mctx_981_);
lean_dec(v___x_980_);
v___x_982_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_975_, v_mctx_981_);
v_fst_983_ = lean_ctor_get(v___x_982_, 0);
lean_inc(v_fst_983_);
v_snd_984_ = lean_ctor_get(v___x_982_, 1);
lean_inc(v_snd_984_);
lean_dec_ref(v___x_982_);
v___x_985_ = lean_st_ref_take(v___y_976_);
v_cache_986_ = lean_ctor_get(v___x_985_, 1);
v_zetaDeltaFVarIds_987_ = lean_ctor_get(v___x_985_, 2);
v_postponed_988_ = lean_ctor_get(v___x_985_, 3);
v_diag_989_ = lean_ctor_get(v___x_985_, 4);
v_isSharedCheck_998_ = !lean_is_exclusive(v___x_985_);
if (v_isSharedCheck_998_ == 0)
{
lean_object* v_unused_999_; 
v_unused_999_ = lean_ctor_get(v___x_985_, 0);
lean_dec(v_unused_999_);
v___x_991_ = v___x_985_;
v_isShared_992_ = v_isSharedCheck_998_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_diag_989_);
lean_inc(v_postponed_988_);
lean_inc(v_zetaDeltaFVarIds_987_);
lean_inc(v_cache_986_);
lean_dec(v___x_985_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_998_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_994_; 
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 0, v_snd_984_);
v___x_994_ = v___x_991_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v_snd_984_);
lean_ctor_set(v_reuseFailAlloc_997_, 1, v_cache_986_);
lean_ctor_set(v_reuseFailAlloc_997_, 2, v_zetaDeltaFVarIds_987_);
lean_ctor_set(v_reuseFailAlloc_997_, 3, v_postponed_988_);
lean_ctor_set(v_reuseFailAlloc_997_, 4, v_diag_989_);
v___x_994_ = v_reuseFailAlloc_997_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v___x_995_; uint8_t v_tag_996_; 
v___x_995_ = lean_st_ref_put(v___y_976_, v___x_994_);
v_tag_996_ = 0;
struct lean_results_1 _res = {v_fst_983_, v_tag_996_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg___boxed(lean_object* v_e_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_){
_start:
{
lean_object* v_res_1003_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg(v_e_1000_, v___y_1001_);
v_res_1003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1003_, 0, _res.v0);
}
lean_dec(v___y_1001_);
return v_res_1003_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6(lean_object* v_e_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg(v_e_1004_, v___y_1006_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___boxed(lean_object* v_e_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
lean_object* v_res_1018_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6(v_e_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
v_res_1018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1018_, 0, _res.v0);
}
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec(v___y_1014_);
lean_dec_ref(v___y_1013_);
return v_res_1018_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__0(lean_object* v_x_1019_, lean_object* v_motiveBody_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
return l_Lean_Meta_getLevel(v_motiveBody_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__0___boxed(lean_object* v_x_1028_, lean_object* v_motiveBody_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v_res_1035_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__0(v_x_1028_, v_motiveBody_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
v_res_1035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1035_, 0, _res.v0);
}
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec_ref(v_x_1028_);
return v_res_1035_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__1(lean_object* v___x_1036_, lean_object* v___x_1037_, lean_object* v_alpha_1038_, uint8_t v___x_1039_, lean_object* v_xs_1040_, lean_object* v_x_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; uint8_t v___x_1050_; uint8_t v___x_1051_; uint8_t v___x_1052_; 
v___x_1047_ = l_Lean_Level_ofNat(v___x_1036_);
v___x_1048_ = l_Lean_Expr_sort___override(v___x_1047_);
v___x_1049_ = l_Lean_Expr_forallE___override(v___x_1037_, v_alpha_1038_, v___x_1048_, v___x_1039_);
v___x_1050_ = 0;
v___x_1051_ = 1;
v___x_1052_ = 1;
return l_Lean_Meta_mkForallFVars(v_xs_1040_, v___x_1049_, v___x_1050_, v___x_1051_, v___x_1051_, v___x_1052_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__1___boxed(lean_object* v___x_1055_, lean_object* v___x_1056_, lean_object* v_alpha_1057_, lean_object* v___x_1058_, lean_object* v_xs_1059_, lean_object* v_x_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
uint8_t v___x_14442__boxed_1066_; lean_object* v_res_1067_; 
v___x_14442__boxed_1066_ = lean_unbox(v___x_1058_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__1(v___x_1055_, v___x_1056_, v_alpha_1057_, v___x_14442__boxed_1066_, v_xs_1059_, v_x_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
v_res_1067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1067_, 0, _res.v0);
}
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec_ref(v_x_1060_);
lean_dec_ref(v_xs_1059_);
lean_dec(v___x_1055_);
return v_res_1067_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2(lean_object* v___x_1074_, lean_object* v___x_1075_, lean_object* v_rel_1076_, lean_object* v___x_1077_, lean_object* v_beta_1078_, uint8_t v___x_1079_, lean_object* v_alpha_1080_, uint8_t v___x_1081_, lean_object* v_xs_1082_, lean_object* v_x_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___y_1098_; uint8_t v___y_1099_; 
v___x_1089_ = l_Lean_mkAppN(v___x_1074_, v_xs_1082_);
v___x_1090_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__1));
v___x_1091_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__3));
lean_inc_ref(v_xs_1082_);
v___x_1092_ = lean_array_push(v_xs_1082_, v___x_1075_);
v___x_1093_ = l_Lean_mkAppN(v_rel_1076_, v___x_1092_);
lean_dec_ref(v___x_1092_);
v___x_1094_ = l_Lean_Expr_bvar___override(v___x_1077_);
v___x_1095_ = l_Lean_Expr_app___override(v_beta_1078_, v___x_1094_);
v___x_1096_ = l_Lean_Expr_forallE___override(v___x_1091_, v___x_1093_, v___x_1095_, v___x_1079_);
v___x_1097_ = l_Lean_Expr_forallE___override(v___x_1090_, v_alpha_1080_, v___x_1096_, v___x_1079_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_1097_, v___x_1089_, v___y_1086_, v___y_1087_);
v___y_1098_ = _res.v0;
v___y_1099_ = _res.v1;
}
if (v___y_1099_ == 0)
{
uint8_t v___x_1100_; uint8_t v___x_1101_; lean_object* v___y_1102_; uint8_t v___y_1103_; 
v___x_1100_ = 1;
v___x_1101_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_1082_, v___y_1098_, v___x_1081_, v___x_1100_, v___x_1081_, v___x_1100_, v___x_1101_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_);
v___y_1102_ = _res.v0;
v___y_1103_ = _res.v1;
}
lean_dec_ref(v_xs_1082_);
struct lean_results_1 _res = {v___y_1102_, v___y_1103_};
return _res;
}
else
{
lean_dec_ref(v_xs_1082_);
struct lean_results_1 _res = {v___y_1098_, v___y_1099_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___boxed(lean_object* v___x_1104_, lean_object* v___x_1105_, lean_object* v_rel_1106_, lean_object* v___x_1107_, lean_object* v_beta_1108_, lean_object* v___x_1109_, lean_object* v_alpha_1110_, lean_object* v___x_1111_, lean_object* v_xs_1112_, lean_object* v_x_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
uint8_t v___x_14502__boxed_1119_; uint8_t v___x_14503__boxed_1120_; lean_object* v_res_1121_; 
v___x_14502__boxed_1119_ = lean_unbox(v___x_1109_);
v___x_14503__boxed_1120_ = lean_unbox(v___x_1111_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2(v___x_1104_, v___x_1105_, v_rel_1106_, v___x_1107_, v_beta_1108_, v___x_14502__boxed_1119_, v_alpha_1110_, v___x_14503__boxed_1120_, v_xs_1112_, v_x_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v_res_1121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1121_, 0, _res.v0);
}
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec_ref(v_x_1113_);
return v_res_1121_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1124_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__1));
v___x_1125_ = lean_unsigned_to_nat(10u);
v___x_1126_ = lean_unsigned_to_nat(146u);
v___x_1127_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__0));
v___x_1128_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__2));
v___x_1129_ = l_mkPanicMessageWithDecl(v___x_1128_, v___x_1127_, v___x_1126_, v___x_1125_, v___x_1124_);
return v___x_1129_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1(lean_object* v___f_1130_, uint8_t v___x_1131_, lean_object* v_a_1132_, uint8_t v___x_1133_, lean_object* v_ys_1134_, lean_object* v_altBodyType_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
uint8_t v___x_1141_; 
v___x_1141_ = l_Lean_Expr_isForall(v_altBodyType_1135_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; 
lean_dec_ref(v_ys_1134_);
lean_dec_ref(v_a_1132_);
lean_dec_ref(v___f_1130_);
v___x_1142_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___closed__2);
return l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__1(v___x_1142_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
}
else
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___y_1147_; uint8_t v___y_1148_; 
v___x_1145_ = l_Lean_Expr_bindingDomain_x21(v_altBodyType_1135_);
v___x_1146_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__6));
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(v___x_1145_, v___x_1146_, v___f_1130_, v___x_1131_, v___x_1131_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v___y_1147_ = _res.v0;
v___y_1148_ = _res.v1;
}
if (v___y_1148_ == 0)
{
lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; lean_object* v___y_1152_; uint8_t v___y_1153_; 
lean_inc_ref(v_ys_1134_);
v___x_1149_ = lean_array_push(v_ys_1134_, v___y_1147_);
v___x_1150_ = l_Lean_mkAppN(v_a_1132_, v___x_1149_);
lean_dec_ref(v___x_1149_);
v___x_1151_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_ys_1134_, v___x_1150_, v___x_1131_, v___x_1133_, v___x_1131_, v___x_1133_, v___x_1151_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v___y_1152_ = _res.v0;
v___y_1153_ = _res.v1;
}
lean_dec_ref(v_ys_1134_);
struct lean_results_1 _res = {v___y_1152_, v___y_1153_};
return _res;
}
else
{
lean_dec_ref(v_ys_1134_);
lean_dec_ref(v_a_1132_);
struct lean_results_1 _res = {v___y_1147_, v___y_1148_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___boxed(lean_object* v___f_1154_, lean_object* v___x_1155_, lean_object* v_a_1156_, lean_object* v___x_1157_, lean_object* v_ys_1158_, lean_object* v_altBodyType_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
uint8_t v___x_14594__boxed_1165_; uint8_t v___x_14595__boxed_1166_; lean_object* v_res_1167_; 
v___x_14594__boxed_1165_ = lean_unbox(v___x_1155_);
v___x_14595__boxed_1166_ = lean_unbox(v___x_1157_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1(v___f_1154_, v___x_14594__boxed_1165_, v_a_1156_, v___x_14595__boxed_1166_, v_ys_1158_, v_altBodyType_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_);
v_res_1167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1167_, 0, _res.v0);
}
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
lean_dec(v___y_1161_);
lean_dec_ref(v___y_1160_);
lean_dec_ref(v_altBodyType_1159_);
return v_res_1167_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__0(lean_object* v___x_1168_, lean_object* v___x_1169_, lean_object* v_f_1170_, uint8_t v___x_1171_, uint8_t v___x_1172_, lean_object* v_ys_1173_, lean_object* v_x_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1180_ = lean_array_get_borrowed(v___x_1168_, v_ys_1173_, v___x_1169_);
lean_inc(v___x_1180_);
v___x_1181_ = l_Lean_Expr_app___override(v_f_1170_, v___x_1180_);
v___x_1182_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_ys_1173_, v___x_1181_, v___x_1171_, v___x_1172_, v___x_1171_, v___x_1172_, v___x_1182_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__0___boxed(lean_object* v___x_1185_, lean_object* v___x_1186_, lean_object* v_f_1187_, lean_object* v___x_1188_, lean_object* v___x_1189_, lean_object* v_ys_1190_, lean_object* v_x_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_){
_start:
{
uint8_t v___x_14655__boxed_1197_; uint8_t v___x_14656__boxed_1198_; lean_object* v_res_1199_; 
v___x_14655__boxed_1197_ = lean_unbox(v___x_1188_);
v___x_14656__boxed_1198_ = lean_unbox(v___x_1189_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__0(v___x_1185_, v___x_1186_, v_f_1187_, v___x_14655__boxed_1197_, v___x_14656__boxed_1198_, v_ys_1190_, v_x_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_);
v_res_1199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1199_, 0, _res.v0);
}
lean_dec(v___y_1195_);
lean_dec_ref(v___y_1194_);
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec_ref(v_x_1191_);
lean_dec_ref(v_ys_1190_);
lean_dec(v___x_1186_);
lean_dec_ref(v___x_1185_);
return v_res_1199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4(lean_object* v_f_1200_, lean_object* v_as_1201_, size_t v_sz_1202_, size_t v_i_1203_, lean_object* v_b_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_){
_start:
{
uint8_t v___x_1210_; 
v___x_1210_ = lean_usize_dec_lt(v_i_1203_, v_sz_1202_);
if (v___x_1210_ == 0)
{
uint8_t v_tag_1211_; 
lean_dec_ref(v_f_1200_);
v_tag_1211_ = 0;
struct lean_results_1 _res = {v_b_1204_, v_tag_1211_};
return _res;
}
else
{
lean_object* v_snd_1212_; lean_object* v_fst_1213_; lean_object* v___x_1215_; uint8_t v_isShared_1216_; uint8_t v_isSharedCheck_1270_; 
v_snd_1212_ = lean_ctor_get(v_b_1204_, 1);
v_fst_1213_ = lean_ctor_get(v_b_1204_, 0);
v_isSharedCheck_1270_ = !lean_is_exclusive(v_b_1204_);
if (v_isSharedCheck_1270_ == 0)
{
v___x_1215_ = v_b_1204_;
v_isShared_1216_ = v_isSharedCheck_1270_;
goto v_resetjp_1214_;
}
else
{
lean_inc(v_snd_1212_);
lean_inc(v_fst_1213_);
lean_dec(v_b_1204_);
v___x_1215_ = lean_box(0);
v_isShared_1216_ = v_isSharedCheck_1270_;
goto v_resetjp_1214_;
}
v_resetjp_1214_:
{
lean_object* v_array_1217_; lean_object* v_start_1218_; lean_object* v_stop_1219_; uint8_t v___x_1220_; 
v_array_1217_ = lean_ctor_get(v_snd_1212_, 0);
v_start_1218_ = lean_ctor_get(v_snd_1212_, 1);
v_stop_1219_ = lean_ctor_get(v_snd_1212_, 2);
v___x_1220_ = lean_nat_dec_lt(v_start_1218_, v_stop_1219_);
if (v___x_1220_ == 0)
{
lean_object* v___x_1222_; 
lean_dec_ref(v_f_1200_);
if (v_isShared_1216_ == 0)
{
v___x_1222_ = v___x_1215_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_fst_1213_);
lean_ctor_set(v_reuseFailAlloc_1224_, 1, v_snd_1212_);
v___x_1222_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
uint8_t v_tag_1223_; 
v_tag_1223_ = 0;
struct lean_results_1 _res = {v___x_1222_, v_tag_1223_};
return _res;
}
}
else
{
lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1266_; 
lean_inc(v_stop_1219_);
lean_inc(v_start_1218_);
lean_inc_ref(v_array_1217_);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_snd_1212_);
if (v_isSharedCheck_1266_ == 0)
{
lean_object* v_unused_1267_; lean_object* v_unused_1268_; lean_object* v_unused_1269_; 
v_unused_1267_ = lean_ctor_get(v_snd_1212_, 2);
lean_dec(v_unused_1267_);
v_unused_1268_ = lean_ctor_get(v_snd_1212_, 1);
lean_dec(v_unused_1268_);
v_unused_1269_ = lean_ctor_get(v_snd_1212_, 0);
lean_dec(v_unused_1269_);
v___x_1226_ = v_snd_1212_;
v_isShared_1227_ = v_isSharedCheck_1266_;
goto v_resetjp_1225_;
}
else
{
lean_dec(v_snd_1212_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1266_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; uint8_t v___x_1230_; lean_object* v_a_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___f_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___f_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1242_; 
v___x_1228_ = l_Lean_instInhabitedExpr;
v___x_1229_ = lean_unsigned_to_nat(0u);
v___x_1230_ = 0;
v_a_1231_ = lean_array_uget_borrowed(v_as_1201_, v_i_1203_);
v___x_1232_ = lean_box(v___x_1230_);
v___x_1233_ = lean_box(v___x_1220_);
lean_inc_ref(v_f_1200_);
v___f_1234_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__0___boxed), 12, 5);
lean_closure_set(v___f_1234_, 0, v___x_1228_);
lean_closure_set(v___f_1234_, 1, v___x_1229_);
lean_closure_set(v___f_1234_, 2, v_f_1200_);
lean_closure_set(v___f_1234_, 3, v___x_1232_);
lean_closure_set(v___f_1234_, 4, v___x_1233_);
v___x_1235_ = lean_box(v___x_1230_);
v___x_1236_ = lean_box(v___x_1220_);
lean_inc(v_a_1231_);
v___f_1237_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___lam__1___boxed), 11, 4);
lean_closure_set(v___f_1237_, 0, v___f_1234_);
lean_closure_set(v___f_1237_, 1, v___x_1235_);
lean_closure_set(v___f_1237_, 2, v_a_1231_);
lean_closure_set(v___f_1237_, 3, v___x_1236_);
v___x_1238_ = lean_array_fget(v_array_1217_, v_start_1218_);
v___x_1239_ = lean_unsigned_to_nat(1u);
v___x_1240_ = lean_nat_add(v_start_1218_, v___x_1239_);
lean_dec(v_start_1218_);
if (v_isShared_1227_ == 0)
{
lean_ctor_set(v___x_1226_, 1, v___x_1240_);
v___x_1242_ = v___x_1226_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_array_1217_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v___x_1240_);
lean_ctor_set(v_reuseFailAlloc_1265_, 2, v_stop_1219_);
v___x_1242_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
lean_object* v___x_1243_; 
lean_inc(v_a_1231_);
v___x_1243_ = lean_infer_type(v_a_1231_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
if (lean_ptr_tag(v___x_1243_) == 0)
{
lean_object* v_a_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1262_; 
v_a_1244_ = lean_ctor_get(v___x_1243_, 0);
v_isSharedCheck_1262_ = !lean_is_exclusive(v___x_1243_);
if (v_isSharedCheck_1262_ == 0)
{
v___x_1246_ = v___x_1243_;
v_isShared_1247_ = v_isSharedCheck_1262_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_a_1244_);
lean_dec(v___x_1243_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1262_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
if (v_isShared_1247_ == 0)
{
lean_ctor_set_tag(v___x_1246_, 1);
lean_ctor_set(v___x_1246_, 0, v___x_1238_);
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v___x_1238_);
v___x_1249_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
lean_object* v___y_1250_; uint8_t v___y_1251_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(v_a_1244_, v___x_1249_, v___f_1237_, v___x_1230_, v___x_1230_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
if (v___y_1251_ == 0)
{
lean_object* v___x_1252_; lean_object* v___x_1254_; 
v___x_1252_ = l_Lean_Expr_app___override(v_fst_1213_, v___y_1250_);
if (v_isShared_1216_ == 0)
{
lean_ctor_set(v___x_1215_, 1, v___x_1242_);
lean_ctor_set(v___x_1215_, 0, v___x_1252_);
v___x_1254_ = v___x_1215_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v___x_1252_);
lean_ctor_set(v_reuseFailAlloc_1259_, 1, v___x_1242_);
v___x_1254_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
size_t v___x_1255_; size_t v___x_1256_; 
v___x_1255_ = ((size_t)1ULL);
v___x_1256_ = lean_usize_add(v_i_1203_, v___x_1255_);
v_i_1203_ = v___x_1256_;
v_b_1204_ = v___x_1254_;
goto _start;
}
}
else
{
uint8_t v_tag_1260_; 
lean_dec_ref(v___x_1242_);
lean_del_object(v___x_1215_);
lean_dec(v_fst_1213_);
lean_dec_ref(v_f_1200_);
v_tag_1260_ = 1;
struct lean_results_1 _res = {v___y_1250_, v_tag_1260_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1263_; uint8_t v_tag_1264_; 
lean_dec_ref(v___x_1242_);
lean_dec(v___x_1238_);
lean_dec_ref(v___f_1237_);
lean_del_object(v___x_1215_);
lean_dec(v_fst_1213_);
lean_dec_ref(v_f_1200_);
v_a_1263_ = lean_ctor_get(v___x_1243_, 0);
lean_inc(v_a_1263_);
lean_dec_ref_known(v___x_1243_, 1);
v_tag_1264_ = 1;
struct lean_results_1 _res = {v_a_1263_, v_tag_1264_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4___boxed(lean_object* v_f_1271_, lean_object* v_as_1272_, lean_object* v_sz_1273_, lean_object* v_i_1274_, lean_object* v_b_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
size_t v_sz_boxed_1281_; size_t v_i_boxed_1282_; lean_object* v_res_1283_; 
v_sz_boxed_1281_ = lean_unbox_usize(v_sz_1273_);
lean_dec(v_sz_1273_);
v_i_boxed_1282_ = lean_unbox_usize(v_i_1274_);
lean_dec(v_i_1274_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4(v_f_1271_, v_as_1272_, v_sz_boxed_1281_, v_i_boxed_1282_, v_b_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_);
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec_ref(v_as_1272_);
return v_res_1283_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___redArg(lean_object* v_as_x27_1284_, lean_object* v_b_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_){
_start:
{
if (!lean_is_scalar(v_as_x27_1284_))
{
lean_object* v_head_1292_; lean_object* v_tail_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; lean_object* v___y_1296_; uint8_t v___y_1297_; 
v_head_1292_ = lean_ctor_get(v_as_x27_1284_, 0);
v_tail_1293_ = lean_ctor_get(v_as_x27_1284_, 1);
v___x_1294_ = lean_box(0);
v___x_1295_ = 1;
lean_inc(v_head_1292_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v_head_1292_, v___x_1295_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
if (v___y_1297_ == 0)
{
lean_dec(v___y_1296_);
v_as_x27_1284_ = v_tail_1293_;
v_b_1285_ = v___x_1294_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1296_, v___y_1297_};
return _res;
}
}
else
{
uint8_t v_tag_1291_; 
v_tag_1291_ = 0;
struct lean_results_1 _res = {v_b_1285_, v_tag_1291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___redArg___boxed(lean_object* v_as_x27_1300_, lean_object* v_b_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
lean_object* v_res_1307_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___redArg(v_as_x27_1300_, v_b_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v_res_1307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1307_, 0, _res.v0);
}
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v_as_x27_1300_);
return v_res_1307_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__3(lean_object* v___x_1308_, lean_object* v_matcherInfo_1309_, lean_object* v___x_1310_, lean_object* v___x_1311_, lean_object* v_f_1312_, lean_object* v_discrs_1313_, lean_object* v___x_1314_, lean_object* v_rel_1315_, lean_object* v___x_1316_, uint8_t v___x_1317_, lean_object* v_alpha_1318_, lean_object* v___x_1319_, lean_object* v_beta_1320_, lean_object* v___x_1321_, uint8_t v___x_1322_, lean_object* v___x_1323_, lean_object* v___x_1324_, lean_object* v___x_1325_, lean_object* v_alts_1326_, lean_object* v_x_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; size_t v_sz_1338_; size_t v___x_1339_; lean_object* v___y_1340_; uint8_t v___y_1341_; 
v___x_1333_ = l_Lean_mkAppN(v___x_1308_, v_alts_1326_);
lean_inc_ref(v_matcherInfo_1309_);
v___x_1334_ = l_Lean_Meta_Match_MatcherInfo_altNumParams(v_matcherInfo_1309_);
v___x_1335_ = lean_array_get_size(v___x_1334_);
v___x_1336_ = l_Array_toSubarray___redArg(v___x_1334_, v___x_1310_, v___x_1335_);
v___x_1337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1311_);
lean_ctor_set(v___x_1337_, 1, v___x_1336_);
v_sz_1338_ = lean_array_size(v_alts_1326_);
v___x_1339_ = ((size_t)0ULL);
lean_inc_ref(v_f_1312_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__4(v_f_1312_, v_alts_1326_, v_sz_1338_, v___x_1339_, v___x_1337_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1340_ = _res.v0;
v___y_1341_ = _res.v1;
}
if (v___y_1341_ == 0)
{
lean_object* v_fst_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1397_; 
v_fst_1342_ = lean_ctor_get(v___y_1340_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v___y_1340_);
if (v_isSharedCheck_1397_ == 0)
{
lean_object* v_unused_1398_; 
v_unused_1398_ = lean_ctor_get(v___y_1340_, 1);
lean_dec(v_unused_1398_);
v___x_1344_ = v___y_1340_;
v_isShared_1345_ = v_isSharedCheck_1397_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_fst_1342_);
lean_dec(v___y_1340_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1397_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___y_1355_; uint8_t v___y_1356_; 
v___x_1346_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__1));
v___x_1347_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___closed__3));
lean_inc_ref(v_discrs_1313_);
v___x_1348_ = lean_array_push(v_discrs_1313_, v___x_1314_);
lean_inc_ref(v_rel_1315_);
v___x_1349_ = l_Lean_mkAppN(v_rel_1315_, v___x_1348_);
lean_dec_ref(v___x_1348_);
v___x_1350_ = l_Lean_Expr_bvar___override(v___x_1316_);
lean_inc_ref(v_f_1312_);
v___x_1351_ = l_Lean_Expr_app___override(v_f_1312_, v___x_1350_);
v___x_1352_ = l_Lean_Expr_lam___override(v___x_1347_, v___x_1349_, v___x_1351_, v___x_1317_);
lean_inc_ref(v_alpha_1318_);
v___x_1353_ = l_Lean_Expr_lam___override(v___x_1346_, v_alpha_1318_, v___x_1352_, v___x_1317_);
v___x_1354_ = l_Lean_Expr_app___override(v___x_1333_, v___x_1353_);
lean_inc(v_fst_1342_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_1354_, v_fst_1342_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
if (v___y_1356_ == 0)
{
lean_object* v___x_1357_; lean_object* v___y_1358_; uint8_t v___y_1359_; 
v___x_1357_ = lean_box(0);
lean_inc(v___y_1355_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_1355_, v___x_1357_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1358_ = _res.v0;
v___y_1359_ = _res.v1;
}
if (v___y_1359_ == 0)
{
lean_object* v___x_1360_; lean_object* v___y_1361_; uint8_t v___y_1362_; 
v___x_1360_ = l_Lean_Expr_mvarId_x21(v___y_1358_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_splitMatchOrCasesOn(v___x_1360_, v_fst_1342_, v_matcherInfo_1309_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
lean_dec_ref(v_matcherInfo_1309_);
if (v___y_1362_ == 0)
{
lean_object* v___x_1363_; lean_object* v___y_1364_; uint8_t v___y_1365_; 
v___x_1363_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___redArg(v___y_1361_, v___x_1363_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1364_ = _res.v0;
v___y_1365_ = _res.v1;
}
lean_dec(v___y_1361_);
if (v___y_1365_ == 0)
{
lean_object* v___y_1366_; uint8_t v___y_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; uint8_t v___x_1378_; uint8_t v___x_1379_; lean_object* v___y_1380_; uint8_t v___y_1381_; 
lean_dec(v___y_1364_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg(v___y_1358_, v___y_1329_);
v___y_1366_ = _res.v0;
v___y_1367_ = _res.v1;
}
v___x_1368_ = lean_unsigned_to_nat(5u);
v___x_1369_ = lean_mk_empty_array_with_capacity(v___x_1368_);
v___x_1370_ = lean_array_push(v___x_1369_, v___x_1319_);
v___x_1371_ = lean_array_push(v___x_1370_, v_alpha_1318_);
v___x_1372_ = lean_array_push(v___x_1371_, v_beta_1320_);
v___x_1373_ = lean_array_push(v___x_1372_, v_f_1312_);
v___x_1374_ = lean_array_push(v___x_1373_, v_rel_1315_);
v___x_1375_ = l_Array_append___redArg(v___x_1321_, v___x_1374_);
lean_dec_ref(v___x_1374_);
v___x_1376_ = l_Array_append___redArg(v___x_1375_, v_discrs_1313_);
lean_dec_ref(v_discrs_1313_);
v___x_1377_ = l_Array_append___redArg(v___x_1376_, v_alts_1326_);
v___x_1378_ = 1;
v___x_1379_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1377_, v___y_1355_, v___x_1322_, v___x_1378_, v___x_1378_, v___x_1379_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1380_ = _res.v0;
v___y_1381_ = _res.v1;
}
if (v___y_1381_ == 0)
{
lean_object* v___y_1382_; uint8_t v___y_1383_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1377_, v___y_1366_, v___x_1322_, v___x_1378_, v___x_1322_, v___x_1378_, v___x_1379_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
lean_dec_ref(v___x_1377_);
if (v___y_1383_ == 0)
{
lean_object* v___x_1384_; lean_object* v___x_1386_; 
lean_inc(v___x_1323_);
v___x_1384_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1323_);
lean_ctor_set(v___x_1384_, 1, v___x_1324_);
lean_ctor_set(v___x_1384_, 2, v___y_1380_);
if (v_isShared_1345_ == 0)
{
lean_ctor_set_tag(v___x_1344_, 1);
lean_ctor_set(v___x_1344_, 1, v___x_1325_);
lean_ctor_set(v___x_1344_, 0, v___x_1323_);
v___x_1386_ = v___x_1344_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v___x_1323_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v___x_1325_);
v___x_1386_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1387_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1384_);
lean_ctor_set(v___x_1387_, 1, v___y_1382_);
lean_ctor_set(v___x_1387_, 2, v___x_1386_);
v___x_1388_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
return l_Lean_addDecl(v___x_1388_, v___x_1322_, v___y_1330_, v___y_1331_);
}
}
else
{
uint8_t v_tag_1392_; 
lean_dec(v___y_1380_);
lean_del_object(v___x_1344_);
lean_dec(v___x_1325_);
lean_dec(v___x_1324_);
lean_dec(v___x_1323_);
v_tag_1392_ = 1;
struct lean_results_1 _res = {v___y_1382_, v_tag_1392_};
return _res;
}
}
else
{
uint8_t v_tag_1393_; 
lean_dec_ref(v___x_1377_);
lean_dec(v___y_1366_);
lean_del_object(v___x_1344_);
lean_dec(v___x_1325_);
lean_dec(v___x_1324_);
lean_dec(v___x_1323_);
v_tag_1393_ = 1;
struct lean_results_1 _res = {v___y_1380_, v_tag_1393_};
return _res;
}
}
else
{
lean_dec(v___y_1358_);
lean_dec(v___y_1355_);
lean_del_object(v___x_1344_);
lean_dec(v___x_1325_);
lean_dec(v___x_1324_);
lean_dec(v___x_1323_);
lean_dec_ref(v___x_1321_);
lean_dec_ref(v_beta_1320_);
lean_dec_ref(v___x_1319_);
lean_dec_ref(v_alpha_1318_);
lean_dec_ref(v_rel_1315_);
lean_dec_ref(v_discrs_1313_);
lean_dec_ref(v_f_1312_);
struct lean_results_1 _res = {v___y_1364_, v___y_1365_};
return _res;
}
}
else
{
uint8_t v_tag_1394_; 
lean_dec(v___y_1358_);
lean_dec(v___y_1355_);
lean_del_object(v___x_1344_);
lean_dec(v___x_1325_);
lean_dec(v___x_1324_);
lean_dec(v___x_1323_);
lean_dec_ref(v___x_1321_);
lean_dec_ref(v_beta_1320_);
lean_dec_ref(v___x_1319_);
lean_dec_ref(v_alpha_1318_);
lean_dec_ref(v_rel_1315_);
lean_dec_ref(v_discrs_1313_);
lean_dec_ref(v_f_1312_);
v_tag_1394_ = 1;
struct lean_results_1 _res = {v___y_1361_, v_tag_1394_};
return _res;
}
}
else
{
uint8_t v_tag_1395_; 
lean_dec(v___y_1355_);
lean_del_object(v___x_1344_);
lean_dec(v_fst_1342_);
lean_dec(v___x_1325_);
lean_dec(v___x_1324_);
lean_dec(v___x_1323_);
lean_dec_ref(v___x_1321_);
lean_dec_ref(v_beta_1320_);
lean_dec_ref(v___x_1319_);
lean_dec_ref(v_alpha_1318_);
lean_dec_ref(v_rel_1315_);
lean_dec_ref(v_discrs_1313_);
lean_dec_ref(v_f_1312_);
lean_dec_ref(v_matcherInfo_1309_);
v_tag_1395_ = 1;
struct lean_results_1 _res = {v___y_1358_, v_tag_1395_};
return _res;
}
}
else
{
uint8_t v_tag_1396_; 
lean_del_object(v___x_1344_);
lean_dec(v_fst_1342_);
lean_dec(v___x_1325_);
lean_dec(v___x_1324_);
lean_dec(v___x_1323_);
lean_dec_ref(v___x_1321_);
lean_dec_ref(v_beta_1320_);
lean_dec_ref(v___x_1319_);
lean_dec_ref(v_alpha_1318_);
lean_dec_ref(v_rel_1315_);
lean_dec_ref(v_discrs_1313_);
lean_dec_ref(v_f_1312_);
lean_dec_ref(v_matcherInfo_1309_);
v_tag_1396_ = 1;
struct lean_results_1 _res = {v___y_1355_, v_tag_1396_};
return _res;
}
}
}
else
{
uint8_t v_tag_1399_; 
lean_dec_ref(v___x_1333_);
lean_dec(v___x_1325_);
lean_dec(v___x_1324_);
lean_dec(v___x_1323_);
lean_dec_ref(v___x_1321_);
lean_dec_ref(v_beta_1320_);
lean_dec_ref(v___x_1319_);
lean_dec_ref(v_alpha_1318_);
lean_dec(v___x_1316_);
lean_dec_ref(v_rel_1315_);
lean_dec_ref(v___x_1314_);
lean_dec_ref(v_discrs_1313_);
lean_dec_ref(v_f_1312_);
lean_dec_ref(v_matcherInfo_1309_);
v_tag_1399_ = 1;
struct lean_results_1 _res = {v___y_1340_, v_tag_1399_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__3___boxed(lean_object** _args){
lean_object* v___x_1400_ = _args[0];
lean_object* v_matcherInfo_1401_ = _args[1];
lean_object* v___x_1402_ = _args[2];
lean_object* v___x_1403_ = _args[3];
lean_object* v_f_1404_ = _args[4];
lean_object* v_discrs_1405_ = _args[5];
lean_object* v___x_1406_ = _args[6];
lean_object* v_rel_1407_ = _args[7];
lean_object* v___x_1408_ = _args[8];
lean_object* v___x_1409_ = _args[9];
lean_object* v_alpha_1410_ = _args[10];
lean_object* v___x_1411_ = _args[11];
lean_object* v_beta_1412_ = _args[12];
lean_object* v___x_1413_ = _args[13];
lean_object* v___x_1414_ = _args[14];
lean_object* v___x_1415_ = _args[15];
lean_object* v___x_1416_ = _args[16];
lean_object* v___x_1417_ = _args[17];
lean_object* v_alts_1418_ = _args[18];
lean_object* v_x_1419_ = _args[19];
lean_object* v___y_1420_ = _args[20];
lean_object* v___y_1421_ = _args[21];
lean_object* v___y_1422_ = _args[22];
lean_object* v___y_1423_ = _args[23];
lean_object* v___y_1424_ = _args[24];
_start:
{
uint8_t v___x_14899__boxed_1425_; uint8_t v___x_14902__boxed_1426_; lean_object* v_res_1427_; 
v___x_14899__boxed_1425_ = lean_unbox(v___x_1409_);
v___x_14902__boxed_1426_ = lean_unbox(v___x_1414_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__3(v___x_1400_, v_matcherInfo_1401_, v___x_1402_, v___x_1403_, v_f_1404_, v_discrs_1405_, v___x_1406_, v_rel_1407_, v___x_1408_, v___x_14899__boxed_1425_, v_alpha_1410_, v___x_1411_, v_beta_1412_, v___x_1413_, v___x_14902__boxed_1426_, v___x_1415_, v___x_1416_, v___x_1417_, v_alts_1418_, v_x_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
v_res_1427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1427_, 0, _res.v0);
}
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec_ref(v_x_1419_);
lean_dec_ref(v_alts_1418_);
return v_res_1427_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__4(lean_object* v___x_1428_, lean_object* v___x_1429_, lean_object* v_matcherInfo_1430_, lean_object* v___x_1431_, lean_object* v_f_1432_, lean_object* v___x_1433_, lean_object* v_rel_1434_, lean_object* v___x_1435_, uint8_t v___x_1436_, lean_object* v_alpha_1437_, lean_object* v___x_1438_, lean_object* v_beta_1439_, lean_object* v___x_1440_, uint8_t v___x_1441_, lean_object* v___x_1442_, lean_object* v___x_1443_, lean_object* v___x_1444_, lean_object* v_discrs_1445_, lean_object* v_x_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_){
_start:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___f_1456_; lean_object* v___x_1457_; 
v___x_1452_ = l_Lean_mkAppN(v___x_1428_, v_discrs_1445_);
v___x_1453_ = l_Lean_mkAppN(v___x_1429_, v_discrs_1445_);
v___x_1454_ = lean_box(v___x_1436_);
v___x_1455_ = lean_box(v___x_1441_);
lean_inc_ref(v_matcherInfo_1430_);
lean_inc_ref(v___x_1452_);
v___f_1456_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__3___boxed), 25, 18);
lean_closure_set(v___f_1456_, 0, v___x_1452_);
lean_closure_set(v___f_1456_, 1, v_matcherInfo_1430_);
lean_closure_set(v___f_1456_, 2, v___x_1431_);
lean_closure_set(v___f_1456_, 3, v___x_1453_);
lean_closure_set(v___f_1456_, 4, v_f_1432_);
lean_closure_set(v___f_1456_, 5, v_discrs_1445_);
lean_closure_set(v___f_1456_, 6, v___x_1433_);
lean_closure_set(v___f_1456_, 7, v_rel_1434_);
lean_closure_set(v___f_1456_, 8, v___x_1435_);
lean_closure_set(v___f_1456_, 9, v___x_1454_);
lean_closure_set(v___f_1456_, 10, v_alpha_1437_);
lean_closure_set(v___f_1456_, 11, v___x_1438_);
lean_closure_set(v___f_1456_, 12, v_beta_1439_);
lean_closure_set(v___f_1456_, 13, v___x_1440_);
lean_closure_set(v___f_1456_, 14, v___x_1455_);
lean_closure_set(v___f_1456_, 15, v___x_1442_);
lean_closure_set(v___f_1456_, 16, v___x_1443_);
lean_closure_set(v___f_1456_, 17, v___x_1444_);
v___x_1457_ = lean_infer_type(v___x_1452_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
if (lean_ptr_tag(v___x_1457_) == 0)
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1468_; 
v_a_1458_ = lean_ctor_get(v___x_1457_, 0);
v_isSharedCheck_1468_ = !lean_is_exclusive(v___x_1457_);
if (v_isSharedCheck_1468_ == 0)
{
v___x_1460_ = v___x_1457_;
v_isShared_1461_ = v_isSharedCheck_1468_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v___x_1457_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1468_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1462_; lean_object* v___x_1464_; 
v___x_1462_ = l_Lean_Meta_Match_MatcherInfo_numAlts(v_matcherInfo_1430_);
lean_dec_ref(v_matcherInfo_1430_);
if (v_isShared_1461_ == 0)
{
lean_ctor_set_tag(v___x_1460_, 1);
lean_ctor_set(v___x_1460_, 0, v___x_1462_);
v___x_1464_ = v___x_1460_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1467_; 
v_reuseFailAlloc_1467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1467_, 0, v___x_1462_);
v___x_1464_ = v_reuseFailAlloc_1467_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(v_a_1458_, v___x_1464_, v___f_1456_, v___x_1441_, v___x_1441_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
}
}
}
else
{
lean_object* v_a_1469_; uint8_t v_tag_1470_; 
lean_dec_ref(v___f_1456_);
lean_dec_ref(v_matcherInfo_1430_);
v_a_1469_ = lean_ctor_get(v___x_1457_, 0);
lean_inc(v_a_1469_);
lean_dec_ref_known(v___x_1457_, 1);
v_tag_1470_ = 1;
struct lean_results_1 _res = {v_a_1469_, v_tag_1470_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__4___boxed(lean_object** _args){
lean_object* v___x_1471_ = _args[0];
lean_object* v___x_1472_ = _args[1];
lean_object* v_matcherInfo_1473_ = _args[2];
lean_object* v___x_1474_ = _args[3];
lean_object* v_f_1475_ = _args[4];
lean_object* v___x_1476_ = _args[5];
lean_object* v_rel_1477_ = _args[6];
lean_object* v___x_1478_ = _args[7];
lean_object* v___x_1479_ = _args[8];
lean_object* v_alpha_1480_ = _args[9];
lean_object* v___x_1481_ = _args[10];
lean_object* v_beta_1482_ = _args[11];
lean_object* v___x_1483_ = _args[12];
lean_object* v___x_1484_ = _args[13];
lean_object* v___x_1485_ = _args[14];
lean_object* v___x_1486_ = _args[15];
lean_object* v___x_1487_ = _args[16];
lean_object* v_discrs_1488_ = _args[17];
lean_object* v_x_1489_ = _args[18];
lean_object* v___y_1490_ = _args[19];
lean_object* v___y_1491_ = _args[20];
lean_object* v___y_1492_ = _args[21];
lean_object* v___y_1493_ = _args[22];
lean_object* v___y_1494_ = _args[23];
_start:
{
uint8_t v___x_15088__boxed_1495_; uint8_t v___x_15091__boxed_1496_; lean_object* v_res_1497_; 
v___x_15088__boxed_1495_ = lean_unbox(v___x_1479_);
v___x_15091__boxed_1496_ = lean_unbox(v___x_1484_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__4(v___x_1471_, v___x_1472_, v_matcherInfo_1473_, v___x_1474_, v_f_1475_, v___x_1476_, v_rel_1477_, v___x_1478_, v___x_15088__boxed_1495_, v_alpha_1480_, v___x_1481_, v_beta_1482_, v___x_1483_, v___x_15091__boxed_1496_, v___x_1485_, v___x_1486_, v___x_1487_, v_discrs_1488_, v_x_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_);
v_res_1497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1497_, 0, _res.v0);
}
lean_dec(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec_ref(v_x_1489_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__3(lean_object* v_a_1498_, lean_object* v_a_1499_){
_start:
{
if (!lean_is_scalar(v_a_1498_))
{
lean_object* v_head_1501_; lean_object* v_tail_1502_; lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1511_; 
v_head_1501_ = lean_ctor_get(v_a_1498_, 0);
v_tail_1502_ = lean_ctor_get(v_a_1498_, 1);
v_isSharedCheck_1511_ = !lean_is_exclusive(v_a_1498_);
if (v_isSharedCheck_1511_ == 0)
{
v___x_1504_ = v_a_1498_;
v_isShared_1505_ = v_isSharedCheck_1511_;
goto v_resetjp_1503_;
}
else
{
lean_inc(v_tail_1502_);
lean_inc(v_head_1501_);
lean_dec(v_a_1498_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1511_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v___x_1506_; lean_object* v___x_1508_; 
v___x_1506_ = l_Lean_mkLevelParam(v_head_1501_);
if (v_isShared_1505_ == 0)
{
lean_ctor_set(v___x_1504_, 1, v_a_1499_);
lean_ctor_set(v___x_1504_, 0, v___x_1506_);
v___x_1508_ = v___x_1504_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1506_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_a_1499_);
v___x_1508_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
v_a_1498_ = v_tail_1502_;
v_a_1499_ = v___x_1508_;
goto _start;
}
}
}
else
{
lean_object* v___x_1500_; 
v___x_1500_ = l_List_reverse___redArg(v_a_1499_);
return v___x_1500_;
}
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__1(void){
_start:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1513_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__0));
v___x_1514_ = l_Lean_stringToMessageData(v___x_1513_);
return v___x_1514_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1516_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__2));
v___x_1517_ = l_Lean_stringToMessageData(v___x_1516_);
return v___x_1517_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5(lean_object* v___x_1518_, lean_object* v___x_1519_, lean_object* v___x_1520_, lean_object* v_beta_1521_, uint8_t v___x_1522_, lean_object* v_alpha_1523_, uint8_t v___x_1524_, lean_object* v_numDiscrs_1525_, lean_object* v___f_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_levelParams_1529_, lean_object* v_matcherName_1530_, lean_object* v___x_1531_, lean_object* v_matcherInfo_1532_, lean_object* v___x_1533_, lean_object* v_f_1534_, lean_object* v___x_1535_, lean_object* v_uElimPos_x3f_1536_, lean_object* v_rel_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___f_1545_; lean_object* v___x_1546_; 
v___x_1543_ = lean_box(v___x_1522_);
v___x_1544_ = lean_box(v___x_1524_);
lean_inc_ref(v_alpha_1523_);
lean_inc_ref(v_beta_1521_);
lean_inc(v___x_1520_);
lean_inc_ref(v_rel_1537_);
lean_inc_ref(v___x_1519_);
lean_inc_ref_n(v___x_1518_, 2);
v___f_1545_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__2___boxed), 15, 8);
lean_closure_set(v___f_1545_, 0, v___x_1518_);
lean_closure_set(v___f_1545_, 1, v___x_1519_);
lean_closure_set(v___f_1545_, 2, v_rel_1537_);
lean_closure_set(v___f_1545_, 3, v___x_1520_);
lean_closure_set(v___f_1545_, 4, v_beta_1521_);
lean_closure_set(v___f_1545_, 5, v___x_1543_);
lean_closure_set(v___f_1545_, 6, v_alpha_1523_);
lean_closure_set(v___f_1545_, 7, v___x_1544_);
v___x_1546_ = lean_infer_type(v___x_1518_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
if (lean_ptr_tag(v___x_1546_) == 0)
{
lean_object* v_a_1547_; lean_object* v___y_1548_; uint8_t v___y_1549_; 
v_a_1547_ = lean_ctor_get(v___x_1546_, 0);
lean_inc(v_a_1547_);
lean_dec_ref_known(v___x_1546_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___redArg(v_a_1547_, v___f_1545_, v___x_1524_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
v___y_1548_ = _res.v0;
v___y_1549_ = _res.v1;
}
if (v___y_1549_ == 0)
{
lean_object* v___y_1550_; uint8_t v___y_1551_; 
lean_inc(v_numDiscrs_1525_);
lean_inc(v___y_1548_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive_spec__0___redArg(v___y_1548_, v_numDiscrs_1525_, v___f_1526_, v___x_1524_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v_matcherLevels_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; 
v___x_1552_ = lean_box(0);
v___x_1553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1553_, 0, v_a_1527_);
lean_ctor_set(v___x_1553_, 1, v___x_1552_);
v___x_1554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1554_, 0, v_a_1528_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
lean_inc(v_levelParams_1529_);
v___x_1555_ = l_List_appendTR___redArg(v_levelParams_1529_, v___x_1554_);
v___x_1556_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__3(v_levelParams_1529_, v___x_1552_);
if (!lean_is_scalar(v_uElimPos_x3f_1536_))
{
lean_object* v_val_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; 
v_val_1594_ = lean_ctor_get(v_uElimPos_x3f_1536_, 0);
lean_inc(v___x_1556_);
v___x_1595_ = lean_array_mk(v___x_1556_);
v___x_1596_ = lean_array_set(v___x_1595_, v_val_1594_, v___y_1550_);
v___x_1597_ = lean_array_to_list(v___x_1596_);
v_matcherLevels_1558_ = v___x_1597_;
v___y_1559_ = v___y_1538_;
v___y_1560_ = v___y_1539_;
v___y_1561_ = v___y_1540_;
v___y_1562_ = v___y_1541_;
goto v___jp_1557_;
}
else
{
uint8_t v___x_1586_; 
v___x_1586_ = l_Lean_Level_isZero(v___y_1550_);
lean_dec(v___y_1550_);
if (v___x_1586_ == 0)
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
lean_dec(v___x_1556_);
lean_dec(v___x_1555_);
lean_dec(v___y_1548_);
lean_dec_ref(v_rel_1537_);
lean_dec(v___x_1535_);
lean_dec_ref(v_f_1534_);
lean_dec(v___x_1533_);
lean_dec_ref(v_matcherInfo_1532_);
lean_dec_ref(v___x_1531_);
lean_dec(v_numDiscrs_1525_);
lean_dec_ref(v_alpha_1523_);
lean_dec_ref(v_beta_1521_);
lean_dec(v___x_1520_);
lean_dec_ref(v___x_1519_);
lean_dec_ref(v___x_1518_);
v___x_1587_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__1, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__1);
v___x_1588_ = l_Lean_MessageData_ofConstName(v_matcherName_1530_, v___x_1524_);
v___x_1589_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1587_);
lean_ctor_set(v___x_1589_, 1, v___x_1588_);
v___x_1590_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___closed__3);
v___x_1591_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1589_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg(v___x_1591_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
}
else
{
lean_inc(v___x_1556_);
v_matcherLevels_1558_ = v___x_1556_;
v___y_1559_ = v___y_1538_;
v___y_1560_ = v___y_1539_;
v___y_1561_ = v___y_1540_;
v___y_1562_ = v___y_1541_;
goto v___jp_1557_;
}
}
v___jp_1557_:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___f_1572_; lean_object* v___x_1573_; 
lean_inc(v_matcherName_1530_);
v___x_1563_ = l_Lean_Expr_const___override(v_matcherName_1530_, v_matcherLevels_1558_);
v___x_1564_ = l_Lean_Expr_const___override(v_matcherName_1530_, v___x_1556_);
v___x_1565_ = l_Subarray_copy___redArg(v___x_1531_);
v___x_1566_ = l_Lean_mkAppN(v___x_1563_, v___x_1565_);
v___x_1567_ = l_Lean_mkAppN(v___x_1564_, v___x_1565_);
v___x_1568_ = l_Lean_Expr_app___override(v___x_1566_, v___y_1548_);
lean_inc_ref(v___x_1518_);
v___x_1569_ = l_Lean_Expr_app___override(v___x_1567_, v___x_1518_);
v___x_1570_ = lean_box(v___x_1522_);
v___x_1571_ = lean_box(v___x_1524_);
lean_inc_ref(v___x_1568_);
v___f_1572_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__4___boxed), 24, 17);
lean_closure_set(v___f_1572_, 0, v___x_1568_);
lean_closure_set(v___f_1572_, 1, v___x_1569_);
lean_closure_set(v___f_1572_, 2, v_matcherInfo_1532_);
lean_closure_set(v___f_1572_, 3, v___x_1533_);
lean_closure_set(v___f_1572_, 4, v_f_1534_);
lean_closure_set(v___f_1572_, 5, v___x_1519_);
lean_closure_set(v___f_1572_, 6, v_rel_1537_);
lean_closure_set(v___f_1572_, 7, v___x_1520_);
lean_closure_set(v___f_1572_, 8, v___x_1570_);
lean_closure_set(v___f_1572_, 9, v_alpha_1523_);
lean_closure_set(v___f_1572_, 10, v___x_1518_);
lean_closure_set(v___f_1572_, 11, v_beta_1521_);
lean_closure_set(v___f_1572_, 12, v___x_1565_);
lean_closure_set(v___f_1572_, 13, v___x_1571_);
lean_closure_set(v___f_1572_, 14, v___x_1535_);
lean_closure_set(v___f_1572_, 15, v___x_1555_);
lean_closure_set(v___f_1572_, 16, v___x_1552_);
v___x_1573_ = lean_infer_type(v___x_1568_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
if (lean_ptr_tag(v___x_1573_) == 0)
{
lean_object* v_a_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1583_; 
v_a_1574_ = lean_ctor_get(v___x_1573_, 0);
v_isSharedCheck_1583_ = !lean_is_exclusive(v___x_1573_);
if (v_isSharedCheck_1583_ == 0)
{
v___x_1576_ = v___x_1573_;
v_isShared_1577_ = v_isSharedCheck_1583_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_a_1574_);
lean_dec(v___x_1573_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1583_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
if (v_isShared_1577_ == 0)
{
lean_ctor_set_tag(v___x_1576_, 1);
lean_ctor_set(v___x_1576_, 0, v_numDiscrs_1525_);
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v_numDiscrs_1525_);
v___x_1579_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(v_a_1574_, v___x_1579_, v___f_1572_, v___x_1524_, v___x_1524_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
}
}
}
else
{
lean_object* v_a_1584_; uint8_t v_tag_1585_; 
lean_dec_ref(v___f_1572_);
lean_dec(v_numDiscrs_1525_);
v_a_1584_ = lean_ctor_get(v___x_1573_, 0);
lean_inc(v_a_1584_);
lean_dec_ref_known(v___x_1573_, 1);
v_tag_1585_ = 1;
struct lean_results_1 _res = {v_a_1584_, v_tag_1585_};
return _res;
}
}
}
else
{
uint8_t v_tag_1598_; 
lean_dec(v___y_1548_);
lean_dec_ref(v_rel_1537_);
lean_dec(v___x_1535_);
lean_dec_ref(v_f_1534_);
lean_dec(v___x_1533_);
lean_dec_ref(v_matcherInfo_1532_);
lean_dec_ref(v___x_1531_);
lean_dec(v_matcherName_1530_);
lean_dec(v_levelParams_1529_);
lean_dec(v_a_1528_);
lean_dec(v_a_1527_);
lean_dec(v_numDiscrs_1525_);
lean_dec_ref(v_alpha_1523_);
lean_dec_ref(v_beta_1521_);
lean_dec(v___x_1520_);
lean_dec_ref(v___x_1519_);
lean_dec_ref(v___x_1518_);
v_tag_1598_ = 1;
struct lean_results_1 _res = {v___y_1550_, v_tag_1598_};
return _res;
}
}
else
{
uint8_t v_tag_1599_; 
lean_dec_ref(v_rel_1537_);
lean_dec(v___x_1535_);
lean_dec_ref(v_f_1534_);
lean_dec(v___x_1533_);
lean_dec_ref(v_matcherInfo_1532_);
lean_dec_ref(v___x_1531_);
lean_dec(v_matcherName_1530_);
lean_dec(v_levelParams_1529_);
lean_dec(v_a_1528_);
lean_dec(v_a_1527_);
lean_dec_ref(v___f_1526_);
lean_dec(v_numDiscrs_1525_);
lean_dec_ref(v_alpha_1523_);
lean_dec_ref(v_beta_1521_);
lean_dec(v___x_1520_);
lean_dec_ref(v___x_1519_);
lean_dec_ref(v___x_1518_);
v_tag_1599_ = 1;
struct lean_results_1 _res = {v___y_1548_, v_tag_1599_};
return _res;
}
}
else
{
lean_object* v_a_1600_; uint8_t v_tag_1601_; 
lean_dec_ref(v___f_1545_);
lean_dec_ref(v_rel_1537_);
lean_dec(v___x_1535_);
lean_dec_ref(v_f_1534_);
lean_dec(v___x_1533_);
lean_dec_ref(v_matcherInfo_1532_);
lean_dec_ref(v___x_1531_);
lean_dec(v_matcherName_1530_);
lean_dec(v_levelParams_1529_);
lean_dec(v_a_1528_);
lean_dec(v_a_1527_);
lean_dec_ref(v___f_1526_);
lean_dec(v_numDiscrs_1525_);
lean_dec_ref(v_alpha_1523_);
lean_dec_ref(v_beta_1521_);
lean_dec(v___x_1520_);
lean_dec_ref(v___x_1519_);
lean_dec_ref(v___x_1518_);
v_a_1600_ = lean_ctor_get(v___x_1546_, 0);
lean_inc(v_a_1600_);
lean_dec_ref_known(v___x_1546_, 1);
v_tag_1601_ = 1;
struct lean_results_1 _res = {v_a_1600_, v_tag_1601_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___boxed(lean_object** _args){
lean_object* v___x_1602_ = _args[0];
lean_object* v___x_1603_ = _args[1];
lean_object* v___x_1604_ = _args[2];
lean_object* v_beta_1605_ = _args[3];
lean_object* v___x_1606_ = _args[4];
lean_object* v_alpha_1607_ = _args[5];
lean_object* v___x_1608_ = _args[6];
lean_object* v_numDiscrs_1609_ = _args[7];
lean_object* v___f_1610_ = _args[8];
lean_object* v_a_1611_ = _args[9];
lean_object* v_a_1612_ = _args[10];
lean_object* v_levelParams_1613_ = _args[11];
lean_object* v_matcherName_1614_ = _args[12];
lean_object* v___x_1615_ = _args[13];
lean_object* v_matcherInfo_1616_ = _args[14];
lean_object* v___x_1617_ = _args[15];
lean_object* v_f_1618_ = _args[16];
lean_object* v___x_1619_ = _args[17];
lean_object* v_uElimPos_x3f_1620_ = _args[18];
lean_object* v_rel_1621_ = _args[19];
lean_object* v___y_1622_ = _args[20];
lean_object* v___y_1623_ = _args[21];
lean_object* v___y_1624_ = _args[22];
lean_object* v___y_1625_ = _args[23];
lean_object* v___y_1626_ = _args[24];
_start:
{
uint8_t v___x_15230__boxed_1627_; uint8_t v___x_15231__boxed_1628_; lean_object* v_res_1629_; 
v___x_15230__boxed_1627_ = lean_unbox(v___x_1606_);
v___x_15231__boxed_1628_ = lean_unbox(v___x_1608_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5(v___x_1602_, v___x_1603_, v___x_1604_, v_beta_1605_, v___x_15230__boxed_1627_, v_alpha_1607_, v___x_15231__boxed_1628_, v_numDiscrs_1609_, v___f_1610_, v_a_1611_, v_a_1612_, v_levelParams_1613_, v_matcherName_1614_, v___x_1615_, v_matcherInfo_1616_, v___x_1617_, v_f_1618_, v___x_1619_, v_uElimPos_x3f_1620_, v_rel_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_);
v_res_1629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1629_, 0, _res.v0);
}
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
lean_dec(v___y_1623_);
lean_dec_ref(v___y_1622_);
lean_dec(v_uElimPos_x3f_1620_);
return v_res_1629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg___lam__0(lean_object* v_k_1630_, lean_object* v_b_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_){
_start:
{
lean_object* v___x_1637_; 
lean_inc(v___y_1635_);
lean_inc_ref(v___y_1634_);
lean_inc(v___y_1633_);
lean_inc_ref(v___y_1632_);
v___x_1637_ = lean_apply_6(v_k_1630_, v_b_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1637_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1637_);
lean_dec_ref(v___x_1637_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg___lam__0___boxed(lean_object* v_k_1638_, lean_object* v_b_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
lean_object* v_res_1645_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg___lam__0(v_k_1638_, v_b_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_);
v_res_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1645_, 0, _res.v0);
}
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
return v_res_1645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg(lean_object* v_name_1646_, uint8_t v_bi_1647_, lean_object* v_type_1648_, lean_object* v_k_1649_, uint8_t v_kind_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_){
_start:
{
lean_object* v___f_1656_; lean_object* v___y_1657_; uint8_t v___y_1658_; 
v___f_1656_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1656_, 0, v_k_1649_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1646_, v_bi_1647_, v_type_1648_, v___f_1656_, v_kind_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_);
v___y_1657_ = _res.v0;
v___y_1658_ = _res.v1;
}
if (v___y_1658_ == 0)
{
uint8_t v_tag_1659_; 
v_tag_1659_ = 0;
struct lean_results_1 _res = {v___y_1657_, v_tag_1659_};
return _res;
}
else
{
uint8_t v_tag_1660_; 
v_tag_1660_ = 1;
struct lean_results_1 _res = {v___y_1657_, v_tag_1660_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg___boxed(lean_object* v_name_1661_, lean_object* v_bi_1662_, lean_object* v_type_1663_, lean_object* v_k_1664_, lean_object* v_kind_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
uint8_t v_bi_boxed_1671_; uint8_t v_kind_boxed_1672_; lean_object* v_res_1673_; 
v_bi_boxed_1671_ = lean_unbox(v_bi_1662_);
v_kind_boxed_1672_ = lean_unbox(v_kind_1665_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg(v_name_1661_, v_bi_boxed_1671_, v_type_1663_, v_k_1664_, v_kind_boxed_1672_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_);
v_res_1673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1673_, 0, _res.v0);
}
lean_dec(v___y_1669_);
lean_dec_ref(v___y_1668_);
lean_dec(v___y_1667_);
lean_dec_ref(v___y_1666_);
return v_res_1673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg(lean_object* v_name_1674_, lean_object* v_type_1675_, lean_object* v_k_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_){
_start:
{
uint8_t v___x_1682_; uint8_t v___x_1683_; 
v___x_1682_ = 0;
v___x_1683_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg(v_name_1674_, v___x_1682_, v_type_1675_, v_k_1676_, v___x_1683_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg___boxed(lean_object* v_name_1686_, lean_object* v_type_1687_, lean_object* v_k_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v_res_1694_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg(v_name_1686_, v_type_1687_, v_k_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_);
v_res_1694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1694_, 0, _res.v0);
}
lean_dec(v___y_1692_);
lean_dec_ref(v___y_1691_);
lean_dec(v___y_1690_);
lean_dec_ref(v___y_1689_);
return v_res_1694_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6(lean_object* v___x_1698_, lean_object* v___x_1699_, lean_object* v___x_1700_, lean_object* v_beta_1701_, uint8_t v___x_1702_, lean_object* v_alpha_1703_, lean_object* v_numDiscrs_1704_, lean_object* v___f_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_levelParams_1708_, lean_object* v_matcherName_1709_, lean_object* v___x_1710_, lean_object* v_matcherInfo_1711_, lean_object* v___x_1712_, lean_object* v___x_1713_, lean_object* v_uElimPos_x3f_1714_, lean_object* v___f_1715_, lean_object* v_f_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v___x_1722_; 
lean_inc_ref(v___x_1698_);
v___x_1722_ = lean_infer_type(v___x_1698_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
if (lean_ptr_tag(v___x_1722_) == 0)
{
lean_object* v_a_1723_; uint8_t v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___f_1727_; lean_object* v___y_1728_; uint8_t v___y_1729_; 
v_a_1723_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1723_);
lean_dec_ref_known(v___x_1722_, 1);
v___x_1724_ = 0;
v___x_1725_ = lean_box(v___x_1702_);
v___x_1726_ = lean_box(v___x_1724_);
v___f_1727_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__5___boxed), 25, 19);
lean_closure_set(v___f_1727_, 0, v___x_1698_);
lean_closure_set(v___f_1727_, 1, v___x_1699_);
lean_closure_set(v___f_1727_, 2, v___x_1700_);
lean_closure_set(v___f_1727_, 3, v_beta_1701_);
lean_closure_set(v___f_1727_, 4, v___x_1725_);
lean_closure_set(v___f_1727_, 5, v_alpha_1703_);
lean_closure_set(v___f_1727_, 6, v___x_1726_);
lean_closure_set(v___f_1727_, 7, v_numDiscrs_1704_);
lean_closure_set(v___f_1727_, 8, v___f_1705_);
lean_closure_set(v___f_1727_, 9, v_a_1706_);
lean_closure_set(v___f_1727_, 10, v_a_1707_);
lean_closure_set(v___f_1727_, 11, v_levelParams_1708_);
lean_closure_set(v___f_1727_, 12, v_matcherName_1709_);
lean_closure_set(v___f_1727_, 13, v___x_1710_);
lean_closure_set(v___f_1727_, 14, v_matcherInfo_1711_);
lean_closure_set(v___f_1727_, 15, v___x_1712_);
lean_closure_set(v___f_1727_, 16, v_f_1716_);
lean_closure_set(v___f_1727_, 17, v___x_1713_);
lean_closure_set(v___f_1727_, 18, v_uElimPos_x3f_1714_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__2___redArg(v_a_1723_, v___f_1715_, v___x_1724_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
v___y_1728_ = _res.v0;
v___y_1729_ = _res.v1;
}
if (v___y_1729_ == 0)
{
lean_object* v___x_1730_; 
v___x_1730_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg(v___x_1730_, v___y_1728_, v___f_1727_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
}
else
{
uint8_t v_tag_1733_; 
lean_dec_ref(v___f_1727_);
v_tag_1733_ = 1;
struct lean_results_1 _res = {v___y_1728_, v_tag_1733_};
return _res;
}
}
else
{
lean_object* v_a_1734_; uint8_t v_tag_1735_; 
lean_dec_ref(v_f_1716_);
lean_dec_ref(v___f_1715_);
lean_dec(v_uElimPos_x3f_1714_);
lean_dec(v___x_1713_);
lean_dec(v___x_1712_);
lean_dec_ref(v_matcherInfo_1711_);
lean_dec_ref(v___x_1710_);
lean_dec(v_matcherName_1709_);
lean_dec(v_levelParams_1708_);
lean_dec(v_a_1707_);
lean_dec(v_a_1706_);
lean_dec_ref(v___f_1705_);
lean_dec(v_numDiscrs_1704_);
lean_dec_ref(v_alpha_1703_);
lean_dec_ref(v_beta_1701_);
lean_dec(v___x_1700_);
lean_dec_ref(v___x_1699_);
lean_dec_ref(v___x_1698_);
v_a_1734_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1734_);
lean_dec_ref_known(v___x_1722_, 1);
v_tag_1735_ = 1;
struct lean_results_1 _res = {v_a_1734_, v_tag_1735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___boxed(lean_object** _args){
lean_object* v___x_1736_ = _args[0];
lean_object* v___x_1737_ = _args[1];
lean_object* v___x_1738_ = _args[2];
lean_object* v_beta_1739_ = _args[3];
lean_object* v___x_1740_ = _args[4];
lean_object* v_alpha_1741_ = _args[5];
lean_object* v_numDiscrs_1742_ = _args[6];
lean_object* v___f_1743_ = _args[7];
lean_object* v_a_1744_ = _args[8];
lean_object* v_a_1745_ = _args[9];
lean_object* v_levelParams_1746_ = _args[10];
lean_object* v_matcherName_1747_ = _args[11];
lean_object* v___x_1748_ = _args[12];
lean_object* v_matcherInfo_1749_ = _args[13];
lean_object* v___x_1750_ = _args[14];
lean_object* v___x_1751_ = _args[15];
lean_object* v_uElimPos_x3f_1752_ = _args[16];
lean_object* v___f_1753_ = _args[17];
lean_object* v_f_1754_ = _args[18];
lean_object* v___y_1755_ = _args[19];
lean_object* v___y_1756_ = _args[20];
lean_object* v___y_1757_ = _args[21];
lean_object* v___y_1758_ = _args[22];
lean_object* v___y_1759_ = _args[23];
_start:
{
uint8_t v___x_15483__boxed_1760_; lean_object* v_res_1761_; 
v___x_15483__boxed_1760_ = lean_unbox(v___x_1740_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6(v___x_1736_, v___x_1737_, v___x_1738_, v_beta_1739_, v___x_15483__boxed_1760_, v_alpha_1741_, v_numDiscrs_1742_, v___f_1743_, v_a_1744_, v_a_1745_, v_levelParams_1746_, v_matcherName_1747_, v___x_1748_, v_matcherInfo_1749_, v___x_1750_, v___x_1751_, v_uElimPos_x3f_1752_, v___f_1753_, v_f_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
v_res_1761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1761_, 0, _res.v0);
}
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
lean_dec(v___y_1756_);
lean_dec_ref(v___y_1755_);
return v_res_1761_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7(lean_object* v___x_1768_, lean_object* v_alpha_1769_, lean_object* v___x_1770_, lean_object* v___x_1771_, lean_object* v_numDiscrs_1772_, lean_object* v___f_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_levelParams_1776_, lean_object* v_matcherName_1777_, lean_object* v___x_1778_, lean_object* v_matcherInfo_1779_, lean_object* v___x_1780_, lean_object* v_uElimPos_x3f_1781_, lean_object* v_beta_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_){
_start:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; uint8_t v___x_1792_; lean_object* v___x_1793_; lean_object* v___f_1794_; lean_object* v___x_1795_; lean_object* v___f_1796_; lean_object* v___x_1797_; 
v___x_1788_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__1));
v___x_1789_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___closed__3));
lean_inc_n(v___x_1768_, 2);
v___x_1790_ = l_Lean_Expr_bvar___override(v___x_1768_);
lean_inc_ref(v___x_1790_);
lean_inc_ref(v_beta_1782_);
v___x_1791_ = l_Lean_Expr_app___override(v_beta_1782_, v___x_1790_);
v___x_1792_ = 0;
v___x_1793_ = lean_box(v___x_1792_);
lean_inc_ref_n(v_alpha_1769_, 2);
v___f_1794_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__1___boxed), 11, 4);
lean_closure_set(v___f_1794_, 0, v___x_1768_);
lean_closure_set(v___f_1794_, 1, v___x_1789_);
lean_closure_set(v___f_1794_, 2, v_alpha_1769_);
lean_closure_set(v___f_1794_, 3, v___x_1793_);
v___x_1795_ = lean_box(v___x_1792_);
v___f_1796_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__6___boxed), 24, 18);
lean_closure_set(v___f_1796_, 0, v___x_1770_);
lean_closure_set(v___f_1796_, 1, v___x_1790_);
lean_closure_set(v___f_1796_, 2, v___x_1771_);
lean_closure_set(v___f_1796_, 3, v_beta_1782_);
lean_closure_set(v___f_1796_, 4, v___x_1795_);
lean_closure_set(v___f_1796_, 5, v_alpha_1769_);
lean_closure_set(v___f_1796_, 6, v_numDiscrs_1772_);
lean_closure_set(v___f_1796_, 7, v___f_1773_);
lean_closure_set(v___f_1796_, 8, v_a_1774_);
lean_closure_set(v___f_1796_, 9, v_a_1775_);
lean_closure_set(v___f_1796_, 10, v_levelParams_1776_);
lean_closure_set(v___f_1796_, 11, v_matcherName_1777_);
lean_closure_set(v___f_1796_, 12, v___x_1778_);
lean_closure_set(v___f_1796_, 13, v_matcherInfo_1779_);
lean_closure_set(v___f_1796_, 14, v___x_1768_);
lean_closure_set(v___f_1796_, 15, v___x_1780_);
lean_closure_set(v___f_1796_, 16, v_uElimPos_x3f_1781_);
lean_closure_set(v___f_1796_, 17, v___f_1794_);
v___x_1797_ = l_Lean_Expr_forallE___override(v___x_1789_, v_alpha_1769_, v___x_1791_, v___x_1792_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg(v___x_1788_, v___x_1797_, v___f_1796_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___boxed(lean_object** _args){
lean_object* v___x_1800_ = _args[0];
lean_object* v_alpha_1801_ = _args[1];
lean_object* v___x_1802_ = _args[2];
lean_object* v___x_1803_ = _args[3];
lean_object* v_numDiscrs_1804_ = _args[4];
lean_object* v___f_1805_ = _args[5];
lean_object* v_a_1806_ = _args[6];
lean_object* v_a_1807_ = _args[7];
lean_object* v_levelParams_1808_ = _args[8];
lean_object* v_matcherName_1809_ = _args[9];
lean_object* v___x_1810_ = _args[10];
lean_object* v_matcherInfo_1811_ = _args[11];
lean_object* v___x_1812_ = _args[12];
lean_object* v_uElimPos_x3f_1813_ = _args[13];
lean_object* v_beta_1814_ = _args[14];
lean_object* v___y_1815_ = _args[15];
lean_object* v___y_1816_ = _args[16];
lean_object* v___y_1817_ = _args[17];
lean_object* v___y_1818_ = _args[18];
lean_object* v___y_1819_ = _args[19];
_start:
{
lean_object* v_res_1820_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7(v___x_1800_, v_alpha_1801_, v___x_1802_, v___x_1803_, v_numDiscrs_1804_, v___f_1805_, v_a_1806_, v_a_1807_, v_levelParams_1808_, v_matcherName_1809_, v___x_1810_, v_matcherInfo_1811_, v___x_1812_, v_uElimPos_x3f_1813_, v_beta_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
v_res_1820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1820_, 0, _res.v0);
}
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
lean_dec(v___y_1816_);
lean_dec_ref(v___y_1815_);
return v_res_1820_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8(lean_object* v___x_1824_, lean_object* v___x_1825_, lean_object* v___x_1826_, lean_object* v_numDiscrs_1827_, lean_object* v___f_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_levelParams_1831_, lean_object* v_matcherName_1832_, lean_object* v___x_1833_, lean_object* v_matcherInfo_1834_, lean_object* v___x_1835_, lean_object* v_uElimPos_x3f_1836_, lean_object* v_alpha_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_){
_start:
{
lean_object* v___f_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___y_1846_; uint8_t v___y_1847_; 
lean_inc(v_a_1829_);
lean_inc_ref(v_alpha_1837_);
v___f_1843_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__7___boxed), 20, 14);
lean_closure_set(v___f_1843_, 0, v___x_1824_);
lean_closure_set(v___f_1843_, 1, v_alpha_1837_);
lean_closure_set(v___f_1843_, 2, v___x_1825_);
lean_closure_set(v___f_1843_, 3, v___x_1826_);
lean_closure_set(v___f_1843_, 4, v_numDiscrs_1827_);
lean_closure_set(v___f_1843_, 5, v___f_1828_);
lean_closure_set(v___f_1843_, 6, v_a_1829_);
lean_closure_set(v___f_1843_, 7, v_a_1830_);
lean_closure_set(v___f_1843_, 8, v_levelParams_1831_);
lean_closure_set(v___f_1843_, 9, v_matcherName_1832_);
lean_closure_set(v___f_1843_, 10, v___x_1833_);
lean_closure_set(v___f_1843_, 11, v_matcherInfo_1834_);
lean_closure_set(v___f_1843_, 12, v___x_1835_);
lean_closure_set(v___f_1843_, 13, v_uElimPos_x3f_1836_);
v___x_1844_ = l_Lean_Level_param___override(v_a_1829_);
v___x_1845_ = l_Lean_Expr_sort___override(v___x_1844_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_alpha_1837_, v___x_1845_, v___y_1840_, v___y_1841_);
v___y_1846_ = _res.v0;
v___y_1847_ = _res.v1;
}
if (v___y_1847_ == 0)
{
lean_object* v___x_1848_; 
v___x_1848_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg(v___x_1848_, v___y_1846_, v___f_1843_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
}
else
{
uint8_t v_tag_1851_; 
lean_dec_ref(v___f_1843_);
v_tag_1851_ = 1;
struct lean_results_1 _res = {v___y_1846_, v_tag_1851_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___boxed(lean_object** _args){
lean_object* v___x_1852_ = _args[0];
lean_object* v___x_1853_ = _args[1];
lean_object* v___x_1854_ = _args[2];
lean_object* v_numDiscrs_1855_ = _args[3];
lean_object* v___f_1856_ = _args[4];
lean_object* v_a_1857_ = _args[5];
lean_object* v_a_1858_ = _args[6];
lean_object* v_levelParams_1859_ = _args[7];
lean_object* v_matcherName_1860_ = _args[8];
lean_object* v___x_1861_ = _args[9];
lean_object* v_matcherInfo_1862_ = _args[10];
lean_object* v___x_1863_ = _args[11];
lean_object* v_uElimPos_x3f_1864_ = _args[12];
lean_object* v_alpha_1865_ = _args[13];
lean_object* v___y_1866_ = _args[14];
lean_object* v___y_1867_ = _args[15];
lean_object* v___y_1868_ = _args[16];
lean_object* v___y_1869_ = _args[17];
lean_object* v___y_1870_ = _args[18];
_start:
{
lean_object* v_res_1871_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8(v___x_1852_, v___x_1853_, v___x_1854_, v_numDiscrs_1855_, v___f_1856_, v_a_1857_, v_a_1858_, v_levelParams_1859_, v_matcherName_1860_, v___x_1861_, v_matcherInfo_1862_, v___x_1863_, v_uElimPos_x3f_1864_, v_alpha_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
v_res_1871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1871_, 0, _res.v0);
}
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
return v_res_1871_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9(lean_object* v_numParams_1881_, lean_object* v___x_1882_, lean_object* v___x_1883_, lean_object* v_numDiscrs_1884_, lean_object* v___f_1885_, lean_object* v_levelParams_1886_, lean_object* v_matcherName_1887_, lean_object* v_matcherInfo_1888_, lean_object* v___x_1889_, lean_object* v_uElimPos_x3f_1890_, lean_object* v_xs_1891_, lean_object* v_x_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_){
_start:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___y_1902_; uint8_t v___y_1903_; 
v___x_1898_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_1881_);
lean_inc_ref(v_xs_1891_);
v___x_1899_ = l_Array_toSubarray___redArg(v_xs_1891_, v___x_1898_, v_numParams_1881_);
v___x_1900_ = lean_array_get(v___x_1882_, v_xs_1891_, v_numParams_1881_);
lean_dec(v_numParams_1881_);
lean_dec_ref(v_xs_1891_);
v___x_1901_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1901_, v___y_1895_, v___y_1896_);
v___y_1902_ = _res.v0;
v___y_1903_ = _res.v1;
}
if (v___y_1903_ == 0)
{
lean_object* v___x_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; 
v___x_1904_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__3));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1904_, v___y_1895_, v___y_1896_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
if (v___y_1906_ == 0)
{
lean_object* v___f_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
lean_inc(v___y_1902_);
v___f_1907_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__8___boxed), 19, 13);
lean_closure_set(v___f_1907_, 0, v___x_1898_);
lean_closure_set(v___f_1907_, 1, v___x_1900_);
lean_closure_set(v___f_1907_, 2, v___x_1883_);
lean_closure_set(v___f_1907_, 3, v_numDiscrs_1884_);
lean_closure_set(v___f_1907_, 4, v___f_1885_);
lean_closure_set(v___f_1907_, 5, v___y_1905_);
lean_closure_set(v___f_1907_, 6, v___y_1902_);
lean_closure_set(v___f_1907_, 7, v_levelParams_1886_);
lean_closure_set(v___f_1907_, 8, v_matcherName_1887_);
lean_closure_set(v___f_1907_, 9, v___x_1899_);
lean_closure_set(v___f_1907_, 10, v_matcherInfo_1888_);
lean_closure_set(v___f_1907_, 11, v___x_1889_);
lean_closure_set(v___f_1907_, 12, v_uElimPos_x3f_1890_);
v___x_1908_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___closed__5));
v___x_1909_ = l_Lean_Level_param___override(v___y_1902_);
v___x_1910_ = l_Lean_Expr_sort___override(v___x_1909_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg(v___x_1908_, v___x_1910_, v___f_1907_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_);
}
else
{
uint8_t v_tag_1913_; 
lean_dec(v___y_1902_);
lean_dec(v___x_1900_);
lean_dec_ref(v___x_1899_);
lean_dec(v_uElimPos_x3f_1890_);
lean_dec(v___x_1889_);
lean_dec_ref(v_matcherInfo_1888_);
lean_dec(v_matcherName_1887_);
lean_dec(v_levelParams_1886_);
lean_dec_ref(v___f_1885_);
lean_dec(v_numDiscrs_1884_);
lean_dec(v___x_1883_);
v_tag_1913_ = 1;
struct lean_results_1 _res = {v___y_1905_, v_tag_1913_};
return _res;
}
}
else
{
uint8_t v_tag_1914_; 
lean_dec(v___x_1900_);
lean_dec_ref(v___x_1899_);
lean_dec(v_uElimPos_x3f_1890_);
lean_dec(v___x_1889_);
lean_dec_ref(v_matcherInfo_1888_);
lean_dec(v_matcherName_1887_);
lean_dec(v_levelParams_1886_);
lean_dec_ref(v___f_1885_);
lean_dec(v_numDiscrs_1884_);
lean_dec(v___x_1883_);
v_tag_1914_ = 1;
struct lean_results_1 _res = {v___y_1902_, v_tag_1914_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___boxed(lean_object** _args){
lean_object* v_numParams_1915_ = _args[0];
lean_object* v___x_1916_ = _args[1];
lean_object* v___x_1917_ = _args[2];
lean_object* v_numDiscrs_1918_ = _args[3];
lean_object* v___f_1919_ = _args[4];
lean_object* v_levelParams_1920_ = _args[5];
lean_object* v_matcherName_1921_ = _args[6];
lean_object* v_matcherInfo_1922_ = _args[7];
lean_object* v___x_1923_ = _args[8];
lean_object* v_uElimPos_x3f_1924_ = _args[9];
lean_object* v_xs_1925_ = _args[10];
lean_object* v_x_1926_ = _args[11];
lean_object* v___y_1927_ = _args[12];
lean_object* v___y_1928_ = _args[13];
lean_object* v___y_1929_ = _args[14];
lean_object* v___y_1930_ = _args[15];
lean_object* v___y_1931_ = _args[16];
_start:
{
lean_object* v_res_1932_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9(v_numParams_1915_, v___x_1916_, v___x_1917_, v_numDiscrs_1918_, v___f_1919_, v_levelParams_1920_, v_matcherName_1921_, v_matcherInfo_1922_, v___x_1923_, v_uElimPos_x3f_1924_, v_xs_1925_, v_x_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
v_res_1932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1932_, 0, _res.v0);
}
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
lean_dec_ref(v_x_1926_);
lean_dec_ref(v___x_1916_);
return v_res_1932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___redArg(lean_object* v_ref_1933_, lean_object* v_msg_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_){
_start:
{
lean_object* v_toCold_1940_; lean_object* v_currRecDepth_1941_; lean_object* v_ref_1942_; uint16_t v_optionFlags_1943_; uint8_t v_suppressElabErrors_1944_; uint8_t v_checkDeprecated_1945_; uint8_t v_isRecordingDeps_1946_; lean_object* v_ref_1947_; lean_object* v___x_1948_; lean_object* v___y_1949_; uint8_t v___y_1950_; 
v_toCold_1940_ = lean_ctor_get(v___y_1937_, 0);
v_currRecDepth_1941_ = lean_ctor_get(v___y_1937_, 1);
v_ref_1942_ = lean_ctor_get(v___y_1937_, 2);
v_optionFlags_1943_ = lean_ctor_get_uint16(v___y_1937_, sizeof(void*)*3);
v_suppressElabErrors_1944_ = lean_ctor_get_uint8(v___y_1937_, sizeof(void*)*3 + 2);
v_checkDeprecated_1945_ = lean_ctor_get_uint8(v___y_1937_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1946_ = lean_ctor_get_uint8(v___y_1937_, sizeof(void*)*3 + 4);
v_ref_1947_ = l_Lean_replaceRef(v_ref_1933_, v_ref_1942_);
lean_inc(v_currRecDepth_1941_);
lean_inc_ref(v_toCold_1940_);
v___x_1948_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1948_, 0, v_toCold_1940_);
lean_ctor_set(v___x_1948_, 1, v_currRecDepth_1941_);
lean_ctor_set(v___x_1948_, 2, v_ref_1947_);
lean_ctor_set_uint16(v___x_1948_, sizeof(void*)*3, v_optionFlags_1943_);
lean_ctor_set_uint8(v___x_1948_, sizeof(void*)*3 + 2, v_suppressElabErrors_1944_);
lean_ctor_set_uint8(v___x_1948_, sizeof(void*)*3 + 3, v_checkDeprecated_1945_);
lean_ctor_set_uint8(v___x_1948_, sizeof(void*)*3 + 4, v_isRecordingDeps_1946_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg(v_msg_1934_, v___y_1935_, v___y_1936_, v___x_1948_, v___y_1938_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
lean_dec_ref_known(v___x_1948_, 3);
struct lean_results_1 _res = {v___y_1949_, v___y_1950_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___redArg___boxed(lean_object* v_ref_1951_, lean_object* v_msg_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
lean_object* v_res_1958_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___redArg(v_ref_1951_, v_msg_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_);
v_res_1958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1958_, 0, _res.v0);
}
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
lean_dec(v___y_1954_);
lean_dec_ref(v___y_1953_);
lean_dec(v_ref_1951_);
return v_res_1958_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0(void){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1959_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; 
v___x_1960_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0);
v___x_1961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1960_);
return v___x_1961_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1962_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1);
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
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__3(void){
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
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__4(void){
_start:
{
size_t v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___x_1968_ = ((size_t)5ULL);
v___x_1969_ = lean_unsigned_to_nat(0u);
v___x_1970_ = lean_unsigned_to_nat(32u);
v___x_1971_ = lean_mk_empty_array_with_capacity(v___x_1970_);
v___x_1972_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__3);
v___x_1973_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
lean_ctor_set(v___x_1973_, 1, v___x_1971_);
lean_ctor_set(v___x_1973_, 2, v___x_1969_);
lean_ctor_set(v___x_1973_, 3, v___x_1969_);
lean_ctor_set_usize(v___x_1973_, 4, v___x_1968_);
return v___x_1973_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1974_ = lean_box(1);
v___x_1975_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__4);
v___x_1976_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__1);
v___x_1977_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
lean_ctor_set(v___x_1977_, 1, v___x_1975_);
lean_ctor_set(v___x_1977_, 2, v___x_1974_);
return v___x_1977_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7(void){
_start:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1979_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__6));
v___x_1980_ = l_Lean_stringToMessageData(v___x_1979_);
return v___x_1980_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9(void){
_start:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1982_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__8));
v___x_1983_ = l_Lean_stringToMessageData(v___x_1982_);
return v___x_1983_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11(void){
_start:
{
lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1985_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__10));
v___x_1986_ = l_Lean_stringToMessageData(v___x_1985_);
return v___x_1986_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13(void){
_start:
{
lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1988_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__12));
v___x_1989_ = l_Lean_stringToMessageData(v___x_1988_);
return v___x_1989_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15(void){
_start:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1991_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__14));
v___x_1992_ = l_Lean_stringToMessageData(v___x_1991_);
return v___x_1992_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17(void){
_start:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__16));
v___x_1995_ = l_Lean_stringToMessageData(v___x_1994_);
return v___x_1995_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19(void){
_start:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1997_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__18));
v___x_1998_ = l_Lean_stringToMessageData(v___x_1997_);
return v___x_1998_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21(void){
_start:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_2000_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__20));
v___x_2001_ = l_Lean_stringToMessageData(v___x_2000_);
return v___x_2001_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23(void){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__22));
v___x_2004_ = l_Lean_stringToMessageData(v___x_2003_);
return v___x_2004_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25(void){
_start:
{
lean_object* v___x_2006_; lean_object* v___x_2007_; 
v___x_2006_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__24));
v___x_2007_ = l_Lean_stringToMessageData(v___x_2006_);
return v___x_2007_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27(void){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2009_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__26));
v___x_2010_ = l_Lean_stringToMessageData(v___x_2009_);
return v___x_2010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg(lean_object* v_msg_2011_, lean_object* v_declHint_2012_, lean_object* v___y_2013_){
_start:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v_env_2017_; uint8_t v___x_2018_; 
v___x_2015_ = lean_box(0);
v___x_2016_ = lean_st_ref_get(v___y_2013_);
v_env_2017_ = lean_ctor_get(v___x_2016_, 0);
lean_inc_ref(v_env_2017_);
lean_dec(v___x_2016_);
v___x_2018_ = l_Lean_Name_isAnonymous(v_declHint_2012_);
if (v___x_2018_ == 0)
{
uint8_t v_isExporting_2019_; 
v_isExporting_2019_ = lean_ctor_get_uint8(v_env_2017_, sizeof(void*)*13);
if (v_isExporting_2019_ == 0)
{
uint8_t v_tag_2020_; 
lean_dec_ref(v_env_2017_);
lean_dec(v_declHint_2012_);
v_tag_2020_ = 0;
struct lean_results_1 _res = {v_msg_2011_, v_tag_2020_};
return _res;
}
else
{
lean_object* v___x_2021_; uint8_t v___x_2022_; 
lean_inc_ref(v_env_2017_);
v___x_2021_ = l_Lean_Environment_setExporting(v_env_2017_, v___x_2018_);
v___x_2022_ = l_Lean_Environment_contains(v___x_2021_, v_declHint_2012_, v_isExporting_2019_);
if (v___x_2022_ == 0)
{
uint8_t v_tag_2023_; 
lean_dec_ref(v___x_2021_);
lean_dec_ref(v_env_2017_);
lean_dec(v_declHint_2012_);
v_tag_2023_ = 0;
struct lean_results_1 _res = {v_msg_2011_, v_tag_2023_};
return _res;
}
else
{
lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v_c_2029_; lean_object* v___x_2030_; 
v___x_2024_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2);
v___x_2025_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5);
v___x_2026_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2021_);
v___x_2027_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2027_, 0, v___x_2021_);
lean_ctor_set(v___x_2027_, 1, v___x_2024_);
lean_ctor_set(v___x_2027_, 2, v___x_2025_);
lean_ctor_set(v___x_2027_, 3, v___x_2026_);
lean_inc(v_declHint_2012_);
v___x_2028_ = l_Lean_MessageData_ofConstName(v_declHint_2012_, v___x_2018_);
v_c_2029_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2029_, 0, v___x_2027_);
lean_ctor_set(v_c_2029_, 1, v___x_2028_);
v___x_2030_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2021_, v_declHint_2012_);
lean_dec_ref(v___x_2021_);
if (!lean_is_scalar(v___x_2030_))
{
lean_object* v_val_2038_; lean_object* v___x_2039_; lean_object* v_modules_2040_; lean_object* v_moduleNames_2041_; lean_object* v_mod_2042_; uint8_t v___x_2055_; 
v_val_2038_ = lean_ctor_get(v___x_2030_, 0);
lean_inc(v_val_2038_);
lean_dec_ref_known(v___x_2030_, 1);
v___x_2039_ = l_Lean_Environment_header(v_env_2017_);
lean_dec_ref(v_env_2017_);
v_modules_2040_ = lean_ctor_get(v___x_2039_, 3);
lean_inc_ref(v_modules_2040_);
v_moduleNames_2041_ = lean_ctor_get(v___x_2039_, 4);
lean_inc_ref(v_moduleNames_2041_);
lean_dec_ref(v___x_2039_);
v_mod_2042_ = lean_array_get(v___x_2015_, v_moduleNames_2041_, v_val_2038_);
lean_dec_ref(v_moduleNames_2041_);
v___x_2055_ = l_Lean_isPrivateName(v_declHint_2012_);
lean_dec(v_declHint_2012_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; uint8_t v___x_2057_; 
v___x_2056_ = lean_array_get_size(v_modules_2040_);
v___x_2057_ = lean_nat_dec_lt(v_val_2038_, v___x_2056_);
if (v___x_2057_ == 0)
{
lean_dec_ref(v_modules_2040_);
lean_dec(v_val_2038_);
goto v___jp_2043_;
}
else
{
lean_object* v___x_2058_; lean_object* v_toImport_2059_; uint8_t v_isExported_2060_; 
v___x_2058_ = lean_array_fget(v_modules_2040_, v_val_2038_);
lean_dec(v_val_2038_);
lean_dec_ref(v_modules_2040_);
v_toImport_2059_ = lean_ctor_get(v___x_2058_, 0);
lean_inc_ref(v_toImport_2059_);
lean_dec(v___x_2058_);
v_isExported_2060_ = lean_ctor_get_uint8(v_toImport_2059_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2059_);
if (v_isExported_2060_ == 0)
{
goto v___jp_2043_;
}
else
{
lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; uint8_t v_tag_2074_; 
v___x_2061_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17);
v___x_2062_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2062_, 0, v___x_2061_);
lean_ctor_set(v___x_2062_, 1, v_c_2029_);
v___x_2063_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19);
v___x_2064_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2062_);
lean_ctor_set(v___x_2064_, 1, v___x_2063_);
v___x_2065_ = l_Lean_MessageData_ofName(v_mod_2042_);
lean_inc_ref(v___x_2065_);
v___x_2066_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2064_);
lean_ctor_set(v___x_2066_, 1, v___x_2065_);
v___x_2067_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21);
v___x_2068_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2066_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
v___x_2069_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
lean_ctor_set(v___x_2069_, 1, v___x_2065_);
v___x_2070_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23);
v___x_2071_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2069_);
lean_ctor_set(v___x_2071_, 1, v___x_2070_);
v___x_2072_ = l_Lean_MessageData_note(v___x_2071_);
v___x_2073_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2073_, 0, v_msg_2011_);
lean_ctor_set(v___x_2073_, 1, v___x_2072_);
v_tag_2074_ = 0;
struct lean_results_1 _res = {v___x_2073_, v_tag_2074_};
return _res;
}
}
}
else
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; uint8_t v_tag_2085_; 
lean_dec_ref(v_modules_2040_);
lean_dec(v_val_2038_);
v___x_2075_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7);
v___x_2076_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2075_);
lean_ctor_set(v___x_2076_, 1, v_c_2029_);
v___x_2077_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25);
v___x_2078_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2076_);
lean_ctor_set(v___x_2078_, 1, v___x_2077_);
v___x_2079_ = l_Lean_MessageData_ofName(v_mod_2042_);
v___x_2080_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2080_, 0, v___x_2078_);
lean_ctor_set(v___x_2080_, 1, v___x_2079_);
v___x_2081_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27);
v___x_2082_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2080_);
lean_ctor_set(v___x_2082_, 1, v___x_2081_);
v___x_2083_ = l_Lean_MessageData_note(v___x_2082_);
v___x_2084_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2084_, 0, v_msg_2011_);
lean_ctor_set(v___x_2084_, 1, v___x_2083_);
v_tag_2085_ = 0;
struct lean_results_1 _res = {v___x_2084_, v_tag_2085_};
return _res;
}
v___jp_2043_:
{
lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; uint8_t v_tag_2054_; 
v___x_2044_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11);
v___x_2045_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2045_, 0, v___x_2044_);
lean_ctor_set(v___x_2045_, 1, v_c_2029_);
v___x_2046_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13);
v___x_2047_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2047_, 0, v___x_2045_);
lean_ctor_set(v___x_2047_, 1, v___x_2046_);
v___x_2048_ = l_Lean_MessageData_ofName(v_mod_2042_);
v___x_2049_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2049_, 0, v___x_2047_);
lean_ctor_set(v___x_2049_, 1, v___x_2048_);
v___x_2050_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15);
v___x_2051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2049_);
lean_ctor_set(v___x_2051_, 1, v___x_2050_);
v___x_2052_ = l_Lean_MessageData_note(v___x_2051_);
v___x_2053_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2053_, 0, v_msg_2011_);
lean_ctor_set(v___x_2053_, 1, v___x_2052_);
v_tag_2054_ = 0;
struct lean_results_1 _res = {v___x_2053_, v_tag_2054_};
return _res;
}
}
else
{
lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; uint8_t v_tag_2037_; 
lean_dec_ref(v_env_2017_);
lean_dec(v_declHint_2012_);
v___x_2031_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7);
v___x_2032_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2031_);
lean_ctor_set(v___x_2032_, 1, v_c_2029_);
v___x_2033_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9);
v___x_2034_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2034_, 0, v___x_2032_);
lean_ctor_set(v___x_2034_, 1, v___x_2033_);
v___x_2035_ = l_Lean_MessageData_note(v___x_2034_);
v___x_2036_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2036_, 0, v_msg_2011_);
lean_ctor_set(v___x_2036_, 1, v___x_2035_);
v_tag_2037_ = 0;
struct lean_results_1 _res = {v___x_2036_, v_tag_2037_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2086_; 
lean_dec_ref(v_env_2017_);
lean_dec(v_declHint_2012_);
v_tag_2086_ = 0;
struct lean_results_1 _res = {v_msg_2011_, v_tag_2086_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___boxed(lean_object* v_msg_2087_, lean_object* v_declHint_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_){
_start:
{
lean_object* v_res_2091_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg(v_msg_2087_, v_declHint_2088_, v___y_2089_);
v_res_2091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2091_, 0, _res.v0);
}
lean_dec(v___y_2089_);
return v_res_2091_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11(lean_object* v_msg_2092_, lean_object* v_declHint_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_){
_start:
{
lean_object* v___y_2099_; uint8_t v___y_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; uint8_t v_tag_2103_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg(v_msg_2092_, v_declHint_2093_, v___y_2097_);
v___y_2099_ = _res.v0;
v___y_2100_ = _res.v1;
}
v___x_2101_ = l_Lean_unknownIdentifierMessageTag;
v___x_2102_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2101_);
lean_ctor_set(v___x_2102_, 1, v___y_2099_);
v_tag_2103_ = 0;
struct lean_results_1 _res = {v___x_2102_, v_tag_2103_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11___boxed(lean_object* v_msg_2104_, lean_object* v_declHint_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_){
_start:
{
lean_object* v_res_2111_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11(v_msg_2104_, v_declHint_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_);
v_res_2111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2111_, 0, _res.v0);
}
lean_dec(v___y_2109_);
lean_dec_ref(v___y_2108_);
lean_dec(v___y_2107_);
lean_dec_ref(v___y_2106_);
return v_res_2111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___redArg(lean_object* v_ref_2112_, lean_object* v_msg_2113_, lean_object* v_declHint_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_){
_start:
{
lean_object* v___y_2120_; uint8_t v___y_2121_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11(v_msg_2113_, v_declHint_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_);
v___y_2120_ = _res.v0;
v___y_2121_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___redArg(v_ref_2112_, v___y_2120_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___redArg___boxed(lean_object* v_ref_2124_, lean_object* v_msg_2125_, lean_object* v_declHint_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_){
_start:
{
lean_object* v_res_2132_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___redArg(v_ref_2124_, v_msg_2125_, v_declHint_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
v_res_2132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2132_, 0, _res.v0);
}
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec(v_ref_2124_);
return v_res_2132_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2134_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__0));
v___x_2135_ = l_Lean_stringToMessageData(v___x_2134_);
return v___x_2135_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_2137_; lean_object* v___x_2138_; 
v___x_2137_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__2));
v___x_2138_ = l_Lean_stringToMessageData(v___x_2137_);
return v___x_2138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg(lean_object* v_ref_2139_, lean_object* v_constName_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_){
_start:
{
lean_object* v___x_2146_; uint8_t v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v___x_2146_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1);
v___x_2147_ = 0;
lean_inc(v_constName_2140_);
v___x_2148_ = l_Lean_MessageData_ofConstName(v_constName_2140_, v___x_2147_);
v___x_2149_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2149_, 0, v___x_2146_);
lean_ctor_set(v___x_2149_, 1, v___x_2148_);
v___x_2150_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3);
v___x_2151_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2151_, 0, v___x_2149_);
lean_ctor_set(v___x_2151_, 1, v___x_2150_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___redArg(v_ref_2139_, v___x_2151_, v_constName_2140_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_ref_2154_, lean_object* v_constName_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v_res_2161_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg(v_ref_2154_, v_constName_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_);
v_res_2161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2161_, 0, _res.v0);
}
lean_dec(v___y_2159_);
lean_dec_ref(v___y_2158_);
lean_dec(v___y_2157_);
lean_dec_ref(v___y_2156_);
lean_dec(v_ref_2154_);
return v_res_2161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___redArg(lean_object* v_constName_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
lean_object* v_ref_2168_; 
v_ref_2168_ = lean_ctor_get(v___y_2165_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg(v_ref_2168_, v_constName_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___redArg___boxed(lean_object* v_constName_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
lean_object* v_res_2177_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___redArg(v_constName_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_);
v_res_2177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2177_, 0, _res.v0);
}
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec(v___y_2173_);
lean_dec_ref(v___y_2172_);
return v_res_2177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0(lean_object* v_constName_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_){
_start:
{
lean_object* v___x_2184_; lean_object* v_env_2185_; uint8_t v___x_2186_; lean_object* v___x_2187_; 
v___x_2184_ = lean_st_ref_get(v___y_2182_);
v_env_2185_ = lean_ctor_get(v___x_2184_, 0);
lean_inc_ref(v_env_2185_);
lean_dec(v___x_2184_);
v___x_2186_ = 0;
v___x_2187_ = l_Lean_Environment_findConstVal_x3f(v_env_2185_, v_constName_2178_, v___x_2186_);
lean_dec_ref(v_env_2185_);
if (!lean_is_scalar(v___x_2187_))
{
lean_object* v_val_2190_; uint8_t v_tag_2191_; 
lean_dec(v_constName_2178_);
v_val_2190_ = lean_ctor_get(v___x_2187_, 0);
lean_inc(v_val_2190_);
lean_dec_ref_known(v___x_2187_, 1);
v_tag_2191_ = 0;
struct lean_results_1 _res = {v_val_2190_, v_tag_2191_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___redArg(v_constName_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0___boxed(lean_object* v_constName_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_){
_start:
{
lean_object* v_res_2198_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0(v_constName_2192_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_);
v_res_2198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2198_, 0, _res.v0);
}
lean_dec(v___y_2196_);
lean_dec_ref(v___y_2195_);
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
return v_res_2198_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__10(lean_object* v_matcherName_2199_, lean_object* v_matcherInfo_2200_, lean_object* v___x_2201_, lean_object* v___f_2202_, lean_object* v___x_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_){
_start:
{
lean_object* v___y_2209_; uint8_t v___y_2210_; 
lean_inc(v_matcherName_2199_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0(v_matcherName_2199_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_);
v___y_2209_ = _res.v0;
v___y_2210_ = _res.v1;
}
if (v___y_2210_ == 0)
{
lean_object* v_levelParams_2211_; lean_object* v_type_2212_; lean_object* v_numParams_2213_; lean_object* v_numDiscrs_2214_; lean_object* v_uElimPos_x3f_2215_; lean_object* v___x_2216_; lean_object* v___f_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; uint8_t v___x_2220_; 
v_levelParams_2211_ = lean_ctor_get(v___y_2209_, 1);
lean_inc(v_levelParams_2211_);
v_type_2212_ = lean_ctor_get(v___y_2209_, 2);
lean_inc_ref(v_type_2212_);
lean_dec(v___y_2209_);
v_numParams_2213_ = lean_ctor_get(v_matcherInfo_2200_, 0);
lean_inc_n(v_numParams_2213_, 2);
v_numDiscrs_2214_ = lean_ctor_get(v_matcherInfo_2200_, 1);
lean_inc(v_numDiscrs_2214_);
v_uElimPos_x3f_2215_ = lean_ctor_get(v_matcherInfo_2200_, 3);
lean_inc(v_uElimPos_x3f_2215_);
v___x_2216_ = lean_unsigned_to_nat(1u);
v___f_2217_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__9___boxed), 17, 10);
lean_closure_set(v___f_2217_, 0, v_numParams_2213_);
lean_closure_set(v___f_2217_, 1, v___x_2201_);
lean_closure_set(v___f_2217_, 2, v___x_2216_);
lean_closure_set(v___f_2217_, 3, v_numDiscrs_2214_);
lean_closure_set(v___f_2217_, 4, v___f_2202_);
lean_closure_set(v___f_2217_, 5, v_levelParams_2211_);
lean_closure_set(v___f_2217_, 6, v_matcherName_2199_);
lean_closure_set(v___f_2217_, 7, v_matcherInfo_2200_);
lean_closure_set(v___f_2217_, 8, v___x_2203_);
lean_closure_set(v___f_2217_, 9, v_uElimPos_x3f_2215_);
v___x_2218_ = lean_nat_add(v_numParams_2213_, v___x_2216_);
lean_dec(v_numParams_2213_);
v___x_2219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
v___x_2220_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg(v_type_2212_, v___x_2219_, v___f_2217_, v___x_2220_, v___x_2220_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_);
}
else
{
uint8_t v_tag_2223_; 
lean_dec(v___x_2203_);
lean_dec_ref(v___f_2202_);
lean_dec_ref(v___x_2201_);
lean_dec_ref(v_matcherInfo_2200_);
lean_dec(v_matcherName_2199_);
v_tag_2223_ = 1;
struct lean_results_1 _res = {v___y_2209_, v_tag_2223_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__10___boxed(lean_object* v_matcherName_2224_, lean_object* v_matcherInfo_2225_, lean_object* v___x_2226_, lean_object* v___f_2227_, lean_object* v___x_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_){
_start:
{
lean_object* v_res_2234_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__10(v_matcherName_2224_, v_matcherInfo_2225_, v___x_2226_, v___f_2227_, v___x_2228_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
v_res_2234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2234_, 0, _res.v0);
}
lean_dec(v___y_2232_);
lean_dec_ref(v___y_2231_);
lean_dec(v___y_2230_);
lean_dec_ref(v___y_2229_);
return v_res_2234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__11(lean_object* v___x_2235_, lean_object* v_e_2236_){
_start:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2237_ = l_Lean_indentD(v_e_2236_);
v___x_2238_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2235_);
lean_ctor_set(v___x_2238_, 1, v___x_2237_);
return v___x_2238_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__12(lean_object* v___f_2239_, lean_object* v___f_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_){
_start:
{
lean_object* v___y_2246_; uint8_t v___y_2247_; 
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___f_2239_, v___f_2240_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_);
v___y_2246_ = _res.v0;
v___y_2247_ = _res.v1;
}
if (v___y_2247_ == 0)
{
uint8_t v_tag_2248_; 
v_tag_2248_ = 0;
struct lean_results_1 _res = {v___y_2246_, v_tag_2248_};
return _res;
}
else
{
uint8_t v_tag_2249_; 
v_tag_2249_ = 1;
struct lean_results_1 _res = {v___y_2246_, v_tag_2249_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__12___boxed(lean_object* v___f_2250_, lean_object* v___f_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_){
_start:
{
lean_object* v_res_2257_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__12(v___f_2250_, v___f_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_);
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
lean_dec(v___y_2255_);
lean_dec_ref(v___y_2254_);
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
return v_res_2257_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__4(void){
_start:
{
lean_object* v___x_2263_; lean_object* v___x_2264_; 
v___x_2263_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__3));
v___x_2264_ = l_Lean_stringToMessageData(v___x_2263_);
return v___x_2264_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher(lean_object* v_matcherName_2265_, lean_object* v_matcherInfo_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_){
_start:
{
lean_object* v___f_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v_env_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___f_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___f_2283_; lean_object* v___f_2284_; lean_object* v___y_2285_; uint8_t v___y_2286_; 
v___f_2272_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__0));
v___x_2273_ = l_Lean_instInhabitedExpr;
v___x_2274_ = lean_st_ref_get(v_a_2270_);
v_env_2275_ = lean_ctor_get(v___x_2274_, 0);
lean_inc_ref(v_env_2275_);
lean_dec(v___x_2274_);
lean_inc_n(v_matcherName_2265_, 3);
v___x_2276_ = l_Lean_mkPrivateName(v_env_2275_, v_matcherName_2265_);
lean_dec_ref(v_env_2275_);
v___x_2277_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__2));
v___x_2278_ = l_Lean_Name_append(v___x_2276_, v___x_2277_);
lean_inc_n(v___x_2278_, 2);
v___f_2279_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__10___boxed), 10, 5);
lean_closure_set(v___f_2279_, 0, v_matcherName_2265_);
lean_closure_set(v___f_2279_, 1, v_matcherInfo_2266_);
lean_closure_set(v___f_2279_, 2, v___x_2273_);
lean_closure_set(v___f_2279_, 3, v___f_2272_);
lean_closure_set(v___f_2279_, 4, v___x_2278_);
v___x_2280_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__4, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___closed__4);
v___x_2281_ = l_Lean_MessageData_ofName(v_matcherName_2265_);
v___x_2282_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2280_);
lean_ctor_set(v___x_2282_, 1, v___x_2281_);
v___f_2283_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__11), 2, 1);
lean_closure_set(v___f_2283_, 0, v___x_2282_);
v___f_2284_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__12___boxed), 7, 2);
lean_closure_set(v___f_2284_, 0, v___f_2279_);
lean_closure_set(v___f_2284_, 1, v___f_2283_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeConst(v_matcherName_2265_, v___x_2278_, v___f_2284_, v_a_2267_, v_a_2268_, v_a_2269_, v_a_2270_);
v___y_2285_ = _res.v0;
v___y_2286_ = _res.v1;
}
if (v___y_2286_ == 0)
{
uint8_t v_tag_2287_; 
lean_dec(v___y_2285_);
v_tag_2287_ = 0;
struct lean_results_1 _res = {v___x_2278_, v_tag_2287_};
return _res;
}
else
{
uint8_t v_tag_2288_; 
lean_dec(v___x_2278_);
v_tag_2288_ = 1;
struct lean_results_1 _res = {v___y_2285_, v_tag_2288_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___boxed(lean_object* v_matcherName_2289_, lean_object* v_matcherInfo_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_){
_start:
{
lean_object* v_res_2296_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher(v_matcherName_2289_, v_matcherInfo_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_);
v_res_2296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2296_, 0, _res.v0);
}
lean_dec(v_a_2294_);
lean_dec_ref(v_a_2293_);
lean_dec(v_a_2292_);
lean_dec_ref(v_a_2291_);
return v_res_2296_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5(lean_object* v_as_2297_, lean_object* v_as_x27_2298_, lean_object* v_b_2299_, lean_object* v_a_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___redArg(v_as_x27_2298_, v_b_2299_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5___boxed(lean_object* v_as_2308_, lean_object* v_as_x27_2309_, lean_object* v_b_2310_, lean_object* v_a_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
lean_object* v_res_2317_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__5(v_as_2308_, v_as_x27_2309_, v_b_2310_, v_a_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
v_res_2317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2317_, 0, _res.v0);
}
lean_dec(v___y_2315_);
lean_dec_ref(v___y_2314_);
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
lean_dec(v_as_x27_2309_);
lean_dec(v_as_2308_);
return v_res_2317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8(lean_object* v_00_u03b1_2318_, lean_object* v_name_2319_, uint8_t v_bi_2320_, lean_object* v_type_2321_, lean_object* v_k_2322_, uint8_t v_kind_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___redArg(v_name_2319_, v_bi_2320_, v_type_2321_, v_k_2322_, v_kind_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8___boxed(lean_object* v_00_u03b1_2331_, lean_object* v_name_2332_, lean_object* v_bi_2333_, lean_object* v_type_2334_, lean_object* v_k_2335_, lean_object* v_kind_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_){
_start:
{
uint8_t v_bi_boxed_2342_; uint8_t v_kind_boxed_2343_; lean_object* v_res_2344_; 
v_bi_boxed_2342_ = lean_unbox(v_bi_2333_);
v_kind_boxed_2343_ = lean_unbox(v_kind_2336_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7_spec__8(v_00_u03b1_2331_, v_name_2332_, v_bi_boxed_2342_, v_type_2334_, v_k_2335_, v_kind_boxed_2343_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
v_res_2344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2344_, 0, _res.v0);
}
lean_dec(v___y_2340_);
lean_dec_ref(v___y_2339_);
lean_dec(v___y_2338_);
lean_dec_ref(v___y_2337_);
return v_res_2344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7(lean_object* v_00_u03b1_2345_, lean_object* v_name_2346_, lean_object* v_type_2347_, lean_object* v_k_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___redArg(v_name_2346_, v_type_2347_, v_k_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7___boxed(lean_object* v_00_u03b1_2356_, lean_object* v_name_2357_, lean_object* v_type_2358_, lean_object* v_k_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_){
_start:
{
lean_object* v_res_2365_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__7(v_00_u03b1_2356_, v_name_2357_, v_type_2358_, v_k_2359_, v___y_2360_, v___y_2361_, v___y_2362_, v___y_2363_);
v_res_2365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2365_, 0, _res.v0);
}
lean_dec(v___y_2363_);
lean_dec_ref(v___y_2362_);
lean_dec(v___y_2361_);
lean_dec_ref(v___y_2360_);
return v_res_2365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0(lean_object* v_00_u03b1_2366_, lean_object* v_constName_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___redArg(v_constName_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2375_, lean_object* v_constName_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_){
_start:
{
lean_object* v_res_2382_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0(v_00_u03b1_2375_, v_constName_2376_, v___y_2377_, v___y_2378_, v___y_2379_, v___y_2380_);
v_res_2382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2382_, 0, _res.v0);
}
lean_dec(v___y_2380_);
lean_dec_ref(v___y_2379_);
lean_dec(v___y_2378_);
lean_dec_ref(v___y_2377_);
return v_res_2382_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_2383_, lean_object* v_ref_2384_, lean_object* v_constName_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg(v_ref_2384_, v_constName_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_2393_, lean_object* v_ref_2394_, lean_object* v_constName_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_){
_start:
{
lean_object* v_res_2401_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4(v_00_u03b1_2393_, v_ref_2394_, v_constName_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v_res_2401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2401_, 0, _res.v0);
}
lean_dec(v___y_2399_);
lean_dec_ref(v___y_2398_);
lean_dec(v___y_2397_);
lean_dec_ref(v___y_2396_);
lean_dec(v_ref_2394_);
return v_res_2401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10(lean_object* v_00_u03b1_2402_, lean_object* v_ref_2403_, lean_object* v_msg_2404_, lean_object* v_declHint_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___redArg(v_ref_2403_, v_msg_2404_, v_declHint_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10___boxed(lean_object* v_00_u03b1_2413_, lean_object* v_ref_2414_, lean_object* v_msg_2415_, lean_object* v_declHint_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_){
_start:
{
lean_object* v_res_2422_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10(v_00_u03b1_2413_, v_ref_2414_, v_msg_2415_, v_declHint_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_);
v_res_2422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2422_, 0, _res.v0);
}
lean_dec(v___y_2420_);
lean_dec_ref(v___y_2419_);
lean_dec(v___y_2418_);
lean_dec_ref(v___y_2417_);
lean_dec(v_ref_2414_);
return v_res_2422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12(lean_object* v_msg_2423_, lean_object* v_declHint_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg(v_msg_2423_, v_declHint_2424_, v___y_2428_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___boxed(lean_object* v_msg_2432_, lean_object* v_declHint_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
lean_object* v_res_2439_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12(v_msg_2432_, v_declHint_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
v_res_2439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2439_, 0, _res.v0);
}
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
lean_dec(v___y_2435_);
lean_dec_ref(v___y_2434_);
return v_res_2439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12(lean_object* v_00_u03b1_2440_, lean_object* v_ref_2441_, lean_object* v_msg_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___redArg(v_ref_2441_, v_msg_2442_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12___boxed(lean_object* v_00_u03b1_2450_, lean_object* v_ref_2451_, lean_object* v_msg_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_){
_start:
{
lean_object* v_res_2458_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__12(v_00_u03b1_2450_, v_ref_2451_, v_msg_2452_, v___y_2453_, v___y_2454_, v___y_2455_, v___y_2456_);
v_res_2458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2458_, 0, _res.v0);
}
lean_dec(v___y_2456_);
lean_dec_ref(v___y_2455_);
lean_dec(v___y_2454_);
lean_dec_ref(v___y_2453_);
lean_dec(v_ref_2451_);
return v_res_2458_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2(lean_object* v_msg_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_){
_start:
{
lean_object* v___f_2469_; lean_object* v___x_31112__overap_2470_; lean_object* v___x_2471_; 
v___f_2469_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2___closed__0));
v___x_31112__overap_2470_ = lean_panic_fn_borrowed(v___f_2469_, v_msg_2460_);
lean_inc(v___y_2467_);
lean_inc_ref(v___y_2466_);
lean_inc(v___y_2465_);
lean_inc_ref(v___y_2464_);
lean_inc(v___y_2463_);
lean_inc_ref(v___y_2462_);
lean_inc(v___y_2461_);
v___x_2471_ = lean_apply_8(v___x_31112__overap_2470_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2471_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2471_);
lean_dec_ref(v___x_2471_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2___boxed(lean_object* v_msg_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_){
_start:
{
lean_object* v_res_2481_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2(v_msg_2472_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v_res_2481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2481_, 0, _res.v0);
}
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
lean_dec(v___y_2475_);
lean_dec_ref(v___y_2474_);
lean_dec(v___y_2473_);
return v_res_2481_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg___lam__0(lean_object* v_k_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v_b_2486_, lean_object* v_c_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_){
_start:
{
lean_object* v___x_2493_; 
lean_inc(v___y_2491_);
lean_inc_ref(v___y_2490_);
lean_inc(v___y_2489_);
lean_inc_ref(v___y_2488_);
lean_inc(v___y_2485_);
lean_inc_ref(v___y_2484_);
lean_inc(v___y_2483_);
v___x_2493_ = lean_apply_10(v_k_2482_, v_b_2486_, v_c_2487_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2493_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2493_);
lean_dec_ref(v___x_2493_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg___lam__0___boxed(lean_object* v_k_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v_b_2498_, lean_object* v_c_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_){
_start:
{
lean_object* v_res_2505_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg___lam__0(v_k_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v_b_2498_, v_c_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_);
v_res_2505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2505_, 0, _res.v0);
}
lean_dec(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec(v___y_2497_);
lean_dec_ref(v___y_2496_);
lean_dec(v___y_2495_);
return v_res_2505_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg(lean_object* v_e_2506_, lean_object* v_k_2507_, uint8_t v_cleanupAnnotations_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_){
_start:
{
lean_object* v___f_2517_; uint8_t v___x_2518_; uint8_t v___x_2519_; lean_object* v___x_2520_; lean_object* v___y_2521_; uint8_t v___y_2522_; 
lean_inc(v___y_2511_);
lean_inc_ref(v___y_2510_);
lean_inc(v___y_2509_);
v___f_2517_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg___lam__0___boxed), 11, 4);
lean_closure_set(v___f_2517_, 0, v_k_2507_);
lean_closure_set(v___f_2517_, 1, v___y_2509_);
lean_closure_set(v___f_2517_, 2, v___y_2510_);
lean_closure_set(v___f_2517_, 3, v___y_2511_);
v___x_2518_ = 1;
v___x_2519_ = 0;
v___x_2520_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_2506_, v___x_2518_, v___x_2519_, v___x_2518_, v___x_2519_, v___x_2520_, v___f_2517_, v_cleanupAnnotations_2508_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_);
v___y_2521_ = _res.v0;
v___y_2522_ = _res.v1;
}
if (v___y_2522_ == 0)
{
struct lean_results_1 _res = {v___y_2521_, v___y_2522_};
return _res;
}
else
{
uint8_t v_tag_2523_; 
v_tag_2523_ = 1;
struct lean_results_1 _res = {v___y_2521_, v_tag_2523_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg___boxed(lean_object* v_e_2524_, lean_object* v_k_2525_, lean_object* v_cleanupAnnotations_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2535_; lean_object* v_res_2536_; 
v_cleanupAnnotations_boxed_2535_ = lean_unbox(v_cleanupAnnotations_2526_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg(v_e_2524_, v_k_2525_, v_cleanupAnnotations_boxed_2535_, v___y_2527_, v___y_2528_, v___y_2529_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_);
v_res_2536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2536_, 0, _res.v0);
}
lean_dec(v___y_2533_);
lean_dec_ref(v___y_2532_);
lean_dec(v___y_2531_);
lean_dec_ref(v___y_2530_);
lean_dec(v___y_2529_);
lean_dec_ref(v___y_2528_);
lean_dec(v___y_2527_);
return v_res_2536_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3(lean_object* v_00_u03b1_2537_, lean_object* v_e_2538_, lean_object* v_k_2539_, uint8_t v_cleanupAnnotations_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg(v_e_2538_, v_k_2539_, v_cleanupAnnotations_2540_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___boxed(lean_object* v_00_u03b1_2551_, lean_object* v_e_2552_, lean_object* v_k_2553_, lean_object* v_cleanupAnnotations_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2563_; lean_object* v_res_2564_; 
v_cleanupAnnotations_boxed_2563_ = lean_unbox(v_cleanupAnnotations_2554_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3(v_00_u03b1_2551_, v_e_2552_, v_k_2553_, v_cleanupAnnotations_boxed_2563_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_);
v_res_2564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2564_, 0, _res.v0);
}
lean_dec(v___y_2561_);
lean_dec_ref(v___y_2560_);
lean_dec(v___y_2559_);
lean_dec_ref(v___y_2558_);
lean_dec(v___y_2557_);
lean_dec_ref(v___y_2556_);
lean_dec(v___y_2555_);
return v_res_2564_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___lam__0(uint8_t v___x_2565_, uint8_t v___x_2566_, uint8_t v___x_2567_, lean_object* v_xs_2568_, lean_object* v_motiveBody_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_){
_start:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; uint8_t v___x_2584_; 
v___x_2578_ = l_Lean_Expr_bindingDomain_x21(v_motiveBody_2569_);
v___x_2579_ = l_Lean_Expr_bindingName_x21(v___x_2578_);
v___x_2580_ = l_Lean_Expr_bindingDomain_x21(v___x_2578_);
v___x_2581_ = l_Lean_Expr_bindingBody_x21(v___x_2578_);
lean_dec_ref(v___x_2578_);
v___x_2582_ = l_Lean_Expr_bindingDomain_x21(v___x_2581_);
lean_dec_ref(v___x_2581_);
v___x_2583_ = l_Lean_Expr_lam___override(v___x_2579_, v___x_2580_, v___x_2582_, v___x_2565_);
v___x_2584_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_xs_2568_, v___x_2583_, v___x_2566_, v___x_2567_, v___x_2566_, v___x_2567_, v___x_2584_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___lam__0___boxed(lean_object* v___x_2587_, lean_object* v___x_2588_, lean_object* v___x_2589_, lean_object* v_xs_2590_, lean_object* v_motiveBody_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_){
_start:
{
uint8_t v___x_37124__boxed_2600_; uint8_t v___x_37125__boxed_2601_; uint8_t v___x_37126__boxed_2602_; lean_object* v_res_2603_; 
v___x_37124__boxed_2600_ = lean_unbox(v___x_2587_);
v___x_37125__boxed_2601_ = lean_unbox(v___x_2588_);
v___x_37126__boxed_2602_ = lean_unbox(v___x_2589_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___lam__0(v___x_37124__boxed_2600_, v___x_37125__boxed_2601_, v___x_37126__boxed_2602_, v_xs_2590_, v_motiveBody_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, v___y_2598_);
v_res_2603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2603_, 0, _res.v0);
}
lean_dec(v___y_2598_);
lean_dec_ref(v___y_2597_);
lean_dec(v___y_2596_);
lean_dec_ref(v___y_2595_);
lean_dec(v___y_2594_);
lean_dec_ref(v___y_2593_);
lean_dec(v___y_2592_);
lean_dec_ref(v_motiveBody_2591_);
lean_dec_ref(v_xs_2590_);
return v_res_2603_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__4(size_t v_sz_2604_, size_t v_i_2605_, lean_object* v_bs_2606_){
_start:
{
uint8_t v___x_2607_; 
v___x_2607_ = lean_usize_dec_lt(v_i_2605_, v_sz_2604_);
if (v___x_2607_ == 0)
{
return v_bs_2606_;
}
else
{
lean_object* v_v_2608_; lean_object* v___x_2609_; lean_object* v_bs_x27_2610_; lean_object* v___x_2611_; size_t v___x_2612_; size_t v___x_2613_; lean_object* v___x_2614_; 
v_v_2608_ = lean_array_uget(v_bs_2606_, v_i_2605_);
v___x_2609_ = lean_unsigned_to_nat(0u);
v_bs_x27_2610_ = lean_array_uset(v_bs_2606_, v_i_2605_, v___x_2609_);
v___x_2611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2611_, 0, v_v_2608_);
v___x_2612_ = ((size_t)1ULL);
v___x_2613_ = lean_usize_add(v_i_2605_, v___x_2612_);
v___x_2614_ = lean_array_uset(v_bs_x27_2610_, v_i_2605_, v___x_2611_);
v_i_2605_ = v___x_2613_;
v_bs_2606_ = v___x_2614_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__4___boxed(lean_object* v_sz_2616_, lean_object* v_i_2617_, lean_object* v_bs_2618_){
_start:
{
size_t v_sz_boxed_2619_; size_t v_i_boxed_2620_; lean_object* v_res_2621_; 
v_sz_boxed_2619_ = lean_unbox_usize(v_sz_2616_);
lean_dec(v_sz_2616_);
v_i_boxed_2620_ = lean_unbox_usize(v_i_2617_);
lean_dec(v_i_2617_);
v_res_2621_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__4(v_sz_boxed_2619_, v_i_boxed_2620_, v_bs_2618_);
return v_res_2621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___redArg(lean_object* v_msg_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_){
_start:
{
lean_object* v_ref_2628_; lean_object* v___y_2629_; uint8_t v___y_2630_; lean_object* v___x_2631_; uint8_t v_tag_2632_; 
v_ref_2628_ = lean_ctor_get(v___y_2625_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3_spec__4(v_msg_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_);
v___y_2629_ = _res.v0;
v___y_2630_ = _res.v1;
}
lean_inc(v_ref_2628_);
v___x_2631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2631_, 0, v_ref_2628_);
lean_ctor_set(v___x_2631_, 1, v___y_2629_);
v_tag_2632_ = 1;
struct lean_results_1 _res = {v___x_2631_, v_tag_2632_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___redArg___boxed(lean_object* v_msg_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_){
_start:
{
lean_object* v_res_2639_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___redArg(v_msg_2633_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_);
v_res_2639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2639_, 0, _res.v0);
}
lean_dec(v___y_2637_);
lean_dec_ref(v___y_2636_);
lean_dec(v___y_2635_);
lean_dec_ref(v___y_2634_);
return v_res_2639_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___redArg(lean_object* v_declName_2640_, lean_object* v___y_2641_){
_start:
{
lean_object* v___x_2643_; lean_object* v_env_2644_; lean_object* v___x_2645_; uint8_t v_tag_2646_; 
v___x_2643_ = lean_st_ref_get(v___y_2641_);
v_env_2644_ = lean_ctor_get(v___x_2643_, 0);
lean_inc_ref(v_env_2644_);
lean_dec(v___x_2643_);
v___x_2645_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_2644_, v_declName_2640_);
lean_dec_ref(v_env_2644_);
v_tag_2646_ = 0;
struct lean_results_1 _res = {v___x_2645_, v_tag_2646_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___redArg___boxed(lean_object* v_declName_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_){
_start:
{
lean_object* v_res_2650_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___redArg(v_declName_2647_, v___y_2648_);
v_res_2650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2650_, 0, _res.v0);
}
lean_dec(v___y_2648_);
return v_res_2650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___redArg(lean_object* v_ref_2651_, lean_object* v_msg_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_){
_start:
{
lean_object* v_toCold_2661_; lean_object* v_currRecDepth_2662_; lean_object* v_ref_2663_; uint16_t v_optionFlags_2664_; uint8_t v_suppressElabErrors_2665_; uint8_t v_checkDeprecated_2666_; uint8_t v_isRecordingDeps_2667_; lean_object* v_ref_2668_; lean_object* v___x_2669_; lean_object* v___y_2670_; uint8_t v___y_2671_; 
v_toCold_2661_ = lean_ctor_get(v___y_2658_, 0);
v_currRecDepth_2662_ = lean_ctor_get(v___y_2658_, 1);
v_ref_2663_ = lean_ctor_get(v___y_2658_, 2);
v_optionFlags_2664_ = lean_ctor_get_uint16(v___y_2658_, sizeof(void*)*3);
v_suppressElabErrors_2665_ = lean_ctor_get_uint8(v___y_2658_, sizeof(void*)*3 + 2);
v_checkDeprecated_2666_ = lean_ctor_get_uint8(v___y_2658_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2667_ = lean_ctor_get_uint8(v___y_2658_, sizeof(void*)*3 + 4);
v_ref_2668_ = l_Lean_replaceRef(v_ref_2651_, v_ref_2663_);
lean_inc(v_currRecDepth_2662_);
lean_inc_ref(v_toCold_2661_);
v___x_2669_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2669_, 0, v_toCold_2661_);
lean_ctor_set(v___x_2669_, 1, v_currRecDepth_2662_);
lean_ctor_set(v___x_2669_, 2, v_ref_2668_);
lean_ctor_set_uint16(v___x_2669_, sizeof(void*)*3, v_optionFlags_2664_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*3 + 2, v_suppressElabErrors_2665_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*3 + 3, v_checkDeprecated_2666_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*3 + 4, v_isRecordingDeps_2667_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___redArg(v_msg_2652_, v___y_2656_, v___y_2657_, v___x_2669_, v___y_2659_);
v___y_2670_ = _res.v0;
v___y_2671_ = _res.v1;
}
lean_dec_ref_known(v___x_2669_, 3);
struct lean_results_1 _res = {v___y_2670_, v___y_2671_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___redArg___boxed(lean_object* v_ref_2672_, lean_object* v_msg_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_){
_start:
{
lean_object* v_res_2682_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___redArg(v_ref_2672_, v_msg_2673_, v___y_2674_, v___y_2675_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_, v___y_2680_);
v_res_2682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2682_, 0, _res.v0);
}
lean_dec(v___y_2680_);
lean_dec_ref(v___y_2679_);
lean_dec(v___y_2678_);
lean_dec_ref(v___y_2677_);
lean_dec(v___y_2676_);
lean_dec_ref(v___y_2675_);
lean_dec(v___y_2674_);
lean_dec(v_ref_2672_);
return v_res_2682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___redArg(lean_object* v_msg_2683_, lean_object* v_declHint_2684_, lean_object* v___y_2685_){
_start:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v_env_2689_; uint8_t v___x_2690_; 
v___x_2687_ = lean_box(0);
v___x_2688_ = lean_st_ref_get(v___y_2685_);
v_env_2689_ = lean_ctor_get(v___x_2688_, 0);
lean_inc_ref(v_env_2689_);
lean_dec(v___x_2688_);
v___x_2690_ = l_Lean_Name_isAnonymous(v_declHint_2684_);
if (v___x_2690_ == 0)
{
uint8_t v_isExporting_2691_; 
v_isExporting_2691_ = lean_ctor_get_uint8(v_env_2689_, sizeof(void*)*13);
if (v_isExporting_2691_ == 0)
{
uint8_t v_tag_2692_; 
lean_dec_ref(v_env_2689_);
lean_dec(v_declHint_2684_);
v_tag_2692_ = 0;
struct lean_results_1 _res = {v_msg_2683_, v_tag_2692_};
return _res;
}
else
{
lean_object* v___x_2693_; uint8_t v___x_2694_; 
lean_inc_ref(v_env_2689_);
v___x_2693_ = l_Lean_Environment_setExporting(v_env_2689_, v___x_2690_);
v___x_2694_ = l_Lean_Environment_contains(v___x_2693_, v_declHint_2684_, v_isExporting_2691_);
if (v___x_2694_ == 0)
{
uint8_t v_tag_2695_; 
lean_dec_ref(v___x_2693_);
lean_dec_ref(v_env_2689_);
lean_dec(v_declHint_2684_);
v_tag_2695_ = 0;
struct lean_results_1 _res = {v_msg_2683_, v_tag_2695_};
return _res;
}
else
{
lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v_c_2703_; lean_object* v___x_2704_; 
v___x_2696_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__2);
v___x_2697_ = lean_unsigned_to_nat(32u);
v___x_2698_ = lean_mk_empty_array_with_capacity(v___x_2697_);
lean_dec_ref(v___x_2698_);
v___x_2699_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__5);
v___x_2700_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2693_);
v___x_2701_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2693_);
lean_ctor_set(v___x_2701_, 1, v___x_2696_);
lean_ctor_set(v___x_2701_, 2, v___x_2699_);
lean_ctor_set(v___x_2701_, 3, v___x_2700_);
lean_inc(v_declHint_2684_);
v___x_2702_ = l_Lean_MessageData_ofConstName(v_declHint_2684_, v___x_2690_);
v_c_2703_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2703_, 0, v___x_2701_);
lean_ctor_set(v_c_2703_, 1, v___x_2702_);
v___x_2704_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2693_, v_declHint_2684_);
lean_dec_ref(v___x_2693_);
if (!lean_is_scalar(v___x_2704_))
{
lean_object* v_val_2712_; lean_object* v___x_2713_; lean_object* v_modules_2714_; lean_object* v_moduleNames_2715_; lean_object* v_mod_2716_; uint8_t v___x_2729_; 
v_val_2712_ = lean_ctor_get(v___x_2704_, 0);
lean_inc(v_val_2712_);
lean_dec_ref_known(v___x_2704_, 1);
v___x_2713_ = l_Lean_Environment_header(v_env_2689_);
lean_dec_ref(v_env_2689_);
v_modules_2714_ = lean_ctor_get(v___x_2713_, 3);
lean_inc_ref(v_modules_2714_);
v_moduleNames_2715_ = lean_ctor_get(v___x_2713_, 4);
lean_inc_ref(v_moduleNames_2715_);
lean_dec_ref(v___x_2713_);
v_mod_2716_ = lean_array_get(v___x_2687_, v_moduleNames_2715_, v_val_2712_);
lean_dec_ref(v_moduleNames_2715_);
v___x_2729_ = l_Lean_isPrivateName(v_declHint_2684_);
lean_dec(v_declHint_2684_);
if (v___x_2729_ == 0)
{
lean_object* v___x_2730_; uint8_t v___x_2731_; 
v___x_2730_ = lean_array_get_size(v_modules_2714_);
v___x_2731_ = lean_nat_dec_lt(v_val_2712_, v___x_2730_);
if (v___x_2731_ == 0)
{
lean_dec_ref(v_modules_2714_);
lean_dec(v_val_2712_);
goto v___jp_2717_;
}
else
{
lean_object* v___x_2732_; lean_object* v_toImport_2733_; uint8_t v_isExported_2734_; 
v___x_2732_ = lean_array_fget(v_modules_2714_, v_val_2712_);
lean_dec(v_val_2712_);
lean_dec_ref(v_modules_2714_);
v_toImport_2733_ = lean_ctor_get(v___x_2732_, 0);
lean_inc_ref(v_toImport_2733_);
lean_dec(v___x_2732_);
v_isExported_2734_ = lean_ctor_get_uint8(v_toImport_2733_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2733_);
if (v_isExported_2734_ == 0)
{
goto v___jp_2717_;
}
else
{
lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; uint8_t v_tag_2748_; 
v___x_2735_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__17);
v___x_2736_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___x_2735_);
lean_ctor_set(v___x_2736_, 1, v_c_2703_);
v___x_2737_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__19);
v___x_2738_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2738_, 0, v___x_2736_);
lean_ctor_set(v___x_2738_, 1, v___x_2737_);
v___x_2739_ = l_Lean_MessageData_ofName(v_mod_2716_);
lean_inc_ref(v___x_2739_);
v___x_2740_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2738_);
lean_ctor_set(v___x_2740_, 1, v___x_2739_);
v___x_2741_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__21);
v___x_2742_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2740_);
lean_ctor_set(v___x_2742_, 1, v___x_2741_);
v___x_2743_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2743_, 0, v___x_2742_);
lean_ctor_set(v___x_2743_, 1, v___x_2739_);
v___x_2744_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__23);
v___x_2745_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2743_);
lean_ctor_set(v___x_2745_, 1, v___x_2744_);
v___x_2746_ = l_Lean_MessageData_note(v___x_2745_);
v___x_2747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2747_, 0, v_msg_2683_);
lean_ctor_set(v___x_2747_, 1, v___x_2746_);
v_tag_2748_ = 0;
struct lean_results_1 _res = {v___x_2747_, v_tag_2748_};
return _res;
}
}
}
else
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; uint8_t v_tag_2759_; 
lean_dec_ref(v_modules_2714_);
lean_dec(v_val_2712_);
v___x_2749_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7);
v___x_2750_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2750_, 0, v___x_2749_);
lean_ctor_set(v___x_2750_, 1, v_c_2703_);
v___x_2751_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__25);
v___x_2752_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2752_, 0, v___x_2750_);
lean_ctor_set(v___x_2752_, 1, v___x_2751_);
v___x_2753_ = l_Lean_MessageData_ofName(v_mod_2716_);
v___x_2754_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2752_);
lean_ctor_set(v___x_2754_, 1, v___x_2753_);
v___x_2755_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__27);
v___x_2756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2754_);
lean_ctor_set(v___x_2756_, 1, v___x_2755_);
v___x_2757_ = l_Lean_MessageData_note(v___x_2756_);
v___x_2758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2758_, 0, v_msg_2683_);
lean_ctor_set(v___x_2758_, 1, v___x_2757_);
v_tag_2759_ = 0;
struct lean_results_1 _res = {v___x_2758_, v_tag_2759_};
return _res;
}
v___jp_2717_:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; uint8_t v_tag_2728_; 
v___x_2718_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__11);
v___x_2719_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2719_, 0, v___x_2718_);
lean_ctor_set(v___x_2719_, 1, v_c_2703_);
v___x_2720_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__13);
v___x_2721_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2721_, 0, v___x_2719_);
lean_ctor_set(v___x_2721_, 1, v___x_2720_);
v___x_2722_ = l_Lean_MessageData_ofName(v_mod_2716_);
v___x_2723_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2723_, 0, v___x_2721_);
lean_ctor_set(v___x_2723_, 1, v___x_2722_);
v___x_2724_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__15);
v___x_2725_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2725_, 0, v___x_2723_);
lean_ctor_set(v___x_2725_, 1, v___x_2724_);
v___x_2726_ = l_Lean_MessageData_note(v___x_2725_);
v___x_2727_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2727_, 0, v_msg_2683_);
lean_ctor_set(v___x_2727_, 1, v___x_2726_);
v_tag_2728_ = 0;
struct lean_results_1 _res = {v___x_2727_, v_tag_2728_};
return _res;
}
}
else
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; uint8_t v_tag_2711_; 
lean_dec_ref(v_env_2689_);
lean_dec(v_declHint_2684_);
v___x_2705_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__7);
v___x_2706_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2706_, 0, v___x_2705_);
lean_ctor_set(v___x_2706_, 1, v_c_2703_);
v___x_2707_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__9);
v___x_2708_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2708_, 0, v___x_2706_);
lean_ctor_set(v___x_2708_, 1, v___x_2707_);
v___x_2709_ = l_Lean_MessageData_note(v___x_2708_);
v___x_2710_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2710_, 0, v_msg_2683_);
lean_ctor_set(v___x_2710_, 1, v___x_2709_);
v_tag_2711_ = 0;
struct lean_results_1 _res = {v___x_2710_, v_tag_2711_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2760_; 
lean_dec_ref(v_env_2689_);
lean_dec(v_declHint_2684_);
v_tag_2760_ = 0;
struct lean_results_1 _res = {v_msg_2683_, v_tag_2760_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___redArg___boxed(lean_object* v_msg_2761_, lean_object* v_declHint_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_){
_start:
{
lean_object* v_res_2765_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___redArg(v_msg_2761_, v_declHint_2762_, v___y_2763_);
v_res_2765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2765_, 0, _res.v0);
}
lean_dec(v___y_2763_);
return v_res_2765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11(lean_object* v_msg_2766_, lean_object* v_declHint_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_){
_start:
{
lean_object* v___y_2776_; uint8_t v___y_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; uint8_t v_tag_2780_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___redArg(v_msg_2766_, v_declHint_2767_, v___y_2774_);
v___y_2776_ = _res.v0;
v___y_2777_ = _res.v1;
}
v___x_2778_ = l_Lean_unknownIdentifierMessageTag;
v___x_2779_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2779_, 0, v___x_2778_);
lean_ctor_set(v___x_2779_, 1, v___y_2776_);
v_tag_2780_ = 0;
struct lean_results_1 _res = {v___x_2779_, v_tag_2780_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11___boxed(lean_object* v_msg_2781_, lean_object* v_declHint_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_){
_start:
{
lean_object* v_res_2791_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11(v_msg_2781_, v_declHint_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_, v___y_2789_);
v_res_2791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2791_, 0, _res.v0);
}
lean_dec(v___y_2789_);
lean_dec_ref(v___y_2788_);
lean_dec(v___y_2787_);
lean_dec_ref(v___y_2786_);
lean_dec(v___y_2785_);
lean_dec_ref(v___y_2784_);
lean_dec(v___y_2783_);
return v_res_2791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___redArg(lean_object* v_ref_2792_, lean_object* v_msg_2793_, lean_object* v_declHint_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_){
_start:
{
lean_object* v___y_2803_; uint8_t v___y_2804_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11(v_msg_2793_, v_declHint_2794_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_);
v___y_2803_ = _res.v0;
v___y_2804_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___redArg(v_ref_2792_, v___y_2803_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___redArg___boxed(lean_object* v_ref_2807_, lean_object* v_msg_2808_, lean_object* v_declHint_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_){
_start:
{
lean_object* v_res_2818_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___redArg(v_ref_2807_, v_msg_2808_, v_declHint_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_);
v_res_2818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2818_, 0, _res.v0);
}
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2815_);
lean_dec(v___y_2814_);
lean_dec_ref(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec_ref(v___y_2811_);
lean_dec(v___y_2810_);
lean_dec(v_ref_2807_);
return v_res_2818_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___redArg(lean_object* v_ref_2819_, lean_object* v_constName_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_){
_start:
{
lean_object* v___x_2829_; uint8_t v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
v___x_2829_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__1);
v___x_2830_ = 0;
lean_inc(v_constName_2820_);
v___x_2831_ = l_Lean_MessageData_ofConstName(v_constName_2820_, v___x_2830_);
v___x_2832_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2832_, 0, v___x_2829_);
lean_ctor_set(v___x_2832_, 1, v___x_2831_);
v___x_2833_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3);
v___x_2834_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2834_, 0, v___x_2832_);
lean_ctor_set(v___x_2834_, 1, v___x_2833_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___redArg(v_ref_2819_, v___x_2834_, v_constName_2820_, v___y_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_, v___y_2827_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___redArg___boxed(lean_object* v_ref_2837_, lean_object* v_constName_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_){
_start:
{
lean_object* v_res_2847_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___redArg(v_ref_2837_, v_constName_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
v_res_2847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2847_, 0, _res.v0);
}
lean_dec(v___y_2845_);
lean_dec_ref(v___y_2844_);
lean_dec(v___y_2843_);
lean_dec_ref(v___y_2842_);
lean_dec(v___y_2841_);
lean_dec_ref(v___y_2840_);
lean_dec(v___y_2839_);
lean_dec(v_ref_2837_);
return v_res_2847_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___redArg(lean_object* v_constName_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_){
_start:
{
lean_object* v_ref_2857_; 
v_ref_2857_ = lean_ctor_get(v___y_2854_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___redArg(v_ref_2857_, v_constName_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_constName_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_){
_start:
{
lean_object* v_res_2869_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___redArg(v_constName_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_);
v_res_2869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2869_, 0, _res.v0);
}
lean_dec(v___y_2867_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec_ref(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec_ref(v___y_2862_);
lean_dec(v___y_2861_);
return v_res_2869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0(lean_object* v_constName_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
lean_object* v___x_2879_; lean_object* v_env_2880_; uint8_t v___x_2881_; lean_object* v___x_2882_; 
v___x_2879_ = lean_st_ref_get(v___y_2877_);
v_env_2880_ = lean_ctor_get(v___x_2879_, 0);
lean_inc_ref(v_env_2880_);
lean_dec(v___x_2879_);
v___x_2881_ = 0;
v___x_2882_ = l_Lean_Environment_find_x3f(v_env_2880_, v_constName_2870_, v___x_2881_);
lean_dec_ref(v_env_2880_);
if (!lean_is_scalar(v___x_2882_))
{
lean_object* v_val_2885_; uint8_t v_tag_2886_; 
lean_dec(v_constName_2870_);
v_val_2885_ = lean_ctor_get(v___x_2882_, 0);
lean_inc(v_val_2885_);
lean_dec_ref_known(v___x_2882_, 1);
v_tag_2886_ = 0;
struct lean_results_1 _res = {v_val_2885_, v_tag_2886_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___redArg(v_constName_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0___boxed(lean_object* v_constName_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_){
_start:
{
lean_object* v_res_2896_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0(v_constName_2887_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
v_res_2896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2896_, 0, _res.v0);
}
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v___y_2888_);
return v_res_2896_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2897_; 
v___x_2897_ = l_instMonadEIO___redArg();
return v___x_2897_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1(lean_object* v_msg_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v_toApplicative_2913_; lean_object* v___x_2915_; uint8_t v_isShared_2916_; uint8_t v_isSharedCheck_2977_; 
v___x_2911_ = lean_obj_once(&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__0, &l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__0_once, _init_l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__0);
v___x_2912_ = l_StateRefT_x27_instMonad___redArg(v___x_2911_);
v_toApplicative_2913_ = lean_ctor_get(v___x_2912_, 0);
v_isSharedCheck_2977_ = !lean_is_exclusive(v___x_2912_);
if (v_isSharedCheck_2977_ == 0)
{
lean_object* v_unused_2978_; 
v_unused_2978_ = lean_ctor_get(v___x_2912_, 1);
lean_dec(v_unused_2978_);
v___x_2915_ = v___x_2912_;
v_isShared_2916_ = v_isSharedCheck_2977_;
goto v_resetjp_2914_;
}
else
{
lean_inc(v_toApplicative_2913_);
lean_dec(v___x_2912_);
v___x_2915_ = lean_box(0);
v_isShared_2916_ = v_isSharedCheck_2977_;
goto v_resetjp_2914_;
}
v_resetjp_2914_:
{
lean_object* v_toFunctor_2917_; lean_object* v_toSeq_2918_; lean_object* v_toSeqLeft_2919_; lean_object* v_toSeqRight_2920_; lean_object* v___x_2922_; uint8_t v_isShared_2923_; uint8_t v_isSharedCheck_2975_; 
v_toFunctor_2917_ = lean_ctor_get(v_toApplicative_2913_, 0);
v_toSeq_2918_ = lean_ctor_get(v_toApplicative_2913_, 2);
v_toSeqLeft_2919_ = lean_ctor_get(v_toApplicative_2913_, 3);
v_toSeqRight_2920_ = lean_ctor_get(v_toApplicative_2913_, 4);
v_isSharedCheck_2975_ = !lean_is_exclusive(v_toApplicative_2913_);
if (v_isSharedCheck_2975_ == 0)
{
lean_object* v_unused_2976_; 
v_unused_2976_ = lean_ctor_get(v_toApplicative_2913_, 1);
lean_dec(v_unused_2976_);
v___x_2922_ = v_toApplicative_2913_;
v_isShared_2923_ = v_isSharedCheck_2975_;
goto v_resetjp_2921_;
}
else
{
lean_inc(v_toSeqRight_2920_);
lean_inc(v_toSeqLeft_2919_);
lean_inc(v_toSeq_2918_);
lean_inc(v_toFunctor_2917_);
lean_dec(v_toApplicative_2913_);
v___x_2922_ = lean_box(0);
v_isShared_2923_ = v_isSharedCheck_2975_;
goto v_resetjp_2921_;
}
v_resetjp_2921_:
{
lean_object* v___f_2924_; lean_object* v___f_2925_; lean_object* v___f_2926_; lean_object* v___f_2927_; lean_object* v___x_2928_; lean_object* v___f_2929_; lean_object* v___f_2930_; lean_object* v___f_2931_; lean_object* v___x_2933_; 
v___f_2924_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__1));
v___f_2925_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__2));
lean_inc_ref(v_toFunctor_2917_);
v___f_2926_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2926_, 0, v_toFunctor_2917_);
v___f_2927_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2927_, 0, v_toFunctor_2917_);
v___x_2928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2928_, 0, v___f_2926_);
lean_ctor_set(v___x_2928_, 1, v___f_2927_);
v___f_2929_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2929_, 0, v_toSeqRight_2920_);
v___f_2930_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2930_, 0, v_toSeqLeft_2919_);
v___f_2931_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2931_, 0, v_toSeq_2918_);
if (v_isShared_2923_ == 0)
{
lean_ctor_set(v___x_2922_, 4, v___f_2929_);
lean_ctor_set(v___x_2922_, 3, v___f_2930_);
lean_ctor_set(v___x_2922_, 2, v___f_2931_);
lean_ctor_set(v___x_2922_, 1, v___f_2924_);
lean_ctor_set(v___x_2922_, 0, v___x_2928_);
v___x_2933_ = v___x_2922_;
goto v_reusejp_2932_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v___x_2928_);
lean_ctor_set(v_reuseFailAlloc_2974_, 1, v___f_2924_);
lean_ctor_set(v_reuseFailAlloc_2974_, 2, v___f_2931_);
lean_ctor_set(v_reuseFailAlloc_2974_, 3, v___f_2930_);
lean_ctor_set(v_reuseFailAlloc_2974_, 4, v___f_2929_);
v___x_2933_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2932_;
}
v_reusejp_2932_:
{
lean_object* v___x_2935_; 
if (v_isShared_2916_ == 0)
{
lean_ctor_set(v___x_2915_, 1, v___f_2925_);
lean_ctor_set(v___x_2915_, 0, v___x_2933_);
v___x_2935_ = v___x_2915_;
goto v_reusejp_2934_;
}
else
{
lean_object* v_reuseFailAlloc_2973_; 
v_reuseFailAlloc_2973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2973_, 0, v___x_2933_);
lean_ctor_set(v_reuseFailAlloc_2973_, 1, v___f_2925_);
v___x_2935_ = v_reuseFailAlloc_2973_;
goto v_reusejp_2934_;
}
v_reusejp_2934_:
{
lean_object* v___x_2936_; lean_object* v_toApplicative_2937_; lean_object* v___x_2939_; uint8_t v_isShared_2940_; uint8_t v_isSharedCheck_2971_; 
v___x_2936_ = l_StateRefT_x27_instMonad___redArg(v___x_2935_);
v_toApplicative_2937_ = lean_ctor_get(v___x_2936_, 0);
v_isSharedCheck_2971_ = !lean_is_exclusive(v___x_2936_);
if (v_isSharedCheck_2971_ == 0)
{
lean_object* v_unused_2972_; 
v_unused_2972_ = lean_ctor_get(v___x_2936_, 1);
lean_dec(v_unused_2972_);
v___x_2939_ = v___x_2936_;
v_isShared_2940_ = v_isSharedCheck_2971_;
goto v_resetjp_2938_;
}
else
{
lean_inc(v_toApplicative_2937_);
lean_dec(v___x_2936_);
v___x_2939_ = lean_box(0);
v_isShared_2940_ = v_isSharedCheck_2971_;
goto v_resetjp_2938_;
}
v_resetjp_2938_:
{
lean_object* v_toFunctor_2941_; lean_object* v_toSeq_2942_; lean_object* v_toSeqLeft_2943_; lean_object* v_toSeqRight_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2969_; 
v_toFunctor_2941_ = lean_ctor_get(v_toApplicative_2937_, 0);
v_toSeq_2942_ = lean_ctor_get(v_toApplicative_2937_, 2);
v_toSeqLeft_2943_ = lean_ctor_get(v_toApplicative_2937_, 3);
v_toSeqRight_2944_ = lean_ctor_get(v_toApplicative_2937_, 4);
v_isSharedCheck_2969_ = !lean_is_exclusive(v_toApplicative_2937_);
if (v_isSharedCheck_2969_ == 0)
{
lean_object* v_unused_2970_; 
v_unused_2970_ = lean_ctor_get(v_toApplicative_2937_, 1);
lean_dec(v_unused_2970_);
v___x_2946_ = v_toApplicative_2937_;
v_isShared_2947_ = v_isSharedCheck_2969_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_toSeqRight_2944_);
lean_inc(v_toSeqLeft_2943_);
lean_inc(v_toSeq_2942_);
lean_inc(v_toFunctor_2941_);
lean_dec(v_toApplicative_2937_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2969_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v___f_2948_; lean_object* v___f_2949_; lean_object* v___f_2950_; lean_object* v___f_2951_; lean_object* v___x_2952_; lean_object* v___f_2953_; lean_object* v___f_2954_; lean_object* v___f_2955_; lean_object* v___x_2957_; 
v___f_2948_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__3));
v___f_2949_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___closed__4));
lean_inc_ref(v_toFunctor_2941_);
v___f_2950_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2950_, 0, v_toFunctor_2941_);
v___f_2951_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2951_, 0, v_toFunctor_2941_);
v___x_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___f_2950_);
lean_ctor_set(v___x_2952_, 1, v___f_2951_);
v___f_2953_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2953_, 0, v_toSeqRight_2944_);
v___f_2954_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2954_, 0, v_toSeqLeft_2943_);
v___f_2955_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2955_, 0, v_toSeq_2942_);
if (v_isShared_2947_ == 0)
{
lean_ctor_set(v___x_2946_, 4, v___f_2953_);
lean_ctor_set(v___x_2946_, 3, v___f_2954_);
lean_ctor_set(v___x_2946_, 2, v___f_2955_);
lean_ctor_set(v___x_2946_, 1, v___f_2948_);
lean_ctor_set(v___x_2946_, 0, v___x_2952_);
v___x_2957_ = v___x_2946_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v___x_2952_);
lean_ctor_set(v_reuseFailAlloc_2968_, 1, v___f_2948_);
lean_ctor_set(v_reuseFailAlloc_2968_, 2, v___f_2955_);
lean_ctor_set(v_reuseFailAlloc_2968_, 3, v___f_2954_);
lean_ctor_set(v_reuseFailAlloc_2968_, 4, v___f_2953_);
v___x_2957_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
lean_object* v___x_2959_; 
if (v_isShared_2940_ == 0)
{
lean_ctor_set(v___x_2939_, 1, v___f_2949_);
lean_ctor_set(v___x_2939_, 0, v___x_2957_);
v___x_2959_ = v___x_2939_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_2967_; 
v_reuseFailAlloc_2967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2967_, 0, v___x_2957_);
lean_ctor_set(v_reuseFailAlloc_2967_, 1, v___f_2949_);
v___x_2959_ = v_reuseFailAlloc_2967_;
goto v_reusejp_2958_;
}
v_reusejp_2958_:
{
lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_32700__overap_2965_; lean_object* v___x_2966_; 
v___x_2960_ = l_StateRefT_x27_instMonad___redArg(v___x_2959_);
v___x_2961_ = l_ReaderT_instMonad___redArg(v___x_2960_);
v___x_2962_ = l_ReaderT_instMonad___redArg(v___x_2961_);
v___x_2963_ = l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
v___x_2964_ = l_instInhabitedOfMonad___redArg(v___x_2962_, v___x_2963_);
v___x_32700__overap_2965_ = lean_panic_fn_borrowed(v___x_2964_, v_msg_2902_);
lean_dec(v___x_2964_);
lean_inc(v___y_2909_);
lean_inc_ref(v___y_2908_);
lean_inc(v___y_2907_);
lean_inc_ref(v___y_2906_);
lean_inc(v___y_2905_);
lean_inc_ref(v___y_2904_);
lean_inc(v___y_2903_);
v___x_2966_ = lean_apply_8(v___x_32700__overap_2965_, v___y_2903_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2966_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2966_);
lean_dec_ref(v___x_2966_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1___boxed(lean_object* v_msg_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_){
_start:
{
lean_object* v_res_2988_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1(v_msg_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_);
v_res_2988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2988_, 0, _res.v0);
}
lean_dec(v___y_2986_);
lean_dec_ref(v___y_2985_);
lean_dec(v___y_2984_);
lean_dec_ref(v___y_2983_);
lean_dec(v___y_2982_);
lean_dec_ref(v___y_2981_);
lean_dec(v___y_2980_);
return v_res_2988_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2992_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__2));
v___x_2993_ = lean_unsigned_to_nat(53u);
v___x_2994_ = lean_unsigned_to_nat(62u);
v___x_2995_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__1));
v___x_2996_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__0));
v___x_2997_ = l_mkPanicMessageWithDecl(v___x_2996_, v___x_2995_, v___x_2994_, v___x_2993_, v___x_2992_);
return v___x_2997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3(size_t v_sz_2998_, size_t v_i_2999_, lean_object* v_bs_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_){
_start:
{
uint8_t v___x_3009_; 
v___x_3009_ = lean_usize_dec_lt(v_i_2999_, v_sz_2998_);
if (v___x_3009_ == 0)
{
uint8_t v_tag_3010_; 
v_tag_3010_ = 0;
struct lean_results_1 _res = {v_bs_3000_, v_tag_3010_};
return _res;
}
else
{
lean_object* v_v_3011_; lean_object* v___x_3012_; lean_object* v_bs_x27_3013_; lean_object* v_a_3015_; lean_object* v___y_3021_; uint8_t v___y_3022_; 
v_v_3011_ = lean_array_uget(v_bs_3000_, v_i_2999_);
v___x_3012_ = lean_unsigned_to_nat(0u);
v_bs_x27_3013_ = lean_array_uset(v_bs_3000_, v_i_2999_, v___x_3012_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0(v_v_3011_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_);
v___y_3021_ = _res.v0;
v___y_3022_ = _res.v1;
}
if (v___y_3022_ == 0)
{
if (lean_obj_tag(v___y_3021_) == 6)
{
lean_object* v_val_3023_; lean_object* v_numFields_3024_; uint8_t v___x_3025_; lean_object* v___x_3026_; 
v_val_3023_ = lean_ctor_get(v___y_3021_, 0);
lean_inc_ref(v_val_3023_);
lean_dec_ref_known(v___y_3021_, 1);
v_numFields_3024_ = lean_ctor_get(v_val_3023_, 4);
lean_inc(v_numFields_3024_);
lean_dec_ref(v_val_3023_);
v___x_3025_ = 0;
v___x_3026_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3026_, 0, v_numFields_3024_);
lean_ctor_set(v___x_3026_, 1, v___x_3012_);
lean_ctor_set_uint8(v___x_3026_, sizeof(void*)*2, v___x_3025_);
v_a_3015_ = v___x_3026_;
goto v___jp_3014_;
}
else
{
lean_object* v___x_3027_; lean_object* v___y_3028_; uint8_t v___y_3029_; 
lean_dec(v___y_3021_);
v___x_3027_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__1(v___x_3027_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_);
v___y_3028_ = _res.v0;
v___y_3029_ = _res.v1;
}
if (v___y_3029_ == 0)
{
v_a_3015_ = v___y_3028_;
goto v___jp_3014_;
}
else
{
uint8_t v_tag_3030_; 
lean_dec_ref(v_bs_x27_3013_);
v_tag_3030_ = 1;
struct lean_results_1 _res = {v___y_3028_, v_tag_3030_};
return _res;
}
}
}
else
{
uint8_t v_tag_3031_; 
lean_dec_ref(v_bs_x27_3013_);
v_tag_3031_ = 1;
struct lean_results_1 _res = {v___y_3021_, v_tag_3031_};
return _res;
}
v___jp_3014_:
{
size_t v___x_3016_; size_t v___x_3017_; lean_object* v___x_3018_; 
v___x_3016_ = ((size_t)1ULL);
v___x_3017_ = lean_usize_add(v_i_2999_, v___x_3016_);
v___x_3018_ = lean_array_uset(v_bs_x27_3013_, v_i_2999_, v_a_3015_);
v_i_2999_ = v___x_3017_;
v_bs_3000_ = v___x_3018_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3___boxed(lean_object* v_sz_3032_, lean_object* v_i_3033_, lean_object* v_bs_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_){
_start:
{
size_t v_sz_boxed_3043_; size_t v_i_boxed_3044_; lean_object* v_res_3045_; 
v_sz_boxed_3043_ = lean_unbox_usize(v_sz_3032_);
lean_dec(v_sz_3032_);
v_i_boxed_3044_ = lean_unbox_usize(v_i_3033_);
lean_dec(v_i_3033_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3(v_sz_boxed_3043_, v_i_boxed_3044_, v_bs_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_);
v_res_3045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3045_, 0, _res.v0);
}
lean_dec(v___y_3041_);
lean_dec_ref(v___y_3040_);
lean_dec(v___y_3039_);
lean_dec_ref(v___y_3038_);
lean_dec(v___y_3037_);
lean_dec_ref(v___y_3036_);
lean_dec(v___y_3035_);
return v_res_3045_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; 
v___x_3046_ = lean_box(0);
v___x_3047_ = lean_unsigned_to_nat(16u);
v___x_3048_ = lean_mk_array(v___x_3047_, v___x_3046_);
return v___x_3048_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__1(void){
_start:
{
lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; 
v___x_3049_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__0, &l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__0_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__0);
v___x_3050_ = lean_unsigned_to_nat(0u);
v___x_3051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3051_, 0, v___x_3050_);
lean_ctor_set(v___x_3051_, 1, v___x_3049_);
return v___x_3051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0(lean_object* v_e_3054_, uint8_t v_alsoCasesOn_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_){
_start:
{
uint8_t v___x_3067_; 
v___x_3067_ = l_Lean_Expr_isApp(v_e_3054_);
if (v___x_3067_ == 0)
{
lean_object* v___x_3068_; uint8_t v_tag_3069_; 
v___x_3068_ = lean_box(0);
v_tag_3069_ = 0;
struct lean_results_1 _res = {v___x_3068_, v_tag_3069_};
return _res;
}
else
{
lean_object* v___x_3070_; 
v___x_3070_ = l_Lean_Expr_getAppFn(v_e_3054_);
if (lean_ptr_tag(v___x_3070_) == 4)
{
lean_object* v_declName_3071_; lean_object* v_us_3072_; lean_object* v___x_3073_; lean_object* v___y_3074_; uint8_t v___y_3075_; 
v_declName_3071_ = lean_ctor_get(v___x_3070_, 0);
lean_inc_n(v_declName_3071_, 2);
v_us_3072_ = lean_ctor_get(v___x_3070_, 1);
lean_inc(v_us_3072_);
lean_dec_ref_known(v___x_3070_, 2);
v___x_3073_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___redArg(v_declName_3071_, v___y_3062_);
v___y_3074_ = _res.v0;
v___y_3075_ = _res.v1;
}
if (lean_obj_tag(v___y_3074_) == 1)
{
lean_object* v_val_3076_; lean_object* v___x_3078_; uint8_t v_isShared_3079_; uint8_t v_isSharedCheck_3110_; 
v_val_3076_ = lean_ctor_get(v___y_3074_, 0);
v_isSharedCheck_3110_ = !lean_is_exclusive(v___y_3074_);
if (v_isSharedCheck_3110_ == 0)
{
v___x_3078_ = v___y_3074_;
v_isShared_3079_ = v_isSharedCheck_3110_;
goto v_resetjp_3077_;
}
else
{
lean_inc(v_val_3076_);
lean_dec(v___y_3074_);
v___x_3078_ = lean_box(0);
v_isShared_3079_ = v_isSharedCheck_3110_;
goto v_resetjp_3077_;
}
v_resetjp_3077_:
{
lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; uint8_t v___x_3084_; 
v___x_3080_ = l_Lean_Expr_getAppNumArgs(v_e_3054_);
v___x_3081_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3080_, v_e_3054_);
lean_dec(v___x_3080_);
v___x_3082_ = lean_array_get_size(v___x_3081_);
v___x_3083_ = l_Lean_Meta_Match_MatcherInfo_arity(v_val_3076_);
v___x_3084_ = lean_nat_dec_lt(v___x_3082_, v___x_3083_);
lean_dec(v___x_3083_);
if (v___x_3084_ == 0)
{
lean_object* v_numParams_3085_; lean_object* v_numDiscrs_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3105_; 
v_numParams_3085_ = lean_ctor_get(v_val_3076_, 0);
v_numDiscrs_3086_ = lean_ctor_get(v_val_3076_, 1);
v___x_3087_ = lean_array_mk(v_us_3072_);
v___x_3088_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_3085_);
v___x_3089_ = l_Array_extract___redArg(v___x_3081_, v___x_3088_, v_numParams_3085_);
v___x_3090_ = l_Lean_Meta_Match_MatcherInfo_getMotivePos(v_val_3076_);
v___x_3091_ = lean_array_get(v___x_3073_, v___x_3081_, v___x_3090_);
lean_dec(v___x_3090_);
v___x_3092_ = lean_unsigned_to_nat(1u);
v___x_3093_ = lean_nat_add(v_numParams_3085_, v___x_3092_);
v___x_3094_ = lean_nat_add(v___x_3093_, v_numDiscrs_3086_);
lean_inc(v___x_3094_);
lean_inc_ref_n(v___x_3081_, 2);
v___x_3095_ = l_Array_toSubarray___redArg(v___x_3081_, v___x_3093_, v___x_3094_);
v___x_3096_ = l_Subarray_copy___redArg(v___x_3095_);
v___x_3097_ = l_Lean_Meta_Match_MatcherInfo_numAlts(v_val_3076_);
v___x_3098_ = lean_nat_add(v___x_3094_, v___x_3097_);
lean_dec(v___x_3097_);
lean_inc(v___x_3098_);
v___x_3099_ = l_Array_toSubarray___redArg(v___x_3081_, v___x_3094_, v___x_3098_);
v___x_3100_ = l_Subarray_copy___redArg(v___x_3099_);
v___x_3101_ = l_Array_toSubarray___redArg(v___x_3081_, v___x_3098_, v___x_3082_);
v___x_3102_ = l_Subarray_copy___redArg(v___x_3101_);
v___x_3103_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3103_, 0, v_val_3076_);
lean_ctor_set(v___x_3103_, 1, v_declName_3071_);
lean_ctor_set(v___x_3103_, 2, v___x_3087_);
lean_ctor_set(v___x_3103_, 3, v___x_3089_);
lean_ctor_set(v___x_3103_, 4, v___x_3091_);
lean_ctor_set(v___x_3103_, 5, v___x_3096_);
lean_ctor_set(v___x_3103_, 6, v___x_3100_);
lean_ctor_set(v___x_3103_, 7, v___x_3102_);
if (v_isShared_3079_ == 0)
{
lean_ctor_set(v___x_3078_, 0, v___x_3103_);
v___x_3105_ = v___x_3078_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v___x_3103_);
v___x_3105_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
uint8_t v_tag_3106_; 
v_tag_3106_ = 0;
struct lean_results_1 _res = {v___x_3105_, v_tag_3106_};
return _res;
}
}
else
{
lean_object* v___x_3108_; uint8_t v_tag_3109_; 
lean_dec_ref(v___x_3081_);
lean_del_object(v___x_3078_);
lean_dec(v_val_3076_);
lean_dec(v_us_3072_);
lean_dec(v_declName_3071_);
v___x_3108_ = lean_box(0);
v_tag_3109_ = 0;
struct lean_results_1 _res = {v___x_3108_, v_tag_3109_};
return _res;
}
}
}
else
{
lean_object* v___x_3111_; 
lean_dec(v___y_3074_);
v___x_3111_ = lean_st_ref_get(v___y_3062_);
if (v_alsoCasesOn_3055_ == 0)
{
lean_dec(v___x_3111_);
lean_dec(v_us_3072_);
lean_dec(v_declName_3071_);
goto v___jp_3064_;
}
else
{
lean_object* v_env_3112_; uint8_t v___x_3113_; 
v_env_3112_ = lean_ctor_get(v___x_3111_, 0);
lean_inc_ref(v_env_3112_);
lean_dec(v___x_3111_);
lean_inc(v_declName_3071_);
v___x_3113_ = l_Lean_isCasesOnRecursor(v_env_3112_, v_declName_3071_);
lean_dec_ref(v_env_3112_);
if (v___x_3113_ == 0)
{
lean_dec(v_us_3072_);
lean_dec(v_declName_3071_);
goto v___jp_3064_;
}
else
{
lean_object* v_indName_3114_; lean_object* v___y_3115_; uint8_t v___y_3116_; 
v_indName_3114_ = l_Lean_Name_getPrefix(v_declName_3071_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0(v_indName_3114_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_);
v___y_3115_ = _res.v0;
v___y_3116_ = _res.v1;
}
if (v___y_3116_ == 0)
{
if (lean_obj_tag(v___y_3115_) == 5)
{
lean_object* v_val_3117_; lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3182_; 
v_val_3117_ = lean_ctor_get(v___y_3115_, 0);
v_isSharedCheck_3182_ = !lean_is_exclusive(v___y_3115_);
if (v_isSharedCheck_3182_ == 0)
{
v___x_3119_ = v___y_3115_;
v_isShared_3120_ = v_isSharedCheck_3182_;
goto v_resetjp_3118_;
}
else
{
lean_inc(v_val_3117_);
lean_dec(v___y_3115_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3182_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
lean_object* v_toConstantVal_3121_; lean_object* v_numParams_3122_; lean_object* v_numIndices_3123_; lean_object* v_ctors_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; uint8_t v___x_3134_; 
v_toConstantVal_3121_ = lean_ctor_get(v_val_3117_, 0);
lean_inc_ref(v_toConstantVal_3121_);
v_numParams_3122_ = lean_ctor_get(v_val_3117_, 1);
lean_inc(v_numParams_3122_);
v_numIndices_3123_ = lean_ctor_get(v_val_3117_, 2);
lean_inc(v_numIndices_3123_);
v_ctors_3124_ = lean_ctor_get(v_val_3117_, 4);
lean_inc(v_ctors_3124_);
v___x_3125_ = l_Lean_Expr_getAppNumArgs(v_e_3054_);
v___x_3126_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3125_, v_e_3054_);
lean_dec(v___x_3125_);
v___x_3127_ = lean_unsigned_to_nat(1u);
v___x_3128_ = lean_nat_add(v_numParams_3122_, v___x_3127_);
v___x_3129_ = lean_nat_add(v___x_3128_, v_numIndices_3123_);
v___x_3130_ = lean_nat_add(v___x_3129_, v___x_3127_);
lean_dec(v___x_3129_);
v___x_3131_ = l_Lean_InductiveVal_numCtors(v_val_3117_);
lean_dec_ref(v_val_3117_);
v___x_3132_ = lean_nat_add(v___x_3130_, v___x_3131_);
lean_dec(v___x_3131_);
v___x_3133_ = lean_array_get_size(v___x_3126_);
v___x_3134_ = lean_nat_dec_le(v___x_3132_, v___x_3133_);
if (v___x_3134_ == 0)
{
lean_object* v___x_3135_; uint8_t v_tag_3136_; 
lean_dec(v___x_3132_);
lean_dec(v___x_3130_);
lean_dec(v___x_3128_);
lean_dec_ref(v___x_3126_);
lean_dec(v_ctors_3124_);
lean_dec(v_numIndices_3123_);
lean_dec(v_numParams_3122_);
lean_dec_ref(v_toConstantVal_3121_);
lean_del_object(v___x_3119_);
lean_dec(v_us_3072_);
lean_dec(v_declName_3071_);
v___x_3135_ = lean_box(0);
v_tag_3136_ = 0;
struct lean_results_1 _res = {v___x_3135_, v_tag_3136_};
return _res;
}
else
{
lean_object* v___x_3137_; lean_object* v_params_3138_; lean_object* v_motive_3139_; lean_object* v_discrs_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v_discrInfos_3143_; lean_object* v_alts_3144_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v_lower_3173_; lean_object* v_upper_3174_; uint8_t v___x_3181_; 
v___x_3137_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_3122_);
lean_inc_ref_n(v___x_3126_, 3);
v_params_3138_ = l_Array_toSubarray___redArg(v___x_3126_, v___x_3137_, v_numParams_3122_);
v_motive_3139_ = lean_array_get(v___x_3073_, v___x_3126_, v_numParams_3122_);
lean_dec(v_numParams_3122_);
lean_inc(v___x_3130_);
v_discrs_3140_ = l_Array_toSubarray___redArg(v___x_3126_, v___x_3128_, v___x_3130_);
v___x_3141_ = lean_nat_add(v_numIndices_3123_, v___x_3127_);
lean_dec(v_numIndices_3123_);
v___x_3142_ = lean_box(0);
v_discrInfos_3143_ = lean_mk_array(v___x_3141_, v___x_3142_);
lean_inc(v___x_3132_);
v_alts_3144_ = l_Array_toSubarray___redArg(v___x_3126_, v___x_3130_, v___x_3132_);
v___x_3181_ = lean_nat_dec_le(v___x_3132_, v___x_3137_);
if (v___x_3181_ == 0)
{
v_lower_3173_ = v___x_3132_;
v_upper_3174_ = v___x_3133_;
goto v___jp_3172_;
}
else
{
lean_dec(v___x_3132_);
v_lower_3173_ = v___x_3137_;
v_upper_3174_ = v___x_3133_;
goto v___jp_3172_;
}
v___jp_3145_:
{
lean_object* v___x_3148_; size_t v_sz_3149_; size_t v___x_3150_; lean_object* v___y_3151_; uint8_t v___y_3152_; 
v___x_3148_ = lean_array_mk(v_ctors_3124_);
v_sz_3149_ = lean_array_size(v___x_3148_);
v___x_3150_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__3(v_sz_3149_, v___x_3150_, v___x_3148_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_);
v___y_3151_ = _res.v0;
v___y_3152_ = _res.v1;
}
if (v___y_3152_ == 0)
{
lean_object* v_start_3153_; lean_object* v_stop_3154_; lean_object* v_start_3155_; lean_object* v_stop_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3168_; 
v_start_3153_ = lean_ctor_get(v_params_3138_, 1);
v_stop_3154_ = lean_ctor_get(v_params_3138_, 2);
v_start_3155_ = lean_ctor_get(v_discrs_3140_, 1);
v_stop_3156_ = lean_ctor_get(v_discrs_3140_, 2);
v___x_3157_ = lean_nat_sub(v_stop_3154_, v_start_3153_);
v___x_3158_ = lean_nat_sub(v_stop_3156_, v_start_3155_);
v___x_3159_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__1, &l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__1_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__1);
v___x_3160_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3157_);
lean_ctor_set(v___x_3160_, 1, v___x_3158_);
lean_ctor_set(v___x_3160_, 2, v___y_3151_);
lean_ctor_set(v___x_3160_, 3, v___y_3147_);
lean_ctor_set(v___x_3160_, 4, v_discrInfos_3143_);
lean_ctor_set(v___x_3160_, 5, v___x_3159_);
v___x_3161_ = lean_array_mk(v_us_3072_);
v___x_3162_ = l_Subarray_copy___redArg(v_params_3138_);
v___x_3163_ = l_Subarray_copy___redArg(v_discrs_3140_);
v___x_3164_ = l_Subarray_copy___redArg(v_alts_3144_);
v___x_3165_ = l_Subarray_copy___redArg(v___y_3146_);
v___x_3166_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3166_, 0, v___x_3160_);
lean_ctor_set(v___x_3166_, 1, v_declName_3071_);
lean_ctor_set(v___x_3166_, 2, v___x_3161_);
lean_ctor_set(v___x_3166_, 3, v___x_3162_);
lean_ctor_set(v___x_3166_, 4, v_motive_3139_);
lean_ctor_set(v___x_3166_, 5, v___x_3163_);
lean_ctor_set(v___x_3166_, 6, v___x_3164_);
lean_ctor_set(v___x_3166_, 7, v___x_3165_);
if (v_isShared_3120_ == 0)
{
lean_ctor_set_tag(v___x_3119_, 1);
lean_ctor_set(v___x_3119_, 0, v___x_3166_);
v___x_3168_ = v___x_3119_;
goto v_reusejp_3167_;
}
else
{
lean_object* v_reuseFailAlloc_3170_; 
v_reuseFailAlloc_3170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3170_, 0, v___x_3166_);
v___x_3168_ = v_reuseFailAlloc_3170_;
goto v_reusejp_3167_;
}
v_reusejp_3167_:
{
uint8_t v_tag_3169_; 
v_tag_3169_ = 0;
struct lean_results_1 _res = {v___x_3168_, v_tag_3169_};
return _res;
}
}
else
{
uint8_t v_tag_3171_; 
lean_dec(v___y_3147_);
lean_dec_ref(v___y_3146_);
lean_dec_ref(v_alts_3144_);
lean_dec_ref(v_discrInfos_3143_);
lean_dec_ref(v_discrs_3140_);
lean_dec(v_motive_3139_);
lean_dec_ref(v_params_3138_);
lean_del_object(v___x_3119_);
lean_dec(v_us_3072_);
lean_dec(v_declName_3071_);
v_tag_3171_ = 1;
struct lean_results_1 _res = {v___y_3151_, v_tag_3171_};
return _res;
}
}
v___jp_3172_:
{
lean_object* v_levelParams_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; uint8_t v___x_3179_; 
v_levelParams_3175_ = lean_ctor_get(v_toConstantVal_3121_, 1);
lean_inc(v_levelParams_3175_);
lean_dec_ref(v_toConstantVal_3121_);
v___x_3176_ = l_Array_toSubarray___redArg(v___x_3126_, v_lower_3173_, v_upper_3174_);
v___x_3177_ = l_List_lengthTR___redArg(v_levelParams_3175_);
lean_dec(v_levelParams_3175_);
v___x_3178_ = l_List_lengthTR___redArg(v_us_3072_);
v___x_3179_ = lean_nat_dec_eq(v___x_3177_, v___x_3178_);
lean_dec(v___x_3178_);
lean_dec(v___x_3177_);
if (v___x_3179_ == 0)
{
lean_object* v___x_3180_; 
v___x_3180_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___closed__2));
v___y_3146_ = v___x_3176_;
v___y_3147_ = v___x_3180_;
goto v___jp_3145_;
}
else
{
v___y_3146_ = v___x_3176_;
v___y_3147_ = v___x_3142_;
goto v___jp_3145_;
}
}
}
}
}
else
{
lean_object* v___x_3183_; uint8_t v_tag_3184_; 
lean_dec(v___y_3115_);
lean_dec(v_us_3072_);
lean_dec(v_declName_3071_);
v___x_3183_ = lean_box(0);
v_tag_3184_ = 0;
struct lean_results_1 _res = {v___x_3183_, v_tag_3184_};
return _res;
}
}
else
{
uint8_t v_tag_3185_; 
lean_dec(v_us_3072_);
lean_dec(v_declName_3071_);
v_tag_3185_ = 1;
struct lean_results_1 _res = {v___y_3115_, v_tag_3185_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3070_);
goto v___jp_3064_;
}
}
v___jp_3064_:
{
lean_object* v___x_3065_; uint8_t v_tag_3066_; 
v___x_3065_ = lean_box(0);
v_tag_3066_ = 0;
struct lean_results_1 _res = {v___x_3065_, v_tag_3066_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0___boxed(lean_object* v_e_3186_, lean_object* v_alsoCasesOn_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_){
_start:
{
uint8_t v_alsoCasesOn_boxed_3196_; lean_object* v_res_3197_; 
v_alsoCasesOn_boxed_3196_ = lean_unbox(v_alsoCasesOn_3187_);
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0(v_e_3186_, v_alsoCasesOn_boxed_3196_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_);
v_res_3197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3197_, 0, _res.v0);
}
lean_dec(v___y_3194_);
lean_dec_ref(v___y_3193_);
lean_dec(v___y_3192_);
lean_dec_ref(v___y_3191_);
lean_dec(v___y_3190_);
lean_dec_ref(v___y_3189_);
lean_dec(v___y_3188_);
lean_dec_ref(v_e_3186_);
return v_res_3197_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__2(void){
_start:
{
lean_object* v___x_3201_; lean_object* v___x_3202_; 
v___x_3201_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__1));
v___x_3202_ = l_Lean_stringToMessageData(v___x_3201_);
return v___x_3202_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__3(void){
_start:
{
lean_object* v___x_3203_; lean_object* v___x_3204_; 
v___x_3203_ = lean_unsigned_to_nat(1u);
v___x_3204_ = l_Lean_Expr_bvar___override(v___x_3203_);
return v___x_3204_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__6(void){
_start:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; 
v___x_3207_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__5));
v___x_3208_ = lean_unsigned_to_nat(2u);
v___x_3209_ = lean_unsigned_to_nat(182u);
v___x_3210_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__4));
v___x_3211_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__2));
v___x_3212_ = l_mkPanicMessageWithDecl(v___x_3211_, v___x_3210_, v___x_3209_, v___x_3208_, v___x_3207_);
return v___x_3212_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg(lean_object* v_e_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_){
_start:
{
lean_object* v_e_3222_; uint8_t v___x_3223_; lean_object* v___y_3224_; uint8_t v___y_3225_; 
v_e_3222_ = l_Lean_Expr_headBeta(v_e_3213_);
v___x_3223_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0(v_e_3222_, v___x_3223_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
v___y_3224_ = _res.v0;
v___y_3225_ = _res.v1;
}
lean_dec_ref(v_e_3222_);
if (v___y_3225_ == 0)
{
if (lean_obj_tag(v___y_3224_) == 1)
{
lean_object* v_val_3226_; lean_object* v___x_3228_; uint8_t v_isShared_3229_; uint8_t v_isSharedCheck_3396_; 
v_val_3226_ = lean_ctor_get(v___y_3224_, 0);
v_isSharedCheck_3396_ = !lean_is_exclusive(v___y_3224_);
if (v_isSharedCheck_3396_ == 0)
{
v___x_3228_ = v___y_3224_;
v_isShared_3229_ = v_isSharedCheck_3396_;
goto v_resetjp_3227_;
}
else
{
lean_inc(v_val_3226_);
lean_dec(v___y_3224_);
v___x_3228_ = lean_box(0);
v_isShared_3229_ = v_isSharedCheck_3396_;
goto v_resetjp_3227_;
}
v_resetjp_3227_:
{
lean_object* v_toMatcherInfo_3230_; lean_object* v_matcherName_3231_; lean_object* v_params_3232_; lean_object* v_motive_3233_; lean_object* v_discrs_3234_; lean_object* v_alts_3235_; lean_object* v_remaining_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; uint8_t v___x_3239_; 
v_toMatcherInfo_3230_ = lean_ctor_get(v_val_3226_, 0);
lean_inc_ref(v_toMatcherInfo_3230_);
v_matcherName_3231_ = lean_ctor_get(v_val_3226_, 1);
lean_inc(v_matcherName_3231_);
v_params_3232_ = lean_ctor_get(v_val_3226_, 3);
lean_inc_ref(v_params_3232_);
v_motive_3233_ = lean_ctor_get(v_val_3226_, 4);
lean_inc_ref(v_motive_3233_);
v_discrs_3234_ = lean_ctor_get(v_val_3226_, 5);
lean_inc_ref(v_discrs_3234_);
v_alts_3235_ = lean_ctor_get(v_val_3226_, 6);
lean_inc_ref(v_alts_3235_);
v_remaining_3236_ = lean_ctor_get(v_val_3226_, 7);
lean_inc_ref(v_remaining_3236_);
v___x_3237_ = lean_unsigned_to_nat(0u);
v___x_3238_ = lean_array_get_size(v_remaining_3236_);
v___x_3239_ = lean_nat_dec_lt(v___x_3237_, v___x_3238_);
if (v___x_3239_ == 0)
{
lean_object* v___x_3240_; uint8_t v_tag_3241_; 
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v___x_3240_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3241_ = 0;
struct lean_results_1 _res = {v___x_3240_, v_tag_3241_};
return _res;
}
else
{
lean_object* v___x_3242_; uint8_t v___x_3243_; 
v___x_3242_ = lean_array_fget_borrowed(v_remaining_3236_, v___x_3237_);
v___x_3243_ = l_Lean_Expr_isLambda(v___x_3242_);
if (v___x_3243_ == 0)
{
lean_object* v___x_3244_; uint8_t v_tag_3245_; 
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v___x_3244_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3245_ = 0;
struct lean_results_1 _res = {v___x_3244_, v_tag_3245_};
return _res;
}
else
{
lean_object* v___x_3246_; uint8_t v___x_3247_; 
v___x_3246_ = l_Lean_Expr_bindingBody_x21(v___x_3242_);
v___x_3247_ = l_Lean_Expr_isLambda(v___x_3246_);
if (v___x_3247_ == 0)
{
lean_object* v___x_3248_; uint8_t v_tag_3249_; 
lean_dec_ref(v___x_3246_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v___x_3248_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3249_ = 0;
struct lean_results_1 _res = {v___x_3248_, v_tag_3249_};
return _res;
}
else
{
lean_object* v___x_3250_; uint8_t v___x_3251_; 
v___x_3250_ = l_Lean_Expr_bindingBody_x21(v___x_3246_);
lean_dec_ref(v___x_3246_);
v___x_3251_ = l_Lean_Expr_isApp(v___x_3250_);
if (v___x_3251_ == 0)
{
lean_object* v___x_3252_; uint8_t v_tag_3253_; 
lean_dec_ref(v___x_3250_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v___x_3252_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3253_ = 0;
struct lean_results_1 _res = {v___x_3252_, v_tag_3253_};
return _res;
}
else
{
uint8_t v___x_3254_; 
v___x_3254_ = lean_expr_has_loose_bvar(v___x_3250_, v___x_3237_);
if (v___x_3254_ == 0)
{
lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___y_3258_; lean_object* v___x_3303_; uint8_t v___x_3304_; 
v___x_3255_ = l_Lean_Expr_appArg_x21(v___x_3250_);
v___x_3256_ = lean_unsigned_to_nat(1u);
v___x_3303_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__3);
v___x_3304_ = lean_expr_eqv(v___x_3255_, v___x_3303_);
lean_dec_ref(v___x_3255_);
if (v___x_3304_ == 0)
{
lean_object* v___x_3305_; uint8_t v_tag_3306_; 
lean_dec_ref(v___x_3250_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v___x_3305_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3306_ = 0;
struct lean_results_1 _res = {v___x_3305_, v_tag_3306_};
return _res;
}
else
{
lean_object* v___x_3307_; uint8_t v___x_3308_; 
v___x_3307_ = l_Lean_Expr_appFn_x21(v___x_3250_);
lean_dec_ref(v___x_3250_);
v___x_3308_ = lean_expr_has_loose_bvar(v___x_3307_, v___x_3256_);
if (v___x_3308_ == 0)
{
lean_object* v___x_3309_; 
lean_inc_ref(v___x_3307_);
v___x_3309_ = lean_infer_type(v___x_3307_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
if (lean_ptr_tag(v___x_3309_) == 0)
{
lean_object* v_a_3310_; lean_object* v___x_3311_; uint8_t v_transparency_3312_; uint8_t v___x_3313_; lean_object* v___y_3315_; uint8_t v___x_3374_; 
v_a_3310_ = lean_ctor_get(v___x_3309_, 0);
lean_inc(v_a_3310_);
lean_dec_ref_known(v___x_3309_, 1);
v___x_3311_ = l_Lean_Meta_Context_config(v_a_3217_);
v_transparency_3312_ = lean_ctor_get_uint8(v___x_3311_, 9);
v___x_3313_ = 0;
v___x_3374_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3312_, v___x_3313_);
if (v___x_3374_ == 0)
{
lean_object* v_keyedConfig_3375_; uint8_t v_trackZetaDelta_3376_; lean_object* v_zetaDeltaSet_3377_; lean_object* v_lctx_3378_; lean_object* v_localInstances_3379_; lean_object* v_defEqCtx_x3f_3380_; lean_object* v_synthPendingDepth_3381_; lean_object* v_customCanUnfoldPredicate_x3f_3382_; uint8_t v_univApprox_3383_; uint8_t v_inTypeClassResolution_3384_; uint8_t v_cacheInferType_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; 
v_keyedConfig_3375_ = lean_ctor_get(v_a_3217_, 0);
v_trackZetaDelta_3376_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*7);
v_zetaDeltaSet_3377_ = lean_ctor_get(v_a_3217_, 1);
v_lctx_3378_ = lean_ctor_get(v_a_3217_, 2);
v_localInstances_3379_ = lean_ctor_get(v_a_3217_, 3);
v_defEqCtx_x3f_3380_ = lean_ctor_get(v_a_3217_, 4);
v_synthPendingDepth_3381_ = lean_ctor_get(v_a_3217_, 5);
v_customCanUnfoldPredicate_x3f_3382_ = lean_ctor_get(v_a_3217_, 6);
v_univApprox_3383_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3384_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*7 + 2);
v_cacheInferType_3385_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3375_);
v___x_3386_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3313_, v_keyedConfig_3375_);
lean_inc(v_customCanUnfoldPredicate_x3f_3382_);
lean_inc(v_synthPendingDepth_3381_);
lean_inc(v_defEqCtx_x3f_3380_);
lean_inc_ref(v_localInstances_3379_);
lean_inc_ref(v_lctx_3378_);
lean_inc(v_zetaDeltaSet_3377_);
v___x_3387_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3387_, 0, v___x_3386_);
lean_ctor_set(v___x_3387_, 1, v_zetaDeltaSet_3377_);
lean_ctor_set(v___x_3387_, 2, v_lctx_3378_);
lean_ctor_set(v___x_3387_, 3, v_localInstances_3379_);
lean_ctor_set(v___x_3387_, 4, v_defEqCtx_x3f_3380_);
lean_ctor_set(v___x_3387_, 5, v_synthPendingDepth_3381_);
lean_ctor_set(v___x_3387_, 6, v_customCanUnfoldPredicate_x3f_3382_);
lean_ctor_set_uint8(v___x_3387_, sizeof(void*)*7, v_trackZetaDelta_3376_);
lean_ctor_set_uint8(v___x_3387_, sizeof(void*)*7 + 1, v_univApprox_3383_);
lean_ctor_set_uint8(v___x_3387_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3384_);
lean_ctor_set_uint8(v___x_3387_, sizeof(void*)*7 + 3, v_cacheInferType_3385_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_3310_, v___x_3387_, v_a_3218_, v_a_3219_, v_a_3220_);
v___x_3388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3388_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3387_, 7);
v___y_3315_ = v___x_3388_;
goto v___jp_3314_;
}
else
{
lean_object* v___x_3389_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_3310_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
v___x_3389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3389_, 0, _res.v0);
}
v___y_3315_ = v___x_3389_;
goto v___jp_3314_;
}
v___jp_3314_:
{
if (lean_ptr_tag(v___y_3315_) == 0)
{
lean_object* v_a_3316_; uint8_t v___x_3317_; 
v_a_3316_ = lean_ctor_get(v___y_3315_, 0);
lean_inc(v_a_3316_);
lean_dec_ref_known(v___y_3315_, 1);
v___x_3317_ = l_Lean_Expr_isForall(v_a_3316_);
if (v___x_3317_ == 0)
{
lean_object* v___x_3318_; 
lean_dec(v_a_3316_);
lean_dec_ref(v___x_3311_);
lean_dec_ref(v___x_3307_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v___x_3318_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__6, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__6);
return l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__2(v___x_3318_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
}
else
{
lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; uint8_t v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___f_3328_; lean_object* v___x_3329_; lean_object* v___y_3330_; uint8_t v___y_3331_; 
v___x_3321_ = l_Lean_Expr_bindingDomain_x21(v_a_3316_);
v___x_3322_ = l_Lean_Expr_bindingName_x21(v_a_3316_);
v___x_3323_ = l_Lean_Expr_bindingBody_x21(v_a_3316_);
lean_dec(v_a_3316_);
v___x_3324_ = 0;
v___x_3325_ = lean_box(v___x_3324_);
v___x_3326_ = lean_box(v___x_3308_);
v___x_3327_ = lean_box(v___x_3223_);
v___f_3328_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___lam__0___boxed), 13, 3);
lean_closure_set(v___f_3328_, 0, v___x_3325_);
lean_closure_set(v___f_3328_, 1, v___x_3326_);
lean_closure_set(v___f_3328_, 2, v___x_3327_);
lean_inc_ref(v___x_3321_);
v___x_3329_ = l_Lean_Expr_lam___override(v___x_3322_, v___x_3321_, v___x_3323_, v___x_3324_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_isForallMotive(v_val_3226_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
v___y_3330_ = _res.v0;
v___y_3331_ = _res.v1;
}
if (v___y_3331_ == 0)
{
if (lean_obj_tag(v___y_3330_) == 1)
{
lean_object* v_val_3332_; lean_object* v___y_3333_; uint8_t v___y_3334_; 
v_val_3332_ = lean_ctor_get(v___y_3330_, 0);
lean_inc(v_val_3332_);
lean_dec_ref_known(v___y_3330_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__3___redArg(v_motive_3233_, v___f_3328_, v___x_3308_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
v___y_3333_ = _res.v0;
v___y_3334_ = _res.v1;
}
if (v___y_3334_ == 0)
{
lean_object* v___y_3335_; uint8_t v___y_3336_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher(v_matcherName_3231_, v_toMatcherInfo_3230_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
v___y_3335_ = _res.v0;
v___y_3336_ = _res.v1;
}
if (v___y_3336_ == 0)
{
uint8_t v_transparency_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; size_t v_sz_3348_; size_t v___x_3349_; lean_object* v___x_3350_; uint8_t v___x_3351_; 
v_transparency_3337_ = lean_ctor_get_uint8(v___x_3311_, 9);
lean_dec_ref(v___x_3311_);
v___x_3338_ = lean_unsigned_to_nat(5u);
v___x_3339_ = lean_mk_empty_array_with_capacity(v___x_3338_);
v___x_3340_ = lean_array_push(v___x_3339_, v_val_3332_);
v___x_3341_ = lean_array_push(v___x_3340_, v___x_3321_);
v___x_3342_ = lean_array_push(v___x_3341_, v___x_3329_);
v___x_3343_ = lean_array_push(v___x_3342_, v___x_3307_);
v___x_3344_ = lean_array_push(v___x_3343_, v___y_3333_);
v___x_3345_ = l_Array_append___redArg(v_params_3232_, v___x_3344_);
lean_dec_ref(v___x_3344_);
v___x_3346_ = l_Array_append___redArg(v___x_3345_, v_discrs_3234_);
lean_dec_ref(v_discrs_3234_);
v___x_3347_ = l_Array_append___redArg(v___x_3346_, v_alts_3235_);
lean_dec_ref(v_alts_3235_);
v_sz_3348_ = lean_array_size(v___x_3347_);
v___x_3349_ = ((size_t)0ULL);
v___x_3350_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__4(v_sz_3348_, v___x_3349_, v___x_3347_);
v___x_3351_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3337_, v___x_3313_);
if (v___x_3351_ == 0)
{
lean_object* v_keyedConfig_3352_; uint8_t v_trackZetaDelta_3353_; lean_object* v_zetaDeltaSet_3354_; lean_object* v_lctx_3355_; lean_object* v_localInstances_3356_; lean_object* v_defEqCtx_x3f_3357_; lean_object* v_synthPendingDepth_3358_; lean_object* v_customCanUnfoldPredicate_x3f_3359_; uint8_t v_univApprox_3360_; uint8_t v_inTypeClassResolution_3361_; uint8_t v_cacheInferType_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v_keyedConfig_3352_ = lean_ctor_get(v_a_3217_, 0);
v_trackZetaDelta_3353_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*7);
v_zetaDeltaSet_3354_ = lean_ctor_get(v_a_3217_, 1);
v_lctx_3355_ = lean_ctor_get(v_a_3217_, 2);
v_localInstances_3356_ = lean_ctor_get(v_a_3217_, 3);
v_defEqCtx_x3f_3357_ = lean_ctor_get(v_a_3217_, 4);
v_synthPendingDepth_3358_ = lean_ctor_get(v_a_3217_, 5);
v_customCanUnfoldPredicate_x3f_3359_ = lean_ctor_get(v_a_3217_, 6);
v_univApprox_3360_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3361_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*7 + 2);
v_cacheInferType_3362_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3352_);
v___x_3363_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3313_, v_keyedConfig_3352_);
lean_inc(v_customCanUnfoldPredicate_x3f_3359_);
lean_inc(v_synthPendingDepth_3358_);
lean_inc(v_defEqCtx_x3f_3357_);
lean_inc_ref(v_localInstances_3356_);
lean_inc_ref(v_lctx_3355_);
lean_inc(v_zetaDeltaSet_3354_);
v___x_3364_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3364_, 0, v___x_3363_);
lean_ctor_set(v___x_3364_, 1, v_zetaDeltaSet_3354_);
lean_ctor_set(v___x_3364_, 2, v_lctx_3355_);
lean_ctor_set(v___x_3364_, 3, v_localInstances_3356_);
lean_ctor_set(v___x_3364_, 4, v_defEqCtx_x3f_3357_);
lean_ctor_set(v___x_3364_, 5, v_synthPendingDepth_3358_);
lean_ctor_set(v___x_3364_, 6, v_customCanUnfoldPredicate_x3f_3359_);
lean_ctor_set_uint8(v___x_3364_, sizeof(void*)*7, v_trackZetaDelta_3353_);
lean_ctor_set_uint8(v___x_3364_, sizeof(void*)*7 + 1, v_univApprox_3360_);
lean_ctor_set_uint8(v___x_3364_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3361_);
lean_ctor_set_uint8(v___x_3364_, sizeof(void*)*7 + 3, v_cacheInferType_3362_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___y_3335_, v___x_3350_, v___x_3364_, v_a_3218_, v_a_3219_, v_a_3220_);
v___x_3365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3365_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3364_, 7);
v___y_3258_ = v___x_3365_;
goto v___jp_3257_;
}
else
{
lean_object* v___x_3366_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___y_3335_, v___x_3350_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
v___x_3366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3366_, 0, _res.v0);
}
v___y_3258_ = v___x_3366_;
goto v___jp_3257_;
}
}
else
{
uint8_t v_tag_3367_; 
lean_dec(v___y_3333_);
lean_dec(v_val_3332_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v___x_3321_);
lean_dec_ref(v___x_3311_);
lean_dec_ref(v___x_3307_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_params_3232_);
lean_del_object(v___x_3228_);
v_tag_3367_ = 1;
struct lean_results_1 _res = {v___y_3335_, v_tag_3367_};
return _res;
}
}
else
{
uint8_t v_tag_3368_; 
lean_dec(v_val_3332_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v___x_3321_);
lean_dec_ref(v___x_3311_);
lean_dec_ref(v___x_3307_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
v_tag_3368_ = 1;
struct lean_results_1 _res = {v___y_3333_, v_tag_3368_};
return _res;
}
}
else
{
lean_object* v___x_3369_; uint8_t v_tag_3370_; 
lean_dec(v___y_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v___f_3328_);
lean_dec_ref(v___x_3321_);
lean_dec_ref(v___x_3311_);
lean_dec_ref(v___x_3307_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
v___x_3369_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3370_ = 0;
struct lean_results_1 _res = {v___x_3369_, v_tag_3370_};
return _res;
}
}
else
{
uint8_t v_tag_3371_; 
lean_dec_ref(v___x_3329_);
lean_dec_ref(v___f_3328_);
lean_dec_ref(v___x_3321_);
lean_dec_ref(v___x_3311_);
lean_dec_ref(v___x_3307_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
v_tag_3371_ = 1;
struct lean_results_1 _res = {v___y_3330_, v_tag_3371_};
return _res;
}
}
}
else
{
lean_object* v_a_3372_; uint8_t v_tag_3373_; 
lean_dec_ref(v___x_3311_);
lean_dec_ref(v___x_3307_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v_a_3372_ = lean_ctor_get(v___y_3315_, 0);
lean_inc(v_a_3372_);
lean_dec_ref_known(v___y_3315_, 1);
v_tag_3373_ = 1;
struct lean_results_1 _res = {v_a_3372_, v_tag_3373_};
return _res;
}
}
}
else
{
lean_object* v_a_3390_; uint8_t v_tag_3391_; 
lean_dec_ref(v___x_3307_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v_a_3390_ = lean_ctor_get(v___x_3309_, 0);
lean_inc(v_a_3390_);
lean_dec_ref_known(v___x_3309_, 1);
v_tag_3391_ = 1;
struct lean_results_1 _res = {v_a_3390_, v_tag_3391_};
return _res;
}
}
else
{
lean_object* v___x_3392_; uint8_t v_tag_3393_; 
lean_dec_ref(v___x_3307_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v___x_3392_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3393_ = 0;
struct lean_results_1 _res = {v___x_3392_, v_tag_3393_};
return _res;
}
}
v___jp_3257_:
{
if (lean_ptr_tag(v___y_3258_) == 0)
{
lean_object* v_a_3259_; lean_object* v___x_3261_; uint8_t v_isShared_3262_; uint8_t v_isSharedCheck_3300_; 
v_a_3259_ = lean_ctor_get(v___y_3258_, 0);
v_isSharedCheck_3300_ = !lean_is_exclusive(v___y_3258_);
if (v_isSharedCheck_3300_ == 0)
{
v___x_3261_ = v___y_3258_;
v_isShared_3262_ = v_isSharedCheck_3300_;
goto v_resetjp_3260_;
}
else
{
lean_inc(v_a_3259_);
lean_dec(v___y_3258_);
v___x_3261_ = lean_box(0);
v_isShared_3262_ = v_isSharedCheck_3300_;
goto v_resetjp_3260_;
}
v_resetjp_3260_:
{
lean_object* v___x_3263_; 
lean_inc(v_a_3259_);
v___x_3263_ = lean_infer_type(v_a_3259_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
if (lean_ptr_tag(v___x_3263_) == 0)
{
lean_object* v_a_3264_; lean_object* v___x_3266_; uint8_t v_isShared_3267_; uint8_t v_isSharedCheck_3297_; 
v_a_3264_ = lean_ctor_get(v___x_3263_, 0);
v_isSharedCheck_3297_ = !lean_is_exclusive(v___x_3263_);
if (v_isSharedCheck_3297_ == 0)
{
v___x_3266_ = v___x_3263_;
v_isShared_3267_ = v_isSharedCheck_3297_;
goto v_resetjp_3265_;
}
else
{
lean_inc(v_a_3264_);
lean_dec(v___x_3263_);
v___x_3266_ = lean_box(0);
v_isShared_3267_ = v_isSharedCheck_3297_;
goto v_resetjp_3265_;
}
v_resetjp_3265_:
{
lean_object* v___x_3268_; lean_object* v___x_3269_; uint8_t v___x_3270_; 
v___x_3268_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq___lam__2___closed__1));
v___x_3269_ = lean_unsigned_to_nat(3u);
v___x_3270_ = l_Lean_Expr_isAppOfArity(v_a_3264_, v___x_3268_, v___x_3269_);
if (v___x_3270_ == 0)
{
lean_object* v___x_3271_; 
lean_del_object(v___x_3266_);
lean_dec(v_a_3264_);
lean_del_object(v___x_3261_);
lean_dec_ref(v_remaining_3236_);
lean_del_object(v___x_3228_);
v___x_3271_ = lean_infer_type(v_a_3259_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
if (lean_ptr_tag(v___x_3271_) == 0)
{
lean_object* v_a_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; 
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_a_3272_);
lean_dec_ref_known(v___x_3271_, 1);
v___x_3273_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__2, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__2);
v___x_3274_ = l_Lean_indentExpr(v_a_3272_);
v___x_3275_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3275_, 0, v___x_3273_);
lean_ctor_set(v___x_3275_, 1, v___x_3274_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___redArg(v___x_3275_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
}
else
{
lean_object* v_a_3278_; uint8_t v_tag_3279_; 
v_a_3278_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_a_3278_);
lean_dec_ref_known(v___x_3271_, 1);
v_tag_3279_ = 1;
struct lean_results_1 _res = {v_a_3278_, v_tag_3279_};
return _res;
}
}
else
{
lean_object* v___x_3280_; lean_object* v___x_3282_; 
v___x_3280_ = l_Lean_Expr_appArg_x21(v_a_3264_);
lean_dec(v_a_3264_);
if (v_isShared_3229_ == 0)
{
lean_ctor_set(v___x_3228_, 0, v_a_3259_);
v___x_3282_ = v___x_3228_;
goto v_reusejp_3281_;
}
else
{
lean_object* v_reuseFailAlloc_3296_; 
v_reuseFailAlloc_3296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3296_, 0, v_a_3259_);
v___x_3282_ = v_reuseFailAlloc_3296_;
goto v_reusejp_3281_;
}
v_reusejp_3281_:
{
lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___y_3286_; uint8_t v___y_3287_; 
v___x_3283_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3283_, 0, v___x_3280_);
lean_ctor_set(v___x_3283_, 1, v___x_3282_);
lean_ctor_set_uint8(v___x_3283_, sizeof(void*)*2, v___x_3223_);
v___x_3284_ = l_Array_toSubarray___redArg(v_remaining_3236_, v___x_3256_, v___x_3238_);
v___x_3285_ = l_Subarray_copy___redArg(v___x_3284_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_addExtraArgs(v___x_3283_, v___x_3285_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_);
v___y_3286_ = _res.v0;
v___y_3287_ = _res.v1;
}
lean_dec_ref(v___x_3285_);
if (v___y_3287_ == 0)
{
lean_object* v___x_3289_; 
if (v_isShared_3267_ == 0)
{
lean_ctor_set_tag(v___x_3266_, 1);
lean_ctor_set(v___x_3266_, 0, v___y_3286_);
v___x_3289_ = v___x_3266_;
goto v_reusejp_3288_;
}
else
{
lean_object* v_reuseFailAlloc_3294_; 
v_reuseFailAlloc_3294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3294_, 0, v___y_3286_);
v___x_3289_ = v_reuseFailAlloc_3294_;
goto v_reusejp_3288_;
}
v_reusejp_3288_:
{
lean_object* v___x_3291_; 
if (v_isShared_3262_ == 0)
{
lean_ctor_set_tag(v___x_3261_, 2);
lean_ctor_set(v___x_3261_, 0, v___x_3289_);
v___x_3291_ = v___x_3261_;
goto v_reusejp_3290_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v___x_3289_);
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
}
else
{
uint8_t v_tag_3295_; 
lean_del_object(v___x_3266_);
lean_del_object(v___x_3261_);
v_tag_3295_ = 1;
struct lean_results_1 _res = {v___y_3286_, v_tag_3295_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_3298_; uint8_t v_tag_3299_; 
lean_del_object(v___x_3261_);
lean_dec(v_a_3259_);
lean_dec_ref(v_remaining_3236_);
lean_del_object(v___x_3228_);
v_a_3298_ = lean_ctor_get(v___x_3263_, 0);
lean_inc(v_a_3298_);
lean_dec_ref_known(v___x_3263_, 1);
v_tag_3299_ = 1;
struct lean_results_1 _res = {v_a_3298_, v_tag_3299_};
return _res;
}
}
}
else
{
lean_object* v_a_3301_; uint8_t v_tag_3302_; 
lean_dec_ref(v_remaining_3236_);
lean_del_object(v___x_3228_);
v_a_3301_ = lean_ctor_get(v___y_3258_, 0);
lean_inc(v_a_3301_);
lean_dec_ref_known(v___y_3258_, 1);
v_tag_3302_ = 1;
struct lean_results_1 _res = {v_a_3301_, v_tag_3302_};
return _res;
}
}
}
else
{
lean_object* v___x_3394_; uint8_t v_tag_3395_; 
lean_dec_ref(v___x_3250_);
lean_dec_ref(v_remaining_3236_);
lean_dec_ref(v_alts_3235_);
lean_dec_ref(v_discrs_3234_);
lean_dec_ref(v_motive_3233_);
lean_dec_ref(v_params_3232_);
lean_dec(v_matcherName_3231_);
lean_dec_ref(v_toMatcherInfo_3230_);
lean_del_object(v___x_3228_);
lean_dec(v_val_3226_);
v___x_3394_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3395_ = 0;
struct lean_results_1 _res = {v___x_3394_, v_tag_3395_};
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
lean_object* v___x_3397_; uint8_t v_tag_3398_; 
lean_dec(v___y_3224_);
v___x_3397_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___closed__0));
v_tag_3398_ = 0;
struct lean_results_1 _res = {v___x_3397_, v_tag_3398_};
return _res;
}
}
else
{
uint8_t v_tag_3399_; 
v_tag_3399_ = 1;
struct lean_results_1 _res = {v___y_3224_, v_tag_3399_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___boxed(lean_object* v_e_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_, lean_object* v_a_3408_){
_start:
{
lean_object* v_res_3409_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg(v_e_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_, v_a_3407_);
v_res_3409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3409_, 0, _res.v0);
}
lean_dec(v_a_3407_);
lean_dec_ref(v_a_3406_);
lean_dec(v_a_3405_);
lean_dec_ref(v_a_3404_);
lean_dec(v_a_3403_);
lean_dec_ref(v_a_3402_);
lean_dec(v_a_3401_);
lean_dec_ref(v_e_3400_);
return v_res_3409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2(lean_object* v_declName_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___redArg(v_declName_3410_, v___y_3417_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2___boxed(lean_object* v_declName_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_){
_start:
{
lean_object* v_res_3430_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__2(v_declName_3421_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_);
v_res_3430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3430_, 0, _res.v0);
}
lean_dec(v___y_3428_);
lean_dec_ref(v___y_3427_);
lean_dec(v___y_3426_);
lean_dec_ref(v___y_3425_);
lean_dec(v___y_3424_);
lean_dec_ref(v___y_3423_);
lean_dec(v___y_3422_);
return v_res_3430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1(lean_object* v_00_u03b1_3431_, lean_object* v_msg_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___redArg(v_msg_3432_, v___y_3436_, v___y_3437_, v___y_3438_, v___y_3439_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1___boxed(lean_object* v_00_u03b1_3443_, lean_object* v_msg_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_){
_start:
{
lean_object* v_res_3453_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__1(v_00_u03b1_3443_, v_msg_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_);
v_res_3453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3453_, 0, _res.v0);
}
lean_dec(v___y_3451_);
lean_dec_ref(v___y_3450_);
lean_dec(v___y_3449_);
lean_dec_ref(v___y_3448_);
lean_dec(v___y_3447_);
lean_dec_ref(v___y_3446_);
lean_dec(v___y_3445_);
return v_res_3453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_3454_, lean_object* v_constName_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___redArg(v_constName_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_3466_, lean_object* v_constName_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_){
_start:
{
lean_object* v_res_3476_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3(v_00_u03b1_3466_, v_constName_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_);
v_res_3476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3476_, 0, _res.v0);
}
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
lean_dec(v___y_3472_);
lean_dec_ref(v___y_3471_);
lean_dec(v___y_3470_);
lean_dec_ref(v___y_3469_);
lean_dec(v___y_3468_);
return v_res_3476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8(lean_object* v_00_u03b1_3477_, lean_object* v_ref_3478_, lean_object* v_constName_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___redArg(v_ref_3478_, v_constName_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8___boxed(lean_object* v_00_u03b1_3490_, lean_object* v_ref_3491_, lean_object* v_constName_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_){
_start:
{
lean_object* v_res_3501_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8(v_00_u03b1_3490_, v_ref_3491_, v_constName_3492_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_);
v_res_3501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3501_, 0, _res.v0);
}
lean_dec(v___y_3499_);
lean_dec_ref(v___y_3498_);
lean_dec(v___y_3497_);
lean_dec_ref(v___y_3496_);
lean_dec(v___y_3495_);
lean_dec_ref(v___y_3494_);
lean_dec(v___y_3493_);
lean_dec(v_ref_3491_);
return v_res_3501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10(lean_object* v_00_u03b1_3502_, lean_object* v_ref_3503_, lean_object* v_msg_3504_, lean_object* v_declHint_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___redArg(v_ref_3503_, v_msg_3504_, v_declHint_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10___boxed(lean_object* v_00_u03b1_3516_, lean_object* v_ref_3517_, lean_object* v_msg_3518_, lean_object* v_declHint_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_){
_start:
{
lean_object* v_res_3528_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10(v_00_u03b1_3516_, v_ref_3517_, v_msg_3518_, v_declHint_3519_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_, v___y_3526_);
v_res_3528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3528_, 0, _res.v0);
}
lean_dec(v___y_3526_);
lean_dec_ref(v___y_3525_);
lean_dec(v___y_3524_);
lean_dec_ref(v___y_3523_);
lean_dec(v___y_3522_);
lean_dec_ref(v___y_3521_);
lean_dec(v___y_3520_);
lean_dec(v_ref_3517_);
return v_res_3528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12(lean_object* v_msg_3529_, lean_object* v_declHint_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___redArg(v_msg_3529_, v_declHint_3530_, v___y_3537_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12___boxed(lean_object* v_msg_3541_, lean_object* v_declHint_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_){
_start:
{
lean_object* v_res_3551_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__11_spec__12(v_msg_3541_, v_declHint_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, v___y_3549_);
v_res_3551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3551_, 0, _res.v0);
}
lean_dec(v___y_3549_);
lean_dec_ref(v___y_3548_);
lean_dec(v___y_3547_);
lean_dec_ref(v___y_3546_);
lean_dec(v___y_3545_);
lean_dec_ref(v___y_3544_);
lean_dec(v___y_3543_);
return v_res_3551_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12(lean_object* v_00_u03b1_3552_, lean_object* v_ref_3553_, lean_object* v_msg_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___redArg(v_ref_3553_, v_msg_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12___boxed(lean_object* v_00_u03b1_3565_, lean_object* v_ref_3566_, lean_object* v_msg_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_){
_start:
{
lean_object* v_res_3576_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_spec__0_spec__0_spec__3_spec__8_spec__10_spec__12(v_00_u03b1_3565_, v_ref_3566_, v_msg_3567_, v___y_3568_, v___y_3569_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_, v___y_3574_);
v_res_3576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3576_, 0, _res.v0);
}
lean_dec(v___y_3574_);
lean_dec_ref(v___y_3573_);
lean_dec(v___y_3572_);
lean_dec_ref(v___y_3571_);
lean_dec(v___y_3570_);
lean_dec_ref(v___y_3569_);
lean_dec(v___y_3568_);
lean_dec(v_ref_3566_);
return v_res_3576_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_(){
_start:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; 
v___x_3622_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__17_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_));
v___x_3623_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_));
v___x_3624_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_3622_, v___x_3623_, v___x_3624_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10____boxed(lean_object* v_a_3627_){
_start:
{
lean_object* v_res_3628_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_();
v_res_3628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3628_, 0, _res.v0);
}
return v_res_3628_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__0(void){
_start:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; 
v___x_3629_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0);
v___x_3630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3630_, 0, v___x_3629_);
return v___x_3630_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; 
v___x_3631_ = lean_unsigned_to_nat(32u);
v___x_3632_ = lean_mk_empty_array_with_capacity(v___x_3631_);
v___x_3633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3633_, 0, v___x_3632_);
return v___x_3633_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3635_; lean_object* v___x_3636_; 
v___x_3635_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__2));
v___x_3636_ = l_Lean_stringToMessageData(v___x_3635_);
return v___x_3636_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1(lean_object* v___x_3637_, lean_object* v___x_3638_, lean_object* v___x_3639_, lean_object* v___x_3640_, lean_object* v___x_3641_, uint8_t v___x_3642_, lean_object* v_mvarId_3643_, uint8_t v___x_3644_, lean_object* v_declName_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_){
_start:
{
lean_object* v___y_3651_; uint8_t v___y_3652_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkContext___redArg(v___x_3637_, v___x_3638_, v___x_3639_, v___x_3640_, v___y_3646_, v___y_3648_, v___y_3649_);
v___y_3651_ = _res.v0;
v___y_3652_ = _res.v1;
}
if (v___y_3652_ == 0)
{
lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___y_3664_; uint8_t v___y_3665_; 
v___x_3653_ = lean_mk_empty_array_with_capacity(v___x_3641_);
v___x_3654_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_));
v___x_3655_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_));
v___x_3656_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_));
v___x_3657_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_));
lean_inc(v___x_3641_);
v___x_3658_ = l_Lean_Name_num___override(v___x_3657_, v___x_3641_);
v___x_3659_ = l_Lean_Name_str___override(v___x_3658_, v___x_3654_);
v___x_3660_ = l_Lean_Name_str___override(v___x_3659_, v___x_3655_);
v___x_3661_ = l_Lean_Name_str___override(v___x_3660_, v___x_3656_);
v___x_3662_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10_));
v___x_3663_ = l_Lean_Name_str___override(v___x_3661_, v___x_3662_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_SimprocsArray_add(v___x_3653_, v___x_3663_, v___x_3642_, v___y_3648_, v___y_3649_);
v___y_3664_ = _res.v0;
v___y_3665_ = _res.v1;
}
if (v___y_3665_ == 0)
{
lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; size_t v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___y_3676_; uint8_t v___y_3677_; 
v___x_3666_ = lean_box(0);
v___x_3667_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__0, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__0);
lean_inc_n(v___x_3641_, 2);
v___x_3668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3668_, 0, v___x_3667_);
lean_ctor_set(v___x_3668_, 1, v___x_3641_);
v___x_3669_ = lean_unsigned_to_nat(32u);
v___x_3670_ = lean_mk_empty_array_with_capacity(v___x_3669_);
v___x_3671_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__1, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__1);
v___x_3672_ = ((size_t)5ULL);
v___x_3673_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3673_, 0, v___x_3671_);
lean_ctor_set(v___x_3673_, 1, v___x_3670_);
lean_ctor_set(v___x_3673_, 2, v___x_3641_);
lean_ctor_set(v___x_3673_, 3, v___x_3641_);
lean_ctor_set_usize(v___x_3673_, 4, v___x_3672_);
v___x_3674_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3674_, 0, v___x_3667_);
lean_ctor_set(v___x_3674_, 1, v___x_3667_);
lean_ctor_set(v___x_3674_, 2, v___x_3667_);
lean_ctor_set(v___x_3674_, 3, v___x_3673_);
v___x_3675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3675_, 0, v___x_3668_);
lean_ctor_set(v___x_3675_, 1, v___x_3674_);
{
struct lean_results_1 _res = l_Lean_Meta_simpTarget(v_mvarId_3643_, v___y_3651_, v___y_3664_, v___x_3666_, v___x_3644_, v___x_3675_, v___x_3642_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_);
v___y_3676_ = _res.v0;
v___y_3677_ = _res.v1;
}
if (v___y_3677_ == 0)
{
lean_object* v_fst_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3699_; 
v_fst_3678_ = lean_ctor_get(v___y_3676_, 0);
v_isSharedCheck_3699_ = !lean_is_exclusive(v___y_3676_);
if (v_isSharedCheck_3699_ == 0)
{
lean_object* v_unused_3700_; 
v_unused_3700_ = lean_ctor_get(v___y_3676_, 1);
lean_dec(v_unused_3700_);
v___x_3680_ = v___y_3676_;
v_isShared_3681_ = v_isSharedCheck_3699_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_fst_3678_);
lean_dec(v___y_3676_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3699_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
if (!lean_is_scalar(v_fst_3678_))
{
lean_object* v_val_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3688_; 
v_val_3684_ = lean_ctor_get(v_fst_3678_, 0);
lean_inc(v_val_3684_);
lean_dec_ref_known(v_fst_3678_, 1);
v___x_3685_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___closed__3);
v___x_3686_ = l_Lean_MessageData_ofConstName(v_declName_3645_, v___x_3642_);
if (v_isShared_3681_ == 0)
{
lean_ctor_set_tag(v___x_3680_, 8);
lean_ctor_set(v___x_3680_, 1, v___x_3686_);
lean_ctor_set(v___x_3680_, 0, v___x_3685_);
v___x_3688_ = v___x_3680_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3698_; 
v_reuseFailAlloc_3698_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3698_, 0, v___x_3685_);
lean_ctor_set(v_reuseFailAlloc_3698_, 1, v___x_3686_);
v___x_3688_ = v_reuseFailAlloc_3698_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___f_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___y_3694_; uint8_t v___y_3695_; 
v___x_3689_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3);
v___x_3690_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3690_, 0, v___x_3688_);
lean_ctor_set(v___x_3690_, 1, v___x_3689_);
v___f_3691_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__11), 2, 1);
lean_closure_set(v___f_3691_, 0, v___x_3690_);
v___x_3692_ = lean_box(v___x_3644_);
v___x_3693_ = lean_alloc_closure((void*)(l_Lean_MVarId_refl___boxed), 7, 2);
lean_closure_set(v___x_3693_, 0, v_val_3684_);
lean_closure_set(v___x_3693_, 1, v___x_3692_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_3693_, v___f_3691_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_);
v___y_3694_ = _res.v0;
v___y_3695_ = _res.v1;
}
if (v___y_3695_ == 0)
{
uint8_t v_tag_3696_; 
v_tag_3696_ = 0;
struct lean_results_1 _res = {v___y_3694_, v_tag_3696_};
return _res;
}
else
{
uint8_t v_tag_3697_; 
v_tag_3697_ = 1;
struct lean_results_1 _res = {v___y_3694_, v_tag_3697_};
return _res;
}
}
}
else
{
lean_object* v___x_3682_; uint8_t v_tag_3683_; 
lean_del_object(v___x_3680_);
lean_dec(v_declName_3645_);
v___x_3682_ = lean_box(0);
v_tag_3683_ = 0;
struct lean_results_1 _res = {v___x_3682_, v_tag_3683_};
return _res;
}
}
}
else
{
uint8_t v_tag_3701_; 
lean_dec(v_declName_3645_);
v_tag_3701_ = 1;
struct lean_results_1 _res = {v___y_3676_, v_tag_3701_};
return _res;
}
}
else
{
uint8_t v_tag_3702_; 
lean_dec(v___y_3651_);
lean_dec(v_declName_3645_);
lean_dec(v_mvarId_3643_);
lean_dec(v___x_3641_);
v_tag_3702_ = 1;
struct lean_results_1 _res = {v___y_3664_, v_tag_3702_};
return _res;
}
}
else
{
uint8_t v_tag_3703_; 
lean_dec(v_declName_3645_);
lean_dec(v_mvarId_3643_);
lean_dec(v___x_3641_);
v_tag_3703_ = 1;
struct lean_results_1 _res = {v___y_3651_, v_tag_3703_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1___boxed(lean_object* v___x_3704_, lean_object* v___x_3705_, lean_object* v___x_3706_, lean_object* v___x_3707_, lean_object* v___x_3708_, lean_object* v___x_3709_, lean_object* v_mvarId_3710_, lean_object* v___x_3711_, lean_object* v_declName_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_){
_start:
{
uint8_t v___x_1138__boxed_3718_; uint8_t v___x_1139__boxed_3719_; lean_object* v_res_3720_; 
v___x_1138__boxed_3718_ = lean_unbox(v___x_3709_);
v___x_1139__boxed_3719_ = lean_unbox(v___x_3711_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1(v___x_3704_, v___x_3705_, v___x_3706_, v___x_3707_, v___x_3708_, v___x_1138__boxed_3718_, v_mvarId_3710_, v___x_1139__boxed_3719_, v_declName_3712_, v___y_3713_, v___y_3714_, v___y_3715_, v___y_3716_);
v_res_3720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3720_, 0, _res.v0);
}
lean_dec(v___y_3716_);
lean_dec_ref(v___y_3715_);
lean_dec(v___y_3714_);
lean_dec_ref(v___y_3713_);
return v_res_3720_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__2(void){
_start:
{
lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; 
v___x_3730_ = lean_box(0);
v___x_3731_ = lean_unsigned_to_nat(16u);
v___x_3732_ = lean_mk_array(v___x_3731_, v___x_3730_);
return v___x_3732_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__3(void){
_start:
{
lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; 
v___x_3733_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__2, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__2);
v___x_3734_ = lean_unsigned_to_nat(0u);
v___x_3735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3735_, 0, v___x_3734_);
lean_ctor_set(v___x_3735_, 1, v___x_3733_);
return v___x_3735_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__4(void){
_start:
{
lean_object* v___x_3736_; lean_object* v___x_3737_; 
v___x_3736_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0);
v___x_3737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3737_, 0, v___x_3736_);
return v___x_3737_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__5(void){
_start:
{
lean_object* v___x_3738_; lean_object* v___x_3739_; uint8_t v___x_3740_; lean_object* v___x_3741_; 
v___x_3738_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__4, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__4);
v___x_3739_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__3);
v___x_3740_ = 1;
v___x_3741_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3741_, 0, v___x_3739_);
lean_ctor_set(v___x_3741_, 1, v___x_3738_);
lean_ctor_set_uint8(v___x_3741_, sizeof(void*)*2, v___x_3740_);
return v___x_3741_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof(lean_object* v_declName_3742_, lean_object* v_mvarId_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_, lean_object* v_a_3747_){
_start:
{
lean_object* v___y_3750_; uint8_t v___x_3755_; uint8_t v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; uint8_t v_transparency_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; uint8_t v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; uint8_t v___x_3765_; 
v___x_3755_ = 0;
v___x_3756_ = 1;
v___x_3757_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__0));
v___x_3758_ = l_Lean_Meta_Context_config(v_a_3744_);
v_transparency_3759_ = lean_ctor_get_uint8(v___x_3758_, 9);
lean_dec_ref(v___x_3758_);
v___x_3760_ = lean_unsigned_to_nat(0u);
v___x_3761_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__1));
v___x_3762_ = 0;
v___x_3763_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__5, &l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___closed__5);
v___x_3764_ = l_Lean_Options_empty;
v___x_3765_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3759_, v___x_3762_);
if (v___x_3765_ == 0)
{
lean_object* v_keyedConfig_3766_; uint8_t v_trackZetaDelta_3767_; lean_object* v_zetaDeltaSet_3768_; lean_object* v_lctx_3769_; lean_object* v_localInstances_3770_; lean_object* v_defEqCtx_x3f_3771_; lean_object* v_synthPendingDepth_3772_; lean_object* v_customCanUnfoldPredicate_x3f_3773_; uint8_t v_univApprox_3774_; uint8_t v_inTypeClassResolution_3775_; uint8_t v_cacheInferType_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; 
v_keyedConfig_3766_ = lean_ctor_get(v_a_3744_, 0);
v_trackZetaDelta_3767_ = lean_ctor_get_uint8(v_a_3744_, sizeof(void*)*7);
v_zetaDeltaSet_3768_ = lean_ctor_get(v_a_3744_, 1);
v_lctx_3769_ = lean_ctor_get(v_a_3744_, 2);
v_localInstances_3770_ = lean_ctor_get(v_a_3744_, 3);
v_defEqCtx_x3f_3771_ = lean_ctor_get(v_a_3744_, 4);
v_synthPendingDepth_3772_ = lean_ctor_get(v_a_3744_, 5);
v_customCanUnfoldPredicate_x3f_3773_ = lean_ctor_get(v_a_3744_, 6);
v_univApprox_3774_ = lean_ctor_get_uint8(v_a_3744_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3775_ = lean_ctor_get_uint8(v_a_3744_, sizeof(void*)*7 + 2);
v_cacheInferType_3776_ = lean_ctor_get_uint8(v_a_3744_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3766_);
v___x_3777_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3762_, v_keyedConfig_3766_);
lean_inc(v_customCanUnfoldPredicate_x3f_3773_);
lean_inc(v_synthPendingDepth_3772_);
lean_inc(v_defEqCtx_x3f_3771_);
lean_inc_ref(v_localInstances_3770_);
lean_inc_ref(v_lctx_3769_);
lean_inc(v_zetaDeltaSet_3768_);
v___x_3778_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3778_, 0, v___x_3777_);
lean_ctor_set(v___x_3778_, 1, v_zetaDeltaSet_3768_);
lean_ctor_set(v___x_3778_, 2, v_lctx_3769_);
lean_ctor_set(v___x_3778_, 3, v_localInstances_3770_);
lean_ctor_set(v___x_3778_, 4, v_defEqCtx_x3f_3771_);
lean_ctor_set(v___x_3778_, 5, v_synthPendingDepth_3772_);
lean_ctor_set(v___x_3778_, 6, v_customCanUnfoldPredicate_x3f_3773_);
lean_ctor_set_uint8(v___x_3778_, sizeof(void*)*7, v_trackZetaDelta_3767_);
lean_ctor_set_uint8(v___x_3778_, sizeof(void*)*7 + 1, v_univApprox_3774_);
lean_ctor_set_uint8(v___x_3778_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3775_);
lean_ctor_set_uint8(v___x_3778_, sizeof(void*)*7 + 3, v_cacheInferType_3776_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1(v___x_3757_, v___x_3761_, v___x_3763_, v___x_3764_, v___x_3760_, v___x_3755_, v_mvarId_3743_, v___x_3756_, v_declName_3742_, v___x_3778_, v_a_3745_, v_a_3746_, v_a_3747_);
v___x_3779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3779_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3778_, 7);
v___y_3750_ = v___x_3779_;
goto v___jp_3749_;
}
else
{
lean_object* v___x_3780_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___lam__1(v___x_3757_, v___x_3761_, v___x_3763_, v___x_3764_, v___x_3760_, v___x_3755_, v_mvarId_3743_, v___x_3756_, v_declName_3742_, v_a_3744_, v_a_3745_, v_a_3746_, v_a_3747_);
v___x_3780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3780_, 0, _res.v0);
}
v___y_3750_ = v___x_3780_;
goto v___jp_3749_;
}
v___jp_3749_:
{
if (lean_ptr_tag(v___y_3750_) == 0)
{
lean_object* v_a_3751_; uint8_t v_tag_3752_; 
v_a_3751_ = lean_ctor_get(v___y_3750_, 0);
lean_inc(v_a_3751_);
lean_dec_ref_known(v___y_3750_, 1);
v_tag_3752_ = 0;
struct lean_results_1 _res = {v_a_3751_, v_tag_3752_};
return _res;
}
else
{
lean_object* v_a_3753_; uint8_t v_tag_3754_; 
v_a_3753_ = lean_ctor_get(v___y_3750_, 0);
lean_inc(v_a_3753_);
lean_dec_ref_known(v___y_3750_, 1);
v_tag_3754_ = 1;
struct lean_results_1 _res = {v_a_3753_, v_tag_3754_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof___boxed(lean_object* v_declName_3781_, lean_object* v_mvarId_3782_, lean_object* v_a_3783_, lean_object* v_a_3784_, lean_object* v_a_3785_, lean_object* v_a_3786_, lean_object* v_a_3787_){
_start:
{
lean_object* v_res_3788_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof(v_declName_3781_, v_mvarId_3782_, v_a_3783_, v_a_3784_, v_a_3785_, v_a_3786_);
v_res_3788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3788_, 0, _res.v0);
}
lean_dec(v_a_3786_);
lean_dec_ref(v_a_3785_);
lean_dec(v_a_3784_);
lean_dec_ref(v_a_3783_);
return v_res_3788_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___redArg(lean_object* v_e_3789_, lean_object* v_k_3790_, uint8_t v_cleanupAnnotations_3791_, lean_object* v___y_3792_, lean_object* v___y_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_){
_start:
{
lean_object* v___f_3797_; uint8_t v___x_3798_; uint8_t v___x_3799_; lean_object* v___x_3800_; lean_object* v___y_3801_; uint8_t v___y_3802_; 
v___f_3797_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3797_, 0, v_k_3790_);
v___x_3798_ = 1;
v___x_3799_ = 0;
v___x_3800_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_3789_, v___x_3798_, v___x_3799_, v___x_3798_, v___x_3799_, v___x_3800_, v___f_3797_, v_cleanupAnnotations_3791_, v___y_3792_, v___y_3793_, v___y_3794_, v___y_3795_);
v___y_3801_ = _res.v0;
v___y_3802_ = _res.v1;
}
if (v___y_3802_ == 0)
{
uint8_t v_tag_3803_; 
v_tag_3803_ = 0;
struct lean_results_1 _res = {v___y_3801_, v_tag_3803_};
return _res;
}
else
{
uint8_t v_tag_3804_; 
v_tag_3804_ = 1;
struct lean_results_1 _res = {v___y_3801_, v_tag_3804_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___redArg___boxed(lean_object* v_e_3805_, lean_object* v_k_3806_, lean_object* v_cleanupAnnotations_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3813_; lean_object* v_res_3814_; 
v_cleanupAnnotations_boxed_3813_ = lean_unbox(v_cleanupAnnotations_3807_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___redArg(v_e_3805_, v_k_3806_, v_cleanupAnnotations_boxed_3813_, v___y_3808_, v___y_3809_, v___y_3810_, v___y_3811_);
v_res_3814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3814_, 0, _res.v0);
}
lean_dec(v___y_3811_);
lean_dec_ref(v___y_3810_);
lean_dec(v___y_3809_);
lean_dec_ref(v___y_3808_);
return v_res_3814_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1(lean_object* v_00_u03b1_3815_, lean_object* v_e_3816_, lean_object* v_k_3817_, uint8_t v_cleanupAnnotations_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___redArg(v_e_3816_, v_k_3817_, v_cleanupAnnotations_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___boxed(lean_object* v_00_u03b1_3826_, lean_object* v_e_3827_, lean_object* v_k_3828_, lean_object* v_cleanupAnnotations_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3835_; lean_object* v_res_3836_; 
v_cleanupAnnotations_boxed_3835_ = lean_unbox(v_cleanupAnnotations_3829_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1(v_00_u03b1_3826_, v_e_3827_, v_k_3828_, v_cleanupAnnotations_boxed_3835_, v___y_3830_, v___y_3831_, v___y_3832_, v___y_3833_);
v_res_3836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3836_, 0, _res.v0);
}
lean_dec(v___y_3833_);
lean_dec_ref(v___y_3832_);
lean_dec(v___y_3831_);
lean_dec_ref(v___y_3830_);
return v_res_3836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_WF_mkUnfoldEq_spec__2(lean_object* v_opts_3837_, lean_object* v_opt_3838_){
_start:
{
lean_object* v_name_3839_; lean_object* v_defValue_3840_; lean_object* v_map_3841_; lean_object* v___x_3842_; 
v_name_3839_ = lean_ctor_get(v_opt_3838_, 0);
v_defValue_3840_ = lean_ctor_get(v_opt_3838_, 1);
v_map_3841_ = lean_ctor_get(v_opts_3837_, 0);
v___x_3842_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3841_, v_name_3839_);
if (!lean_is_scalar(v___x_3842_))
{
lean_object* v_val_3843_; 
v_val_3843_ = lean_ctor_get(v___x_3842_, 0);
lean_inc(v_val_3843_);
lean_dec_ref_known(v___x_3842_, 1);
if (lean_obj_tag(v_val_3843_) == 3)
{
lean_object* v_v_3844_; 
v_v_3844_ = lean_ctor_get(v_val_3843_, 0);
lean_inc(v_v_3844_);
lean_dec_ref_known(v_val_3843_, 1);
return v_v_3844_;
}
else
{
lean_dec(v_val_3843_);
lean_inc(v_defValue_3840_);
return v_defValue_3840_;
}
}
else
{
lean_inc(v_defValue_3840_);
return v_defValue_3840_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_WF_mkUnfoldEq_spec__2___boxed(lean_object* v_opts_3845_, lean_object* v_opt_3846_){
_start:
{
lean_object* v_res_3847_; 
v_res_3847_ = l_Lean_Option_get___at___00Lean_Elab_WF_mkUnfoldEq_spec__2(v_opts_3845_, v_opt_3846_);
lean_dec_ref(v_opt_3846_);
lean_dec_ref(v_opts_3845_);
return v_res_3847_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0(lean_object* v_cls_3851_, lean_object* v_msg_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_){
_start:
{
lean_object* v_ref_3858_; lean_object* v___y_3859_; uint8_t v___y_3860_; lean_object* v___x_3861_; lean_object* v_traceState_3862_; lean_object* v_env_3863_; lean_object* v_nextMacroScope_3864_; lean_object* v_ngen_3865_; lean_object* v_auxDeclNGen_3866_; lean_object* v_cache_3867_; lean_object* v_recordedDeps_3868_; lean_object* v_messages_3869_; lean_object* v_infoState_3870_; lean_object* v_snapshotTasks_3871_; lean_object* v___x_3873_; uint8_t v_isShared_3874_; uint8_t v_isSharedCheck_3899_; 
v_ref_3858_ = lean_ctor_get(v___y_3855_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3_spec__4(v_msg_3852_, v___y_3853_, v___y_3854_, v___y_3855_, v___y_3856_);
v___y_3859_ = _res.v0;
v___y_3860_ = _res.v1;
}
v___x_3861_ = lean_st_ref_take(v___y_3856_);
v_traceState_3862_ = lean_ctor_get(v___x_3861_, 4);
v_env_3863_ = lean_ctor_get(v___x_3861_, 0);
v_nextMacroScope_3864_ = lean_ctor_get(v___x_3861_, 1);
v_ngen_3865_ = lean_ctor_get(v___x_3861_, 2);
v_auxDeclNGen_3866_ = lean_ctor_get(v___x_3861_, 3);
v_cache_3867_ = lean_ctor_get(v___x_3861_, 5);
v_recordedDeps_3868_ = lean_ctor_get(v___x_3861_, 6);
v_messages_3869_ = lean_ctor_get(v___x_3861_, 7);
v_infoState_3870_ = lean_ctor_get(v___x_3861_, 8);
v_snapshotTasks_3871_ = lean_ctor_get(v___x_3861_, 9);
v_isSharedCheck_3899_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3899_ == 0)
{
v___x_3873_ = v___x_3861_;
v_isShared_3874_ = v_isSharedCheck_3899_;
goto v_resetjp_3872_;
}
else
{
lean_inc(v_snapshotTasks_3871_);
lean_inc(v_infoState_3870_);
lean_inc(v_messages_3869_);
lean_inc(v_recordedDeps_3868_);
lean_inc(v_cache_3867_);
lean_inc(v_traceState_3862_);
lean_inc(v_auxDeclNGen_3866_);
lean_inc(v_ngen_3865_);
lean_inc(v_nextMacroScope_3864_);
lean_inc(v_env_3863_);
lean_dec(v___x_3861_);
v___x_3873_ = lean_box(0);
v_isShared_3874_ = v_isSharedCheck_3899_;
goto v_resetjp_3872_;
}
v_resetjp_3872_:
{
uint64_t v_tid_3875_; lean_object* v_traces_3876_; lean_object* v___x_3878_; uint8_t v_isShared_3879_; uint8_t v_isSharedCheck_3898_; 
v_tid_3875_ = lean_ctor_get_uint64(v_traceState_3862_, sizeof(void*)*1);
v_traces_3876_ = lean_ctor_get(v_traceState_3862_, 0);
v_isSharedCheck_3898_ = !lean_is_exclusive(v_traceState_3862_);
if (v_isSharedCheck_3898_ == 0)
{
v___x_3878_ = v_traceState_3862_;
v_isShared_3879_ = v_isSharedCheck_3898_;
goto v_resetjp_3877_;
}
else
{
lean_inc(v_traces_3876_);
lean_dec(v_traceState_3862_);
v___x_3878_ = lean_box(0);
v_isShared_3879_ = v_isSharedCheck_3898_;
goto v_resetjp_3877_;
}
v_resetjp_3877_:
{
lean_object* v___x_3880_; lean_object* v___x_3881_; double v___x_3882_; uint8_t v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3891_; 
v___x_3880_ = lean_box(0);
v___x_3881_ = lean_box(0);
v___x_3882_ = lean_float_of_bits(0ULL);
v___x_3883_ = 0;
v___x_3884_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___closed__0));
v___x_3885_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3885_, 0, v_cls_3851_);
lean_ctor_set(v___x_3885_, 1, v___x_3881_);
lean_ctor_set(v___x_3885_, 2, v___x_3884_);
lean_ctor_set_float(v___x_3885_, sizeof(void*)*3, v___x_3882_);
lean_ctor_set_float(v___x_3885_, sizeof(void*)*3 + 8, v___x_3882_);
lean_ctor_set_uint8(v___x_3885_, sizeof(void*)*3 + 16, v___x_3883_);
v___x_3886_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___closed__1));
v___x_3887_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3887_, 0, v___x_3885_);
lean_ctor_set(v___x_3887_, 1, v___y_3859_);
lean_ctor_set(v___x_3887_, 2, v___x_3886_);
lean_inc(v_ref_3858_);
v___x_3888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3888_, 0, v_ref_3858_);
lean_ctor_set(v___x_3888_, 1, v___x_3887_);
v___x_3889_ = l_Lean_PersistentArray_push___redArg(v_traces_3876_, v___x_3888_);
if (v_isShared_3879_ == 0)
{
lean_ctor_set(v___x_3878_, 0, v___x_3889_);
v___x_3891_ = v___x_3878_;
goto v_reusejp_3890_;
}
else
{
lean_object* v_reuseFailAlloc_3897_; 
v_reuseFailAlloc_3897_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3897_, 0, v___x_3889_);
lean_ctor_set_uint64(v_reuseFailAlloc_3897_, sizeof(void*)*1, v_tid_3875_);
v___x_3891_ = v_reuseFailAlloc_3897_;
goto v_reusejp_3890_;
}
v_reusejp_3890_:
{
lean_object* v___x_3893_; 
if (v_isShared_3874_ == 0)
{
lean_ctor_set(v___x_3873_, 4, v___x_3891_);
v___x_3893_ = v___x_3873_;
goto v_reusejp_3892_;
}
else
{
lean_object* v_reuseFailAlloc_3896_; 
v_reuseFailAlloc_3896_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3896_, 0, v_env_3863_);
lean_ctor_set(v_reuseFailAlloc_3896_, 1, v_nextMacroScope_3864_);
lean_ctor_set(v_reuseFailAlloc_3896_, 2, v_ngen_3865_);
lean_ctor_set(v_reuseFailAlloc_3896_, 3, v_auxDeclNGen_3866_);
lean_ctor_set(v_reuseFailAlloc_3896_, 4, v___x_3891_);
lean_ctor_set(v_reuseFailAlloc_3896_, 5, v_cache_3867_);
lean_ctor_set(v_reuseFailAlloc_3896_, 6, v_recordedDeps_3868_);
lean_ctor_set(v_reuseFailAlloc_3896_, 7, v_messages_3869_);
lean_ctor_set(v_reuseFailAlloc_3896_, 8, v_infoState_3870_);
lean_ctor_set(v_reuseFailAlloc_3896_, 9, v_snapshotTasks_3871_);
v___x_3893_ = v_reuseFailAlloc_3896_;
goto v_reusejp_3892_;
}
v_reusejp_3892_:
{
lean_object* v___x_3894_; uint8_t v_tag_3895_; 
v___x_3894_ = lean_st_ref_put(v___y_3856_, v___x_3893_);
v_tag_3895_ = 0;
struct lean_results_1 _res = {v___x_3880_, v_tag_3895_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0___boxed(lean_object* v_cls_3900_, lean_object* v_msg_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_){
_start:
{
lean_object* v_res_3907_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0(v_cls_3900_, v_msg_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_);
v_res_3907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3907_, 0, _res.v0);
}
lean_dec(v___y_3905_);
lean_dec_ref(v___y_3904_);
lean_dec(v___y_3903_);
lean_dec_ref(v___y_3902_);
return v_res_3907_;
}
}
static lean_object* _init_l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5(void){
_start:
{
lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; 
v___x_3917_ = ((lean_object*)(l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2));
v___x_3918_ = ((lean_object*)(l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__4));
v___x_3919_ = l_Lean_Name_append(v___x_3918_, v___x_3917_);
return v___x_3919_;
}
}
static lean_object* _init_l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__7(void){
_start:
{
lean_object* v___x_3921_; lean_object* v___x_3922_; 
v___x_3921_ = ((lean_object*)(l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__6));
v___x_3922_ = l_Lean_stringToMessageData(v___x_3921_);
return v___x_3922_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkUnfoldEq___lam__0(lean_object* v_levelParams_3923_, lean_object* v_declName_3924_, lean_object* v_wfPreprocessProof_3925_, lean_object* v___x_3926_, lean_object* v_unaryPreDefName_3927_, lean_object* v_xs_3928_, lean_object* v_body_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_){
_start:
{
lean_object* v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; lean_object* v___y_3942_; uint8_t v___y_3943_; 
v___x_3938_ = lean_box(0);
lean_inc(v_levelParams_3923_);
v___x_3939_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__3(v_levelParams_3923_, v___x_3938_);
lean_inc(v_declName_3924_);
v___x_3940_ = l_Lean_mkConst(v_declName_3924_, v___x_3939_);
v___x_3941_ = l_Lean_mkAppN(v___x_3940_, v_xs_3928_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_3941_, v_body_3929_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v___y_3942_ = _res.v0;
v___y_3943_ = _res.v1;
}
if (v___y_3943_ == 0)
{
lean_object* v___x_3944_; lean_object* v___y_3945_; uint8_t v___y_3946_; 
v___x_3944_ = lean_box(0);
lean_inc(v___y_3942_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_3942_, v___x_3944_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v___y_3945_ = _res.v0;
v___y_3946_ = _res.v1;
}
if (v___y_3946_ == 0)
{
lean_object* v___x_3947_; lean_object* v___y_3948_; uint8_t v___y_3949_; 
v___x_3947_ = l_Lean_Expr_mvarId_x21(v___y_3945_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_addExtraArgs(v_wfPreprocessProof_3925_, v_xs_3928_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v___y_3948_ = _res.v0;
v___y_3949_ = _res.v1;
}
if (v___y_3949_ == 0)
{
lean_object* v___x_3950_; lean_object* v___x_3951_; uint8_t v___x_3952_; lean_object* v_mvarId_3954_; lean_object* v___y_3955_; lean_object* v___y_3956_; lean_object* v___y_3957_; lean_object* v___y_3958_; lean_object* v___x_3997_; lean_object* v___y_3998_; uint8_t v___y_3999_; 
v___x_3950_ = l_Lean_Expr_appFn_x21(v___y_3942_);
v___x_3951_ = lean_box(0);
v___x_3952_ = 1;
v___x_3997_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3997_, 0, v___x_3950_);
lean_ctor_set(v___x_3997_, 1, v___x_3951_);
lean_ctor_set_uint8(v___x_3997_, sizeof(void*)*2, v___x_3952_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkCongr(v___x_3997_, v___y_3948_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v___y_3998_ = _res.v0;
v___y_3999_ = _res.v1;
}
if (v___y_3999_ == 0)
{
lean_object* v___y_4000_; uint8_t v___y_4001_; 
{
struct lean_results_1 _res = l_Lean_Meta_applySimpResultToTarget(v___x_3947_, v___y_3942_, v___y_3998_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v___y_4000_ = _res.v0;
v___y_4001_ = _res.v1;
}
if (v___y_4001_ == 0)
{
uint8_t v___x_4002_; 
v___x_4002_ = lean_name_eq(v_declName_3924_, v_unaryPreDefName_3927_);
if (v___x_4002_ == 0)
{
lean_object* v___y_4003_; uint8_t v___y_4004_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_deltaLHS(v___y_4000_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v___y_4003_ = _res.v0;
v___y_4004_ = _res.v1;
}
if (v___y_4004_ == 0)
{
v_mvarId_3954_ = v___y_4003_;
v___y_3955_ = v___y_3930_;
v___y_3956_ = v___y_3931_;
v___y_3957_ = v___y_3932_;
v___y_3958_ = v___y_3933_;
goto v___jp_3953_;
}
else
{
uint8_t v_tag_4005_; 
lean_dec(v___y_3945_);
lean_dec(v___y_3942_);
lean_dec(v___x_3926_);
lean_dec(v_declName_3924_);
lean_dec(v_levelParams_3923_);
v_tag_4005_ = 1;
struct lean_results_1 _res = {v___y_4003_, v_tag_4005_};
return _res;
}
}
else
{
v_mvarId_3954_ = v___y_4000_;
v___y_3955_ = v___y_3930_;
v___y_3956_ = v___y_3931_;
v___y_3957_ = v___y_3932_;
v___y_3958_ = v___y_3933_;
goto v___jp_3953_;
}
}
else
{
uint8_t v_tag_4006_; 
lean_dec(v___y_3945_);
lean_dec(v___y_3942_);
lean_dec(v___x_3926_);
lean_dec(v_declName_3924_);
lean_dec(v_levelParams_3923_);
v_tag_4006_ = 1;
struct lean_results_1 _res = {v___y_4000_, v_tag_4006_};
return _res;
}
}
else
{
uint8_t v_tag_4007_; 
lean_dec(v___x_3947_);
lean_dec(v___y_3945_);
lean_dec(v___y_3942_);
lean_dec(v___x_3926_);
lean_dec(v_declName_3924_);
lean_dec(v_levelParams_3923_);
v_tag_4007_ = 1;
struct lean_results_1 _res = {v___y_3998_, v_tag_4007_};
return _res;
}
v___jp_3953_:
{
lean_object* v___y_3959_; uint8_t v___y_3960_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq(v_mvarId_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3959_ = _res.v0;
v___y_3960_ = _res.v1;
}
if (v___y_3960_ == 0)
{
lean_object* v___y_3961_; uint8_t v___y_3962_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkUnfoldProof(v_declName_3924_, v___y_3959_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3961_ = _res.v0;
v___y_3962_ = _res.v1;
}
if (v___y_3962_ == 0)
{
lean_object* v___y_3963_; uint8_t v___y_3964_; uint8_t v___x_3965_; uint8_t v___x_3966_; lean_object* v___y_3967_; uint8_t v___y_3968_; 
lean_dec(v___y_3961_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg(v___y_3945_, v___y_3956_);
v___y_3963_ = _res.v0;
v___y_3964_ = _res.v1;
}
v___x_3965_ = 0;
v___x_3966_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_3928_, v___y_3942_, v___x_3965_, v___x_3952_, v___x_3952_, v___x_3966_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3967_ = _res.v0;
v___y_3968_ = _res.v1;
}
if (v___y_3968_ == 0)
{
lean_object* v___y_3969_; uint8_t v___y_3970_; 
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v___y_3967_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3969_ = _res.v0;
v___y_3970_ = _res.v1;
}
if (v___y_3970_ == 0)
{
lean_object* v___y_3971_; uint8_t v___y_3972_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_3928_, v___y_3963_, v___x_3965_, v___x_3952_, v___x_3965_, v___x_3952_, v___x_3966_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3971_ = _res.v0;
v___y_3972_ = _res.v1;
}
if (v___y_3972_ == 0)
{
lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___y_3977_; uint8_t v___y_3978_; 
lean_inc_n(v___x_3926_, 2);
v___x_3973_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3973_, 0, v___x_3926_);
lean_ctor_set(v___x_3973_, 1, v_levelParams_3923_);
lean_ctor_set(v___x_3973_, 2, v___y_3969_);
v___x_3974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3974_, 0, v___x_3926_);
lean_ctor_set(v___x_3974_, 1, v___x_3938_);
v___x_3975_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3975_, 0, v___x_3973_);
lean_ctor_set(v___x_3975_, 1, v___y_3971_);
lean_ctor_set(v___x_3975_, 2, v___x_3974_);
v___x_3976_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3976_, 0, v___x_3975_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_3976_, v___x_3965_, v___y_3957_, v___y_3958_);
v___y_3977_ = _res.v0;
v___y_3978_ = _res.v1;
}
if (v___y_3978_ == 0)
{
lean_object* v___y_3979_; uint8_t v___y_3980_; 
lean_dec(v___y_3977_);
lean_inc(v___x_3926_);
{
struct lean_results_1 _res = l_Lean_inferDefEqAttr(v___x_3926_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3979_ = _res.v0;
v___y_3980_ = _res.v1;
}
if (v___y_3980_ == 0)
{
lean_object* v_toCold_3981_; lean_object* v_options_3982_; uint8_t v_hasTrace_3983_; 
lean_dec(v___y_3979_);
v_toCold_3981_ = lean_ctor_get(v___y_3957_, 0);
v_options_3982_ = lean_ctor_get(v_toCold_3981_, 2);
v_hasTrace_3983_ = lean_ctor_get_uint8(v_options_3982_, sizeof(void*)*1);
if (v_hasTrace_3983_ == 0)
{
lean_dec(v___x_3926_);
goto v___jp_3935_;
}
else
{
lean_object* v_inheritedTraceOptions_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; uint8_t v___x_3987_; 
v_inheritedTraceOptions_3984_ = lean_ctor_get(v_toCold_3981_, 11);
v___x_3985_ = ((lean_object*)(l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2));
v___x_3986_ = lean_obj_once(&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5, &l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5_once, _init_l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5);
v___x_3987_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3984_, v_options_3982_, v___x_3986_);
if (v___x_3987_ == 0)
{
lean_dec(v___x_3926_);
goto v___jp_3935_;
}
else
{
lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; 
v___x_3988_ = lean_obj_once(&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__7, &l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__7_once, _init_l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__7);
v___x_3989_ = l_Lean_MessageData_ofConstName(v___x_3926_, v___x_3965_);
v___x_3990_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3990_, 0, v___x_3988_);
lean_ctor_set(v___x_3990_, 1, v___x_3989_);
return l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0(v___x_3985_, v___x_3990_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
}
}
}
else
{
lean_dec(v___x_3926_);
struct lean_results_1 _res = {v___y_3979_, v___y_3980_};
return _res;
}
}
else
{
lean_dec(v___x_3926_);
struct lean_results_1 _res = {v___y_3977_, v___y_3978_};
return _res;
}
}
else
{
uint8_t v_tag_3993_; 
lean_dec(v___y_3969_);
lean_dec(v___x_3926_);
lean_dec(v_levelParams_3923_);
v_tag_3993_ = 1;
struct lean_results_1 _res = {v___y_3971_, v_tag_3993_};
return _res;
}
}
else
{
uint8_t v_tag_3994_; 
lean_dec(v___y_3963_);
lean_dec(v___x_3926_);
lean_dec(v_levelParams_3923_);
v_tag_3994_ = 1;
struct lean_results_1 _res = {v___y_3969_, v_tag_3994_};
return _res;
}
}
else
{
uint8_t v_tag_3995_; 
lean_dec(v___y_3963_);
lean_dec(v___x_3926_);
lean_dec(v_levelParams_3923_);
v_tag_3995_ = 1;
struct lean_results_1 _res = {v___y_3967_, v_tag_3995_};
return _res;
}
}
else
{
lean_dec(v___y_3945_);
lean_dec(v___y_3942_);
lean_dec(v___x_3926_);
lean_dec(v_levelParams_3923_);
struct lean_results_1 _res = {v___y_3961_, v___y_3962_};
return _res;
}
}
else
{
uint8_t v_tag_3996_; 
lean_dec(v___y_3945_);
lean_dec(v___y_3942_);
lean_dec(v___x_3926_);
lean_dec(v_declName_3924_);
lean_dec(v_levelParams_3923_);
v_tag_3996_ = 1;
struct lean_results_1 _res = {v___y_3959_, v_tag_3996_};
return _res;
}
}
}
else
{
uint8_t v_tag_4008_; 
lean_dec(v___x_3947_);
lean_dec(v___y_3945_);
lean_dec(v___y_3942_);
lean_dec(v___x_3926_);
lean_dec(v_declName_3924_);
lean_dec(v_levelParams_3923_);
v_tag_4008_ = 1;
struct lean_results_1 _res = {v___y_3948_, v_tag_4008_};
return _res;
}
}
else
{
uint8_t v_tag_4009_; 
lean_dec(v___y_3942_);
lean_dec(v___x_3926_);
lean_dec_ref(v_wfPreprocessProof_3925_);
lean_dec(v_declName_3924_);
lean_dec(v_levelParams_3923_);
v_tag_4009_ = 1;
struct lean_results_1 _res = {v___y_3945_, v_tag_4009_};
return _res;
}
}
else
{
uint8_t v_tag_4010_; 
lean_dec(v___x_3926_);
lean_dec_ref(v_wfPreprocessProof_3925_);
lean_dec(v_declName_3924_);
lean_dec(v_levelParams_3923_);
v_tag_4010_ = 1;
struct lean_results_1 _res = {v___y_3942_, v_tag_4010_};
return _res;
}
v___jp_3935_:
{
lean_object* v___x_3936_; uint8_t v_tag_3937_; 
v___x_3936_ = lean_box(0);
v_tag_3937_ = 0;
struct lean_results_1 _res = {v___x_3936_, v_tag_3937_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__0___boxed(lean_object* v_levelParams_4011_, lean_object* v_declName_4012_, lean_object* v_wfPreprocessProof_4013_, lean_object* v___x_4014_, lean_object* v_unaryPreDefName_4015_, lean_object* v_xs_4016_, lean_object* v_body_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_){
_start:
{
lean_object* v_res_4023_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkUnfoldEq___lam__0(v_levelParams_4011_, v_declName_4012_, v_wfPreprocessProof_4013_, v___x_4014_, v_unaryPreDefName_4015_, v_xs_4016_, v_body_4017_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_);
v_res_4023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4023_, 0, _res.v0);
}
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec_ref(v_xs_4016_);
lean_dec(v_unaryPreDefName_4015_);
return v_res_4023_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_4024_; lean_object* v___x_4025_; 
v___x_4024_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0);
v___x_4025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4025_, 0, v___x_4024_);
return v___x_4025_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_4027_; 
v___x_4027_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg___closed__0);
return v___x_4027_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg___boxed(lean_object* v___dummy_4028_){
_start:
{
lean_object* v_res_4029_; 
v_res_4029_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg();
return v_res_4029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___lam__0(lean_object* v___y_4030_, uint8_t v_isExporting_4031_, lean_object* v___x_4032_, lean_object* v___y_4033_, lean_object* v___x_4034_, lean_object* v_a_x3f_4035_){
_start:
{
lean_object* v___x_4037_; lean_object* v_env_4038_; lean_object* v_nextMacroScope_4039_; lean_object* v_ngen_4040_; lean_object* v_auxDeclNGen_4041_; lean_object* v_traceState_4042_; lean_object* v_recordedDeps_4043_; lean_object* v_messages_4044_; lean_object* v_infoState_4045_; lean_object* v_snapshotTasks_4046_; lean_object* v___x_4048_; uint8_t v_isShared_4049_; uint8_t v_isSharedCheck_4071_; 
v___x_4037_ = lean_st_ref_take(v___y_4030_);
v_env_4038_ = lean_ctor_get(v___x_4037_, 0);
v_nextMacroScope_4039_ = lean_ctor_get(v___x_4037_, 1);
v_ngen_4040_ = lean_ctor_get(v___x_4037_, 2);
v_auxDeclNGen_4041_ = lean_ctor_get(v___x_4037_, 3);
v_traceState_4042_ = lean_ctor_get(v___x_4037_, 4);
v_recordedDeps_4043_ = lean_ctor_get(v___x_4037_, 6);
v_messages_4044_ = lean_ctor_get(v___x_4037_, 7);
v_infoState_4045_ = lean_ctor_get(v___x_4037_, 8);
v_snapshotTasks_4046_ = lean_ctor_get(v___x_4037_, 9);
v_isSharedCheck_4071_ = !lean_is_exclusive(v___x_4037_);
if (v_isSharedCheck_4071_ == 0)
{
lean_object* v_unused_4072_; 
v_unused_4072_ = lean_ctor_get(v___x_4037_, 5);
lean_dec(v_unused_4072_);
v___x_4048_ = v___x_4037_;
v_isShared_4049_ = v_isSharedCheck_4071_;
goto v_resetjp_4047_;
}
else
{
lean_inc(v_snapshotTasks_4046_);
lean_inc(v_infoState_4045_);
lean_inc(v_messages_4044_);
lean_inc(v_recordedDeps_4043_);
lean_inc(v_traceState_4042_);
lean_inc(v_auxDeclNGen_4041_);
lean_inc(v_ngen_4040_);
lean_inc(v_nextMacroScope_4039_);
lean_inc(v_env_4038_);
lean_dec(v___x_4037_);
v___x_4048_ = lean_box(0);
v_isShared_4049_ = v_isSharedCheck_4071_;
goto v_resetjp_4047_;
}
v_resetjp_4047_:
{
lean_object* v___x_4050_; lean_object* v___x_4052_; 
v___x_4050_ = l_Lean_Environment_setExporting(v_env_4038_, v_isExporting_4031_);
if (v_isShared_4049_ == 0)
{
lean_ctor_set(v___x_4048_, 5, v___x_4032_);
lean_ctor_set(v___x_4048_, 0, v___x_4050_);
v___x_4052_ = v___x_4048_;
goto v_reusejp_4051_;
}
else
{
lean_object* v_reuseFailAlloc_4070_; 
v_reuseFailAlloc_4070_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4070_, 0, v___x_4050_);
lean_ctor_set(v_reuseFailAlloc_4070_, 1, v_nextMacroScope_4039_);
lean_ctor_set(v_reuseFailAlloc_4070_, 2, v_ngen_4040_);
lean_ctor_set(v_reuseFailAlloc_4070_, 3, v_auxDeclNGen_4041_);
lean_ctor_set(v_reuseFailAlloc_4070_, 4, v_traceState_4042_);
lean_ctor_set(v_reuseFailAlloc_4070_, 5, v___x_4032_);
lean_ctor_set(v_reuseFailAlloc_4070_, 6, v_recordedDeps_4043_);
lean_ctor_set(v_reuseFailAlloc_4070_, 7, v_messages_4044_);
lean_ctor_set(v_reuseFailAlloc_4070_, 8, v_infoState_4045_);
lean_ctor_set(v_reuseFailAlloc_4070_, 9, v_snapshotTasks_4046_);
v___x_4052_ = v_reuseFailAlloc_4070_;
goto v_reusejp_4051_;
}
v_reusejp_4051_:
{
lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v_mctx_4055_; lean_object* v_zetaDeltaFVarIds_4056_; lean_object* v_postponed_4057_; lean_object* v_diag_4058_; lean_object* v___x_4060_; uint8_t v_isShared_4061_; uint8_t v_isSharedCheck_4068_; 
v___x_4053_ = lean_st_ref_put(v___y_4030_, v___x_4052_);
v___x_4054_ = lean_st_ref_take(v___y_4033_);
v_mctx_4055_ = lean_ctor_get(v___x_4054_, 0);
v_zetaDeltaFVarIds_4056_ = lean_ctor_get(v___x_4054_, 2);
v_postponed_4057_ = lean_ctor_get(v___x_4054_, 3);
v_diag_4058_ = lean_ctor_get(v___x_4054_, 4);
v_isSharedCheck_4068_ = !lean_is_exclusive(v___x_4054_);
if (v_isSharedCheck_4068_ == 0)
{
lean_object* v_unused_4069_; 
v_unused_4069_ = lean_ctor_get(v___x_4054_, 1);
lean_dec(v_unused_4069_);
v___x_4060_ = v___x_4054_;
v_isShared_4061_ = v_isSharedCheck_4068_;
goto v_resetjp_4059_;
}
else
{
lean_inc(v_diag_4058_);
lean_inc(v_postponed_4057_);
lean_inc(v_zetaDeltaFVarIds_4056_);
lean_inc(v_mctx_4055_);
lean_dec(v___x_4054_);
v___x_4060_ = lean_box(0);
v_isShared_4061_ = v_isSharedCheck_4068_;
goto v_resetjp_4059_;
}
v_resetjp_4059_:
{
lean_object* v___x_4062_; lean_object* v___x_4064_; 
v___x_4062_ = lean_box(0);
if (v_isShared_4061_ == 0)
{
lean_ctor_set(v___x_4060_, 1, v___x_4034_);
v___x_4064_ = v___x_4060_;
goto v_reusejp_4063_;
}
else
{
lean_object* v_reuseFailAlloc_4067_; 
v_reuseFailAlloc_4067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4067_, 0, v_mctx_4055_);
lean_ctor_set(v_reuseFailAlloc_4067_, 1, v___x_4034_);
lean_ctor_set(v_reuseFailAlloc_4067_, 2, v_zetaDeltaFVarIds_4056_);
lean_ctor_set(v_reuseFailAlloc_4067_, 3, v_postponed_4057_);
lean_ctor_set(v_reuseFailAlloc_4067_, 4, v_diag_4058_);
v___x_4064_ = v_reuseFailAlloc_4067_;
goto v_reusejp_4063_;
}
v_reusejp_4063_:
{
lean_object* v___x_4065_; uint8_t v_tag_4066_; 
v___x_4065_ = lean_st_ref_put(v___y_4033_, v___x_4064_);
v_tag_4066_ = 0;
struct lean_results_1 _res = {v___x_4062_, v_tag_4066_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___lam__0___boxed(lean_object* v___y_4073_, lean_object* v_isExporting_4074_, lean_object* v___x_4075_, lean_object* v___y_4076_, lean_object* v___x_4077_, lean_object* v_a_x3f_4078_, lean_object* v___y_4079_){
_start:
{
uint8_t v_isExporting_boxed_4080_; lean_object* v_res_4081_; 
v_isExporting_boxed_4080_ = lean_unbox(v_isExporting_4074_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___lam__0(v___y_4073_, v_isExporting_boxed_4080_, v___x_4075_, v___y_4076_, v___x_4077_, v_a_x3f_4078_);
v_res_4081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4081_, 0, _res.v0);
}
lean_dec(v_a_x3f_4078_);
lean_dec(v___y_4076_);
lean_dec(v___y_4073_);
return v_res_4081_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_4082_; lean_object* v___x_4083_; 
v___x_4082_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0);
v___x_4083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4083_, 0, v___x_4082_);
return v___x_4083_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg(){
_start:
{
lean_object* v___x_4085_; 
v___x_4085_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg___closed__0);
return v___x_4085_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg___boxed(lean_object* v___dummy_4086_){
_start:
{
lean_object* v_res_4087_; 
v_res_4087_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg();
return v_res_4087_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4088_; lean_object* v___x_4089_; 
v___x_4088_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4_spec__10_spec__11_spec__12___redArg___closed__0);
v___x_4089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4089_, 0, v___x_4088_);
return v___x_4089_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4090_; lean_object* v___x_4091_; 
v___x_4090_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0);
v___x_4091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4091_, 0, v___x_4090_);
lean_ctor_set(v___x_4091_, 1, v___x_4090_);
return v___x_4091_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_4092_; 
v___x_4092_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7___redArg();
return v___x_4092_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_4093_; lean_object* v___x_4094_; 
v___x_4093_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0);
v___x_4094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4094_, 0, v___x_4093_);
lean_ctor_set(v___x_4094_, 1, v___x_4093_);
return v___x_4094_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; 
v___x_4095_ = lean_unsigned_to_nat(0u);
v___x_4096_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0);
v___x_4097_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4097_, 0, v___x_4096_);
lean_ctor_set(v___x_4097_, 1, v___x_4096_);
lean_ctor_set(v___x_4097_, 2, v___x_4095_);
return v___x_4097_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_4098_; 
v___x_4098_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5___redArg();
return v___x_4098_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_4099_; lean_object* v___x_4100_; 
v___x_4099_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5);
v___x_4100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4100_, 0, v___x_4099_);
lean_ctor_set(v___x_4100_, 1, v___x_4099_);
return v___x_4100_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; 
v___x_4101_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5);
v___x_4102_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__6);
v___x_4103_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__4);
v___x_4104_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__3);
v___x_4105_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__0);
v___x_4106_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2);
v___x_4107_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4107_, 0, v___x_4106_);
lean_ctor_set(v___x_4107_, 1, v___x_4105_);
lean_ctor_set(v___x_4107_, 2, v___x_4104_);
lean_ctor_set(v___x_4107_, 3, v___x_4105_);
lean_ctor_set(v___x_4107_, 4, v___x_4105_);
lean_ctor_set(v___x_4107_, 5, v___x_4105_);
lean_ctor_set(v___x_4107_, 6, v___x_4103_);
lean_ctor_set(v___x_4107_, 7, v___x_4102_);
lean_ctor_set(v___x_4107_, 8, v___x_4101_);
return v___x_4107_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg(lean_object* v_x_4108_, uint8_t v_isExporting_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_){
_start:
{
lean_object* v___x_4115_; lean_object* v_env_4116_; lean_object* v___x_4117_; uint8_t v_isModule_4118_; 
v___x_4115_ = lean_st_ref_get(v___y_4113_);
v_env_4116_ = lean_ctor_get(v___x_4115_, 0);
lean_inc_ref(v_env_4116_);
lean_dec(v___x_4115_);
v___x_4117_ = l_Lean_Environment_header(v_env_4116_);
v_isModule_4118_ = lean_ctor_get_uint8(v___x_4117_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4117_);
if (v_isModule_4118_ == 0)
{
lean_object* v___x_4119_; 
lean_dec_ref(v_env_4116_);
lean_inc(v___y_4113_);
lean_inc_ref(v___y_4112_);
lean_inc(v___y_4111_);
lean_inc_ref(v___y_4110_);
v___x_4119_ = lean_apply_5(v_x_4108_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4119_);
lean_dec_ref(v___x_4119_);
return _res;
}
else
{
uint8_t v_isExporting_4120_; 
v_isExporting_4120_ = lean_ctor_get_uint8(v_env_4116_, sizeof(void*)*13);
lean_dec_ref(v_env_4116_);
if (v_isExporting_4109_ == 0)
{
if (v_isExporting_4120_ == 0)
{
lean_object* v___x_4175_; 
lean_inc(v___y_4113_);
lean_inc_ref(v___y_4112_);
lean_inc(v___y_4111_);
lean_inc_ref(v___y_4110_);
v___x_4175_ = lean_apply_5(v_x_4108_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4175_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4175_);
lean_dec_ref(v___x_4175_);
return _res;
}
else
{
goto v___jp_4121_;
}
}
else
{
if (v_isExporting_4120_ == 0)
{
goto v___jp_4121_;
}
else
{
lean_object* v___x_4176_; 
lean_inc(v___y_4113_);
lean_inc_ref(v___y_4112_);
lean_inc(v___y_4111_);
lean_inc_ref(v___y_4110_);
v___x_4176_ = lean_apply_5(v_x_4108_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4176_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4176_);
lean_dec_ref(v___x_4176_);
return _res;
}
}
v___jp_4121_:
{
lean_object* v___x_4122_; lean_object* v_env_4123_; lean_object* v_nextMacroScope_4124_; lean_object* v_ngen_4125_; lean_object* v_auxDeclNGen_4126_; lean_object* v_traceState_4127_; lean_object* v_recordedDeps_4128_; lean_object* v_messages_4129_; lean_object* v_infoState_4130_; lean_object* v_snapshotTasks_4131_; lean_object* v___x_4133_; uint8_t v_isShared_4134_; uint8_t v_isSharedCheck_4173_; 
v___x_4122_ = lean_st_ref_take(v___y_4113_);
v_env_4123_ = lean_ctor_get(v___x_4122_, 0);
v_nextMacroScope_4124_ = lean_ctor_get(v___x_4122_, 1);
v_ngen_4125_ = lean_ctor_get(v___x_4122_, 2);
v_auxDeclNGen_4126_ = lean_ctor_get(v___x_4122_, 3);
v_traceState_4127_ = lean_ctor_get(v___x_4122_, 4);
v_recordedDeps_4128_ = lean_ctor_get(v___x_4122_, 6);
v_messages_4129_ = lean_ctor_get(v___x_4122_, 7);
v_infoState_4130_ = lean_ctor_get(v___x_4122_, 8);
v_snapshotTasks_4131_ = lean_ctor_get(v___x_4122_, 9);
v_isSharedCheck_4173_ = !lean_is_exclusive(v___x_4122_);
if (v_isSharedCheck_4173_ == 0)
{
lean_object* v_unused_4174_; 
v_unused_4174_ = lean_ctor_get(v___x_4122_, 5);
lean_dec(v_unused_4174_);
v___x_4133_ = v___x_4122_;
v_isShared_4134_ = v_isSharedCheck_4173_;
goto v_resetjp_4132_;
}
else
{
lean_inc(v_snapshotTasks_4131_);
lean_inc(v_infoState_4130_);
lean_inc(v_messages_4129_);
lean_inc(v_recordedDeps_4128_);
lean_inc(v_traceState_4127_);
lean_inc(v_auxDeclNGen_4126_);
lean_inc(v_ngen_4125_);
lean_inc(v_nextMacroScope_4124_);
lean_inc(v_env_4123_);
lean_dec(v___x_4122_);
v___x_4133_ = lean_box(0);
v_isShared_4134_ = v_isSharedCheck_4173_;
goto v_resetjp_4132_;
}
v_resetjp_4132_:
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4138_; 
v___x_4135_ = l_Lean_Environment_setExporting(v_env_4123_, v_isExporting_4109_);
v___x_4136_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1);
if (v_isShared_4134_ == 0)
{
lean_ctor_set(v___x_4133_, 5, v___x_4136_);
lean_ctor_set(v___x_4133_, 0, v___x_4135_);
v___x_4138_ = v___x_4133_;
goto v_reusejp_4137_;
}
else
{
lean_object* v_reuseFailAlloc_4172_; 
v_reuseFailAlloc_4172_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4172_, 0, v___x_4135_);
lean_ctor_set(v_reuseFailAlloc_4172_, 1, v_nextMacroScope_4124_);
lean_ctor_set(v_reuseFailAlloc_4172_, 2, v_ngen_4125_);
lean_ctor_set(v_reuseFailAlloc_4172_, 3, v_auxDeclNGen_4126_);
lean_ctor_set(v_reuseFailAlloc_4172_, 4, v_traceState_4127_);
lean_ctor_set(v_reuseFailAlloc_4172_, 5, v___x_4136_);
lean_ctor_set(v_reuseFailAlloc_4172_, 6, v_recordedDeps_4128_);
lean_ctor_set(v_reuseFailAlloc_4172_, 7, v_messages_4129_);
lean_ctor_set(v_reuseFailAlloc_4172_, 8, v_infoState_4130_);
lean_ctor_set(v_reuseFailAlloc_4172_, 9, v_snapshotTasks_4131_);
v___x_4138_ = v_reuseFailAlloc_4172_;
goto v_reusejp_4137_;
}
v_reusejp_4137_:
{
lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v_mctx_4141_; lean_object* v_zetaDeltaFVarIds_4142_; lean_object* v_postponed_4143_; lean_object* v_diag_4144_; lean_object* v___x_4146_; uint8_t v_isShared_4147_; uint8_t v_isSharedCheck_4170_; 
v___x_4139_ = lean_st_ref_put(v___y_4113_, v___x_4138_);
v___x_4140_ = lean_st_ref_take(v___y_4111_);
v_mctx_4141_ = lean_ctor_get(v___x_4140_, 0);
v_zetaDeltaFVarIds_4142_ = lean_ctor_get(v___x_4140_, 2);
v_postponed_4143_ = lean_ctor_get(v___x_4140_, 3);
v_diag_4144_ = lean_ctor_get(v___x_4140_, 4);
v_isSharedCheck_4170_ = !lean_is_exclusive(v___x_4140_);
if (v_isSharedCheck_4170_ == 0)
{
lean_object* v_unused_4171_; 
v_unused_4171_ = lean_ctor_get(v___x_4140_, 1);
lean_dec(v_unused_4171_);
v___x_4146_ = v___x_4140_;
v_isShared_4147_ = v_isSharedCheck_4170_;
goto v_resetjp_4145_;
}
else
{
lean_inc(v_diag_4144_);
lean_inc(v_postponed_4143_);
lean_inc(v_zetaDeltaFVarIds_4142_);
lean_inc(v_mctx_4141_);
lean_dec(v___x_4140_);
v___x_4146_ = lean_box(0);
v_isShared_4147_ = v_isSharedCheck_4170_;
goto v_resetjp_4145_;
}
v_resetjp_4145_:
{
lean_object* v___x_4148_; lean_object* v___x_4150_; 
v___x_4148_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__7, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__7);
if (v_isShared_4147_ == 0)
{
lean_ctor_set(v___x_4146_, 1, v___x_4148_);
v___x_4150_ = v___x_4146_;
goto v_reusejp_4149_;
}
else
{
lean_object* v_reuseFailAlloc_4169_; 
v_reuseFailAlloc_4169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4169_, 0, v_mctx_4141_);
lean_ctor_set(v_reuseFailAlloc_4169_, 1, v___x_4148_);
lean_ctor_set(v_reuseFailAlloc_4169_, 2, v_zetaDeltaFVarIds_4142_);
lean_ctor_set(v_reuseFailAlloc_4169_, 3, v_postponed_4143_);
lean_ctor_set(v_reuseFailAlloc_4169_, 4, v_diag_4144_);
v___x_4150_ = v_reuseFailAlloc_4169_;
goto v_reusejp_4149_;
}
v_reusejp_4149_:
{
lean_object* v___x_4151_; lean_object* v_r_4152_; 
v___x_4151_ = lean_st_ref_put(v___y_4111_, v___x_4150_);
lean_inc(v___y_4113_);
lean_inc_ref(v___y_4112_);
lean_inc(v___y_4111_);
lean_inc_ref(v___y_4110_);
v_r_4152_ = lean_apply_5(v_x_4108_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, lean_box(0));
if (lean_ptr_tag(v_r_4152_) == 0)
{
lean_object* v_a_4153_; lean_object* v___x_4155_; uint8_t v_isShared_4156_; uint8_t v_isSharedCheck_4163_; 
v_a_4153_ = lean_ctor_get(v_r_4152_, 0);
v_isSharedCheck_4163_ = !lean_is_exclusive(v_r_4152_);
if (v_isSharedCheck_4163_ == 0)
{
v___x_4155_ = v_r_4152_;
v_isShared_4156_ = v_isSharedCheck_4163_;
goto v_resetjp_4154_;
}
else
{
lean_inc(v_a_4153_);
lean_dec(v_r_4152_);
v___x_4155_ = lean_box(0);
v_isShared_4156_ = v_isSharedCheck_4163_;
goto v_resetjp_4154_;
}
v_resetjp_4154_:
{
lean_object* v___x_4158_; 
lean_inc(v_a_4153_);
if (v_isShared_4156_ == 0)
{
lean_ctor_set_tag(v___x_4155_, 1);
v___x_4158_ = v___x_4155_;
goto v_reusejp_4157_;
}
else
{
lean_object* v_reuseFailAlloc_4162_; 
v_reuseFailAlloc_4162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4162_, 0, v_a_4153_);
v___x_4158_ = v_reuseFailAlloc_4162_;
goto v_reusejp_4157_;
}
v_reusejp_4157_:
{
lean_object* v___y_4159_; uint8_t v___y_4160_; uint8_t v_tag_4161_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___lam__0(v___y_4113_, v_isExporting_4120_, v___x_4136_, v___y_4111_, v___x_4148_, v___x_4158_);
v___y_4159_ = _res.v0;
v___y_4160_ = _res.v1;
}
lean_dec_ref(v___x_4158_);
lean_dec(v___y_4159_);
v_tag_4161_ = 0;
struct lean_results_1 _res = {v_a_4153_, v_tag_4161_};
return _res;
}
}
}
else
{
lean_object* v_a_4164_; lean_object* v___x_4165_; lean_object* v___y_4166_; uint8_t v___y_4167_; uint8_t v_tag_4168_; 
v_a_4164_ = lean_ctor_get(v_r_4152_, 0);
lean_inc(v_a_4164_);
lean_dec_ref_known(v_r_4152_, 1);
v___x_4165_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___lam__0(v___y_4113_, v_isExporting_4120_, v___x_4136_, v___y_4111_, v___x_4148_, v___x_4165_);
v___y_4166_ = _res.v0;
v___y_4167_ = _res.v1;
}
lean_dec(v___y_4166_);
v_tag_4168_ = 1;
struct lean_results_1 _res = {v_a_4164_, v_tag_4168_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___boxed(lean_object* v_x_4177_, lean_object* v_isExporting_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_){
_start:
{
uint8_t v_isExporting_boxed_4184_; lean_object* v_res_4185_; 
v_isExporting_boxed_4184_ = lean_unbox(v_isExporting_4178_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg(v_x_4177_, v_isExporting_boxed_4184_, v___y_4179_, v___y_4180_, v___y_4181_, v___y_4182_);
v_res_4185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4185_, 0, _res.v0);
}
lean_dec(v___y_4182_);
lean_dec_ref(v___y_4181_);
lean_dec(v___y_4180_);
lean_dec_ref(v___y_4179_);
return v_res_4185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___redArg(lean_object* v_x_4186_, uint8_t v_when_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_){
_start:
{
if (v_when_4187_ == 0)
{
lean_object* v___x_4193_; 
lean_inc(v___y_4191_);
lean_inc_ref(v___y_4190_);
lean_inc(v___y_4189_);
lean_inc_ref(v___y_4188_);
v___x_4193_ = lean_apply_5(v_x_4186_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4193_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4193_);
lean_dec_ref(v___x_4193_);
return _res;
}
else
{
uint8_t v___x_4194_; 
v___x_4194_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg(v_x_4186_, v___x_4194_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___redArg___boxed(lean_object* v_x_4197_, lean_object* v_when_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_){
_start:
{
uint8_t v_when_boxed_4204_; lean_object* v_res_4205_; 
v_when_boxed_4204_ = lean_unbox(v_when_4198_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___redArg(v_x_4197_, v_when_boxed_4204_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_);
v_res_4205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4205_, 0, _res.v0);
}
lean_dec(v___y_4202_);
lean_dec_ref(v___y_4201_);
lean_dec(v___y_4200_);
lean_dec_ref(v___y_4199_);
return v_res_4205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4_spec__5(lean_object* v_o_4206_, lean_object* v_k_4207_, uint8_t v_v_4208_){
_start:
{
lean_object* v_map_4209_; uint8_t v_hasTrace_4210_; lean_object* v___x_4212_; uint8_t v_isShared_4213_; uint8_t v_isSharedCheck_4224_; 
v_map_4209_ = lean_ctor_get(v_o_4206_, 0);
v_hasTrace_4210_ = lean_ctor_get_uint8(v_o_4206_, sizeof(void*)*1);
v_isSharedCheck_4224_ = !lean_is_exclusive(v_o_4206_);
if (v_isSharedCheck_4224_ == 0)
{
v___x_4212_ = v_o_4206_;
v_isShared_4213_ = v_isSharedCheck_4224_;
goto v_resetjp_4211_;
}
else
{
lean_inc(v_map_4209_);
lean_dec(v_o_4206_);
v___x_4212_ = lean_box(0);
v_isShared_4213_ = v_isSharedCheck_4224_;
goto v_resetjp_4211_;
}
v_resetjp_4211_:
{
lean_object* v___x_4214_; lean_object* v___x_4215_; 
v___x_4214_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_4214_, 0, v_v_4208_);
lean_inc(v_k_4207_);
v___x_4215_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_4207_, v___x_4214_, v_map_4209_);
if (v_hasTrace_4210_ == 0)
{
lean_object* v___x_4216_; uint8_t v___x_4217_; lean_object* v___x_4219_; 
v___x_4216_ = ((lean_object*)(l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__4));
v___x_4217_ = l_Lean_Name_isPrefixOf(v___x_4216_, v_k_4207_);
lean_dec(v_k_4207_);
if (v_isShared_4213_ == 0)
{
lean_ctor_set(v___x_4212_, 0, v___x_4215_);
v___x_4219_ = v___x_4212_;
goto v_reusejp_4218_;
}
else
{
lean_object* v_reuseFailAlloc_4220_; 
v_reuseFailAlloc_4220_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4220_, 0, v___x_4215_);
v___x_4219_ = v_reuseFailAlloc_4220_;
goto v_reusejp_4218_;
}
v_reusejp_4218_:
{
lean_ctor_set_uint8(v___x_4219_, sizeof(void*)*1, v___x_4217_);
return v___x_4219_;
}
}
else
{
lean_object* v___x_4222_; 
lean_dec(v_k_4207_);
if (v_isShared_4213_ == 0)
{
lean_ctor_set(v___x_4212_, 0, v___x_4215_);
v___x_4222_ = v___x_4212_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4223_; 
v_reuseFailAlloc_4223_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4223_, 0, v___x_4215_);
lean_ctor_set_uint8(v_reuseFailAlloc_4223_, sizeof(void*)*1, v_hasTrace_4210_);
v___x_4222_ = v_reuseFailAlloc_4223_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
return v___x_4222_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4_spec__5___boxed(lean_object* v_o_4225_, lean_object* v_k_4226_, lean_object* v_v_4227_){
_start:
{
uint8_t v_v_boxed_4228_; lean_object* v_res_4229_; 
v_v_boxed_4228_ = lean_unbox(v_v_4227_);
v_res_4229_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4_spec__5(v_o_4225_, v_k_4226_, v_v_boxed_4228_);
return v_res_4229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4(lean_object* v_opts_4230_, lean_object* v_opt_4231_, uint8_t v_val_4232_){
_start:
{
lean_object* v_name_4233_; lean_object* v___x_4234_; 
v_name_4233_ = lean_ctor_get(v_opt_4231_, 0);
lean_inc(v_name_4233_);
lean_dec_ref(v_opt_4231_);
v___x_4234_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4_spec__5(v_opts_4230_, v_name_4233_, v_val_4232_);
return v___x_4234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4___boxed(lean_object* v_opts_4235_, lean_object* v_opt_4236_, lean_object* v_val_4237_){
_start:
{
uint8_t v_val_boxed_4238_; lean_object* v_res_4239_; 
v_val_boxed_4238_ = lean_unbox(v_val_4237_);
v_res_4239_ = l_Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4(v_opts_4235_, v_opt_4236_, v_val_boxed_4238_);
return v_res_4239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkUnfoldEq___lam__2(lean_object* v___x_4240_, uint8_t v___x_4241_, uint8_t v___x_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_){
_start:
{
lean_object* v___y_4249_; uint16_t v___y_4250_; lean_object* v_fileName_4251_; lean_object* v_fileMap_4252_; lean_object* v_currNamespace_4253_; lean_object* v_openDecls_4254_; lean_object* v_initHeartbeats_4255_; lean_object* v_maxHeartbeats_4256_; lean_object* v_quotContext_4257_; lean_object* v_currMacroScope_4258_; lean_object* v_cancelTk_x3f_4259_; lean_object* v_inheritedTraceOptions_4260_; lean_object* v_currRecDepth_4261_; lean_object* v_ref_4262_; uint8_t v_suppressElabErrors_4263_; uint8_t v_checkDeprecated_4264_; uint8_t v_isRecordingDeps_4265_; lean_object* v___y_4266_; lean_object* v_toCold_4273_; lean_object* v_currRecDepth_4274_; lean_object* v_ref_4275_; uint8_t v_suppressElabErrors_4276_; uint8_t v_checkDeprecated_4277_; uint8_t v_isRecordingDeps_4278_; lean_object* v_fileName_4279_; lean_object* v_fileMap_4280_; lean_object* v_options_4281_; lean_object* v_currNamespace_4282_; lean_object* v_openDecls_4283_; lean_object* v_initHeartbeats_4284_; lean_object* v_maxHeartbeats_4285_; lean_object* v_quotContext_4286_; lean_object* v_currMacroScope_4287_; lean_object* v_cancelTk_x3f_4288_; lean_object* v_inheritedTraceOptions_4289_; lean_object* v___y_4291_; uint16_t v___y_4292_; uint8_t v___y_4293_; lean_object* v___y_4316_; 
v_toCold_4273_ = lean_ctor_get(v___y_4245_, 0);
v_currRecDepth_4274_ = lean_ctor_get(v___y_4245_, 1);
v_ref_4275_ = lean_ctor_get(v___y_4245_, 2);
v_suppressElabErrors_4276_ = lean_ctor_get_uint8(v___y_4245_, sizeof(void*)*3 + 2);
v_checkDeprecated_4277_ = lean_ctor_get_uint8(v___y_4245_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4278_ = lean_ctor_get_uint8(v___y_4245_, sizeof(void*)*3 + 4);
v_fileName_4279_ = lean_ctor_get(v_toCold_4273_, 0);
v_fileMap_4280_ = lean_ctor_get(v_toCold_4273_, 1);
v_options_4281_ = lean_ctor_get(v_toCold_4273_, 2);
v_currNamespace_4282_ = lean_ctor_get(v_toCold_4273_, 4);
v_openDecls_4283_ = lean_ctor_get(v_toCold_4273_, 5);
v_initHeartbeats_4284_ = lean_ctor_get(v_toCold_4273_, 6);
v_maxHeartbeats_4285_ = lean_ctor_get(v_toCold_4273_, 7);
v_quotContext_4286_ = lean_ctor_get(v_toCold_4273_, 8);
v_currMacroScope_4287_ = lean_ctor_get(v_toCold_4273_, 9);
v_cancelTk_x3f_4288_ = lean_ctor_get(v_toCold_4273_, 10);
v_inheritedTraceOptions_4289_ = lean_ctor_get(v_toCold_4273_, 11);
if (v_isRecordingDeps_4278_ == 0)
{
lean_object* v___x_4325_; lean_object* v___x_4326_; 
v___x_4325_ = l_Lean_Meta_tactic_hygienic;
lean_inc_ref(v_options_4281_);
v___x_4326_ = l_Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4(v_options_4281_, v___x_4325_, v_isRecordingDeps_4278_);
v___y_4316_ = v___x_4326_;
goto v___jp_4315_;
}
else
{
lean_object* v___x_4327_; 
lean_inc_ref(v_options_4281_);
v___x_4327_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_4281_);
v___y_4316_ = v___x_4327_;
goto v___jp_4315_;
}
v___jp_4248_:
{
lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___y_4271_; uint8_t v___y_4272_; 
v___x_4267_ = l_Lean_maxRecDepth;
v___x_4268_ = l_Lean_Option_get___at___00Lean_Elab_WF_mkUnfoldEq_spec__2(v___y_4249_, v___x_4267_);
v___x_4269_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4269_, 0, v_fileName_4251_);
lean_ctor_set(v___x_4269_, 1, v_fileMap_4252_);
lean_ctor_set(v___x_4269_, 2, v___y_4249_);
lean_ctor_set(v___x_4269_, 3, v___x_4268_);
lean_ctor_set(v___x_4269_, 4, v_currNamespace_4253_);
lean_ctor_set(v___x_4269_, 5, v_openDecls_4254_);
lean_ctor_set(v___x_4269_, 6, v_initHeartbeats_4255_);
lean_ctor_set(v___x_4269_, 7, v_maxHeartbeats_4256_);
lean_ctor_set(v___x_4269_, 8, v_quotContext_4257_);
lean_ctor_set(v___x_4269_, 9, v_currMacroScope_4258_);
lean_ctor_set(v___x_4269_, 10, v_cancelTk_x3f_4259_);
lean_ctor_set(v___x_4269_, 11, v_inheritedTraceOptions_4260_);
lean_inc(v_ref_4262_);
lean_inc(v_currRecDepth_4261_);
v___x_4270_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4270_, 0, v___x_4269_);
lean_ctor_set(v___x_4270_, 1, v_currRecDepth_4261_);
lean_ctor_set(v___x_4270_, 2, v_ref_4262_);
lean_ctor_set_uint16(v___x_4270_, sizeof(void*)*3, v___y_4250_);
lean_ctor_set_uint8(v___x_4270_, sizeof(void*)*3 + 2, v_suppressElabErrors_4263_);
lean_ctor_set_uint8(v___x_4270_, sizeof(void*)*3 + 3, v_checkDeprecated_4264_);
lean_ctor_set_uint8(v___x_4270_, sizeof(void*)*3 + 4, v_isRecordingDeps_4265_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___redArg(v___x_4240_, v___x_4241_, v___y_4243_, v___y_4244_, v___x_4270_, v___y_4266_);
v___y_4271_ = _res.v0;
v___y_4272_ = _res.v1;
}
lean_dec_ref_known(v___x_4270_, 3);
struct lean_results_1 _res = {v___y_4271_, v___y_4272_};
return _res;
}
v___jp_4290_:
{
lean_object* v___x_4294_; lean_object* v_env_4295_; lean_object* v_nextMacroScope_4296_; lean_object* v_ngen_4297_; lean_object* v_auxDeclNGen_4298_; lean_object* v_traceState_4299_; lean_object* v_recordedDeps_4300_; lean_object* v_messages_4301_; lean_object* v_infoState_4302_; lean_object* v_snapshotTasks_4303_; lean_object* v___x_4305_; uint8_t v_isShared_4306_; uint8_t v_isSharedCheck_4313_; 
v___x_4294_ = lean_st_ref_take(v___y_4246_);
v_env_4295_ = lean_ctor_get(v___x_4294_, 0);
v_nextMacroScope_4296_ = lean_ctor_get(v___x_4294_, 1);
v_ngen_4297_ = lean_ctor_get(v___x_4294_, 2);
v_auxDeclNGen_4298_ = lean_ctor_get(v___x_4294_, 3);
v_traceState_4299_ = lean_ctor_get(v___x_4294_, 4);
v_recordedDeps_4300_ = lean_ctor_get(v___x_4294_, 6);
v_messages_4301_ = lean_ctor_get(v___x_4294_, 7);
v_infoState_4302_ = lean_ctor_get(v___x_4294_, 8);
v_snapshotTasks_4303_ = lean_ctor_get(v___x_4294_, 9);
v_isSharedCheck_4313_ = !lean_is_exclusive(v___x_4294_);
if (v_isSharedCheck_4313_ == 0)
{
lean_object* v_unused_4314_; 
v_unused_4314_ = lean_ctor_get(v___x_4294_, 5);
lean_dec(v_unused_4314_);
v___x_4305_ = v___x_4294_;
v_isShared_4306_ = v_isSharedCheck_4313_;
goto v_resetjp_4304_;
}
else
{
lean_inc(v_snapshotTasks_4303_);
lean_inc(v_infoState_4302_);
lean_inc(v_messages_4301_);
lean_inc(v_recordedDeps_4300_);
lean_inc(v_traceState_4299_);
lean_inc(v_auxDeclNGen_4298_);
lean_inc(v_ngen_4297_);
lean_inc(v_nextMacroScope_4296_);
lean_inc(v_env_4295_);
lean_dec(v___x_4294_);
v___x_4305_ = lean_box(0);
v_isShared_4306_ = v_isSharedCheck_4313_;
goto v_resetjp_4304_;
}
v_resetjp_4304_:
{
lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4310_; 
v___x_4307_ = l_Lean_Kernel_enableDiag(v_env_4295_, v___y_4293_);
v___x_4308_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1);
if (v_isShared_4306_ == 0)
{
lean_ctor_set(v___x_4305_, 5, v___x_4308_);
lean_ctor_set(v___x_4305_, 0, v___x_4307_);
v___x_4310_ = v___x_4305_;
goto v_reusejp_4309_;
}
else
{
lean_object* v_reuseFailAlloc_4312_; 
v_reuseFailAlloc_4312_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4312_, 0, v___x_4307_);
lean_ctor_set(v_reuseFailAlloc_4312_, 1, v_nextMacroScope_4296_);
lean_ctor_set(v_reuseFailAlloc_4312_, 2, v_ngen_4297_);
lean_ctor_set(v_reuseFailAlloc_4312_, 3, v_auxDeclNGen_4298_);
lean_ctor_set(v_reuseFailAlloc_4312_, 4, v_traceState_4299_);
lean_ctor_set(v_reuseFailAlloc_4312_, 5, v___x_4308_);
lean_ctor_set(v_reuseFailAlloc_4312_, 6, v_recordedDeps_4300_);
lean_ctor_set(v_reuseFailAlloc_4312_, 7, v_messages_4301_);
lean_ctor_set(v_reuseFailAlloc_4312_, 8, v_infoState_4302_);
lean_ctor_set(v_reuseFailAlloc_4312_, 9, v_snapshotTasks_4303_);
v___x_4310_ = v_reuseFailAlloc_4312_;
goto v_reusejp_4309_;
}
v_reusejp_4309_:
{
lean_object* v___x_4311_; 
v___x_4311_ = lean_st_ref_put(v___y_4246_, v___x_4310_);
lean_inc_ref(v_inheritedTraceOptions_4289_);
lean_inc(v_cancelTk_x3f_4288_);
lean_inc(v_currMacroScope_4287_);
lean_inc(v_quotContext_4286_);
lean_inc(v_maxHeartbeats_4285_);
lean_inc(v_initHeartbeats_4284_);
lean_inc(v_openDecls_4283_);
lean_inc(v_currNamespace_4282_);
lean_inc_ref(v_fileMap_4280_);
lean_inc_ref(v_fileName_4279_);
v___y_4249_ = v___y_4291_;
v___y_4250_ = v___y_4292_;
v_fileName_4251_ = v_fileName_4279_;
v_fileMap_4252_ = v_fileMap_4280_;
v_currNamespace_4253_ = v_currNamespace_4282_;
v_openDecls_4254_ = v_openDecls_4283_;
v_initHeartbeats_4255_ = v_initHeartbeats_4284_;
v_maxHeartbeats_4256_ = v_maxHeartbeats_4285_;
v_quotContext_4257_ = v_quotContext_4286_;
v_currMacroScope_4258_ = v_currMacroScope_4287_;
v_cancelTk_x3f_4259_ = v_cancelTk_x3f_4288_;
v_inheritedTraceOptions_4260_ = v_inheritedTraceOptions_4289_;
v_currRecDepth_4261_ = v_currRecDepth_4274_;
v_ref_4262_ = v_ref_4275_;
v_suppressElabErrors_4263_ = v_suppressElabErrors_4276_;
v_checkDeprecated_4264_ = v_checkDeprecated_4277_;
v_isRecordingDeps_4265_ = v_isRecordingDeps_4278_;
v___y_4266_ = v___y_4246_;
goto v___jp_4248_;
}
}
}
v___jp_4315_:
{
uint16_t v___x_4317_; lean_object* v___x_4318_; lean_object* v_env_4319_; uint8_t v___x_4320_; uint16_t v___x_4321_; uint16_t v___x_4322_; uint16_t v___x_4323_; uint8_t v___x_4324_; 
v___x_4317_ = l_Lean_OptionFlags_ofOptions(v___y_4316_);
v___x_4318_ = lean_st_ref_get(v___y_4246_);
v_env_4319_ = lean_ctor_get(v___x_4318_, 0);
lean_inc_ref(v_env_4319_);
lean_dec(v___x_4318_);
v___x_4320_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4319_);
lean_dec_ref(v_env_4319_);
v___x_4321_ = 512;
v___x_4322_ = lean_uint16_land(v___x_4317_, v___x_4321_);
v___x_4323_ = 0;
v___x_4324_ = lean_uint16_dec_eq(v___x_4322_, v___x_4323_);
if (v___x_4324_ == 0)
{
if (v___x_4320_ == 0)
{
v___y_4291_ = v___y_4316_;
v___y_4292_ = v___x_4317_;
v___y_4293_ = v___x_4241_;
goto v___jp_4290_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_4289_);
lean_inc(v_cancelTk_x3f_4288_);
lean_inc(v_currMacroScope_4287_);
lean_inc(v_quotContext_4286_);
lean_inc(v_maxHeartbeats_4285_);
lean_inc(v_initHeartbeats_4284_);
lean_inc(v_openDecls_4283_);
lean_inc(v_currNamespace_4282_);
lean_inc_ref(v_fileMap_4280_);
lean_inc_ref(v_fileName_4279_);
v___y_4249_ = v___y_4316_;
v___y_4250_ = v___x_4317_;
v_fileName_4251_ = v_fileName_4279_;
v_fileMap_4252_ = v_fileMap_4280_;
v_currNamespace_4253_ = v_currNamespace_4282_;
v_openDecls_4254_ = v_openDecls_4283_;
v_initHeartbeats_4255_ = v_initHeartbeats_4284_;
v_maxHeartbeats_4256_ = v_maxHeartbeats_4285_;
v_quotContext_4257_ = v_quotContext_4286_;
v_currMacroScope_4258_ = v_currMacroScope_4287_;
v_cancelTk_x3f_4259_ = v_cancelTk_x3f_4288_;
v_inheritedTraceOptions_4260_ = v_inheritedTraceOptions_4289_;
v_currRecDepth_4261_ = v_currRecDepth_4274_;
v_ref_4262_ = v_ref_4275_;
v_suppressElabErrors_4263_ = v_suppressElabErrors_4276_;
v_checkDeprecated_4264_ = v_checkDeprecated_4277_;
v_isRecordingDeps_4265_ = v_isRecordingDeps_4278_;
v___y_4266_ = v___y_4246_;
goto v___jp_4248_;
}
}
else
{
if (v___x_4320_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_4289_);
lean_inc(v_cancelTk_x3f_4288_);
lean_inc(v_currMacroScope_4287_);
lean_inc(v_quotContext_4286_);
lean_inc(v_maxHeartbeats_4285_);
lean_inc(v_initHeartbeats_4284_);
lean_inc(v_openDecls_4283_);
lean_inc(v_currNamespace_4282_);
lean_inc_ref(v_fileMap_4280_);
lean_inc_ref(v_fileName_4279_);
v___y_4249_ = v___y_4316_;
v___y_4250_ = v___x_4317_;
v_fileName_4251_ = v_fileName_4279_;
v_fileMap_4252_ = v_fileMap_4280_;
v_currNamespace_4253_ = v_currNamespace_4282_;
v_openDecls_4254_ = v_openDecls_4283_;
v_initHeartbeats_4255_ = v_initHeartbeats_4284_;
v_maxHeartbeats_4256_ = v_maxHeartbeats_4285_;
v_quotContext_4257_ = v_quotContext_4286_;
v_currMacroScope_4258_ = v_currMacroScope_4287_;
v_cancelTk_x3f_4259_ = v_cancelTk_x3f_4288_;
v_inheritedTraceOptions_4260_ = v_inheritedTraceOptions_4289_;
v_currRecDepth_4261_ = v_currRecDepth_4274_;
v_ref_4262_ = v_ref_4275_;
v_suppressElabErrors_4263_ = v_suppressElabErrors_4276_;
v_checkDeprecated_4264_ = v_checkDeprecated_4277_;
v_isRecordingDeps_4265_ = v_isRecordingDeps_4278_;
v___y_4266_ = v___y_4246_;
goto v___jp_4248_;
}
else
{
v___y_4291_ = v___y_4316_;
v___y_4292_ = v___x_4317_;
v___y_4293_ = v___x_4242_;
goto v___jp_4290_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkUnfoldEq___lam__2___boxed(lean_object* v___x_4328_, lean_object* v___x_4329_, lean_object* v___x_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_){
_start:
{
uint8_t v___x_9381__boxed_4336_; uint8_t v___x_9382__boxed_4337_; lean_object* v_res_4338_; 
v___x_9381__boxed_4336_ = lean_unbox(v___x_4329_);
v___x_9382__boxed_4337_ = lean_unbox(v___x_4330_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkUnfoldEq___lam__2(v___x_4328_, v___x_9381__boxed_4336_, v___x_9382__boxed_4337_, v___y_4331_, v___y_4332_, v___y_4333_, v___y_4334_);
v_res_4338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4338_, 0, _res.v0);
}
lean_dec(v___y_4334_);
lean_dec_ref(v___y_4333_);
lean_dec(v___y_4332_);
lean_dec_ref(v___y_4331_);
return v_res_4338_;
}
}
static lean_object* _init_l_Lean_Elab_WF_mkUnfoldEq___closed__1(void){
_start:
{
lean_object* v___x_4340_; lean_object* v___x_4341_; 
v___x_4340_ = ((lean_object*)(l_Lean_Elab_WF_mkUnfoldEq___closed__0));
v___x_4341_ = l_Lean_stringToMessageData(v___x_4340_);
return v___x_4341_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkUnfoldEq(lean_object* v_preDef_4342_, lean_object* v_unaryPreDefName_4343_, lean_object* v_wfPreprocessProof_4344_, lean_object* v_a_4345_, lean_object* v_a_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_){
_start:
{
lean_object* v___x_4350_; lean_object* v_env_4351_; lean_object* v_levelParams_4352_; lean_object* v_declName_4353_; lean_object* v_value_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___f_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___f_4361_; uint8_t v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; uint8_t v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___f_4368_; lean_object* v___y_4369_; uint8_t v___y_4370_; 
v___x_4350_ = lean_st_ref_get(v_a_4348_);
v_env_4351_ = lean_ctor_get(v___x_4350_, 0);
lean_inc_ref(v_env_4351_);
lean_dec(v___x_4350_);
v_levelParams_4352_ = lean_ctor_get(v_preDef_4342_, 1);
lean_inc(v_levelParams_4352_);
v_declName_4353_ = lean_ctor_get(v_preDef_4342_, 3);
lean_inc_n(v_declName_4353_, 2);
v_value_4354_ = lean_ctor_get(v_preDef_4342_, 7);
lean_inc_ref(v_value_4354_);
lean_dec_ref(v_preDef_4342_);
v___x_4355_ = l_Lean_Meta_unfoldThmSuffix;
v___x_4356_ = l_Lean_Meta_mkEqLikeNameFor(v_env_4351_, v_declName_4353_, v___x_4355_);
lean_inc(v___x_4356_);
v___f_4357_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_mkUnfoldEq___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4357_, 0, v_levelParams_4352_);
lean_closure_set(v___f_4357_, 1, v_declName_4353_);
lean_closure_set(v___f_4357_, 2, v_wfPreprocessProof_4344_);
lean_closure_set(v___f_4357_, 3, v___x_4356_);
lean_closure_set(v___f_4357_, 4, v_unaryPreDefName_4343_);
v___x_4358_ = lean_obj_once(&l_Lean_Elab_WF_mkUnfoldEq___closed__1, &l_Lean_Elab_WF_mkUnfoldEq___closed__1_once, _init_l_Lean_Elab_WF_mkUnfoldEq___closed__1);
v___x_4359_ = l_Lean_MessageData_ofName(v___x_4356_);
v___x_4360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4360_, 0, v___x_4358_);
lean_ctor_set(v___x_4360_, 1, v___x_4359_);
v___f_4361_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__11), 2, 1);
lean_closure_set(v___f_4361_, 0, v___x_4360_);
v___x_4362_ = 0;
v___x_4363_ = lean_box(v___x_4362_);
v___x_4364_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___boxed), 9, 4);
lean_closure_set(v___x_4364_, 0, lean_box(0));
lean_closure_set(v___x_4364_, 1, v_value_4354_);
lean_closure_set(v___x_4364_, 2, v___f_4357_);
lean_closure_set(v___x_4364_, 3, v___x_4363_);
v___x_4365_ = 1;
v___x_4366_ = lean_box(v___x_4365_);
v___x_4367_ = lean_box(v___x_4362_);
v___f_4368_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_mkUnfoldEq___lam__2___boxed), 8, 3);
lean_closure_set(v___f_4368_, 0, v___x_4364_);
lean_closure_set(v___f_4368_, 1, v___x_4366_);
lean_closure_set(v___f_4368_, 2, v___x_4367_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___f_4368_, v___f_4361_, v_a_4345_, v_a_4346_, v_a_4347_, v_a_4348_);
v___y_4369_ = _res.v0;
v___y_4370_ = _res.v1;
}
if (v___y_4370_ == 0)
{
uint8_t v_tag_4371_; 
v_tag_4371_ = 0;
struct lean_results_1 _res = {v___y_4369_, v_tag_4371_};
return _res;
}
else
{
uint8_t v_tag_4372_; 
v_tag_4372_ = 1;
struct lean_results_1 _res = {v___y_4369_, v_tag_4372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkUnfoldEq___boxed(lean_object* v_preDef_4373_, lean_object* v_unaryPreDefName_4374_, lean_object* v_wfPreprocessProof_4375_, lean_object* v_a_4376_, lean_object* v_a_4377_, lean_object* v_a_4378_, lean_object* v_a_4379_, lean_object* v_a_4380_){
_start:
{
lean_object* v_res_4381_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkUnfoldEq(v_preDef_4373_, v_unaryPreDefName_4374_, v_wfPreprocessProof_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_);
v_res_4381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4381_, 0, _res.v0);
}
lean_dec(v_a_4379_);
lean_dec_ref(v_a_4378_);
lean_dec(v_a_4377_);
lean_dec_ref(v_a_4376_);
return v_res_4381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3(lean_object* v_00_u03b1_4382_, lean_object* v_x_4383_, uint8_t v_when_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___redArg(v_x_4383_, v_when_4384_, v___y_4385_, v___y_4386_, v___y_4387_, v___y_4388_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3___boxed(lean_object* v_00_u03b1_4392_, lean_object* v_x_4393_, lean_object* v_when_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_){
_start:
{
uint8_t v_when_boxed_4400_; lean_object* v_res_4401_; 
v_when_boxed_4400_ = lean_unbox(v_when_4394_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3(v_00_u03b1_4392_, v_x_4393_, v_when_boxed_4400_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
v_res_4401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4401_, 0, _res.v0);
}
lean_dec(v___y_4398_);
lean_dec_ref(v___y_4397_);
lean_dec(v___y_4396_);
lean_dec_ref(v___y_4395_);
return v_res_4401_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__5(lean_object* v_00_u03b2_4402_){
_start:
{
lean_object* v___x_4403_; 
v___x_4403_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__5);
return v___x_4403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3(lean_object* v_00_u03b1_4404_, lean_object* v_x_4405_, uint8_t v_isExporting_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg(v_x_4405_, v_isExporting_4406_, v___y_4407_, v___y_4408_, v___y_4409_, v___y_4410_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___boxed(lean_object* v_00_u03b1_4414_, lean_object* v_x_4415_, lean_object* v_isExporting_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_){
_start:
{
uint8_t v_isExporting_boxed_4422_; lean_object* v_res_4423_; 
v_isExporting_boxed_4422_ = lean_unbox(v_isExporting_4416_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3(v_00_u03b1_4414_, v_x_4415_, v_isExporting_boxed_4422_, v___y_4417_, v___y_4418_, v___y_4419_, v___y_4420_);
v_res_4423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4423_, 0, _res.v0);
}
lean_dec(v___y_4420_);
lean_dec_ref(v___y_4419_);
lean_dec(v___y_4418_);
lean_dec_ref(v___y_4417_);
return v_res_4423_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4_spec__7(lean_object* v_00_u03b2_4424_){
_start:
{
lean_object* v___x_4425_; 
v___x_4425_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2);
return v___x_4425_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4___redArg(){
_start:
{
lean_object* v___x_4427_; 
v___x_4427_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2);
return v___x_4427_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v___dummy_4428_){
_start:
{
lean_object* v_res_4429_; 
v_res_4429_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4___redArg();
return v_res_4429_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3_spec__4(lean_object* v_00_u03b2_4430_){
_start:
{
lean_object* v___x_4431_; 
v___x_4431_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__2);
return v___x_4431_;
}
}
static lean_object* _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4433_; lean_object* v___x_4434_; 
v___x_4433_ = ((lean_object*)(l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__0));
v___x_4434_ = l_Lean_stringToMessageData(v___x_4433_);
return v___x_4434_;
}
}
static lean_object* _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__4(void){
_start:
{
lean_object* v___x_4440_; lean_object* v___x_4441_; 
v___x_4440_ = ((lean_object*)(l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__3));
v___x_4441_ = l_Lean_stringToMessageData(v___x_4440_);
return v___x_4441_;
}
}
static lean_object* _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__6(void){
_start:
{
lean_object* v___x_4443_; lean_object* v___x_4444_; 
v___x_4443_ = ((lean_object*)(l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__5));
v___x_4444_ = l_Lean_stringToMessageData(v___x_4443_);
return v___x_4444_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0(lean_object* v_levelParams_4445_, lean_object* v_declName_4446_, lean_object* v___x_4447_, lean_object* v___x_4448_, lean_object* v___x_4449_, lean_object* v_xs_4450_, lean_object* v_body_4451_, lean_object* v___y_4452_, lean_object* v___y_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_){
_start:
{
lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___y_4464_; uint8_t v___y_4465_; 
v___x_4460_ = lean_box(0);
lean_inc(v_levelParams_4445_);
v___x_4461_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__3(v_levelParams_4445_, v___x_4460_);
v___x_4462_ = l_Lean_mkConst(v_declName_4446_, v___x_4461_);
v___x_4463_ = l_Lean_mkAppN(v___x_4462_, v_xs_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_4463_, v_body_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_);
v___y_4464_ = _res.v0;
v___y_4465_ = _res.v1;
}
if (v___y_4465_ == 0)
{
lean_object* v___x_4466_; lean_object* v___y_4467_; uint8_t v___y_4468_; 
v___x_4466_ = lean_box(0);
lean_inc(v___y_4464_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_4464_, v___x_4466_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_);
v___y_4467_ = _res.v0;
v___y_4468_ = _res.v1;
}
if (v___y_4468_ == 0)
{
lean_object* v___x_4469_; lean_object* v___y_4470_; uint8_t v___y_4471_; 
v___x_4469_ = l_Lean_Expr_mvarId_x21(v___y_4467_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_deltaLHS(v___x_4469_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_);
v___y_4470_ = _res.v0;
v___y_4471_ = _res.v1;
}
if (v___y_4471_ == 0)
{
uint8_t v___x_4472_; uint8_t v___x_4473_; lean_object* v___y_4475_; lean_object* v___y_4476_; lean_object* v___y_4477_; lean_object* v___y_4478_; lean_object* v___x_4511_; lean_object* v___y_4512_; uint8_t v___y_4513_; 
v___x_4472_ = 1;
v___x_4473_ = 0;
v___x_4511_ = ((lean_object*)(l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__2));
lean_inc(v___y_4470_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyConst(v___y_4470_, v___x_4448_, v___x_4511_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_);
v___y_4512_ = _res.v0;
v___y_4513_ = _res.v1;
}
if (v___y_4513_ == 0)
{
uint8_t v___x_4514_; 
v___x_4514_ = l_List_isEmpty___redArg(v___y_4512_);
lean_dec(v___y_4512_);
if (v___x_4514_ == 0)
{
lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; lean_object* v___x_4521_; lean_object* v___x_4522_; 
lean_dec(v___y_4467_);
lean_dec(v___y_4464_);
lean_dec(v___x_4447_);
lean_dec(v_levelParams_4445_);
v___x_4515_ = lean_obj_once(&l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__4, &l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__4_once, _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__4);
v___x_4516_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4516_, 0, v___x_4515_);
lean_ctor_set(v___x_4516_, 1, v___x_4449_);
v___x_4517_ = lean_obj_once(&l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__6, &l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__6_once, _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__6);
v___x_4518_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4518_, 0, v___x_4516_);
lean_ctor_set(v___x_4518_, 1, v___x_4517_);
v___x_4519_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4519_, 0, v___y_4470_);
v___x_4520_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4520_, 0, v___x_4518_);
lean_ctor_set(v___x_4520_, 1, v___x_4519_);
v___x_4521_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__0_spec__0_spec__4___redArg___closed__3);
v___x_4522_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4522_, 0, v___x_4520_);
lean_ctor_set(v___x_4522_, 1, v___x_4521_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_rwFixEq_spec__3___redArg(v___x_4522_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_);
}
else
{
lean_dec(v___y_4470_);
lean_dec_ref(v___x_4449_);
v___y_4475_ = v___y_4452_;
v___y_4476_ = v___y_4453_;
v___y_4477_ = v___y_4454_;
v___y_4478_ = v___y_4455_;
goto v___jp_4474_;
}
}
else
{
uint8_t v_tag_4525_; 
lean_dec(v___y_4470_);
lean_dec(v___y_4467_);
lean_dec(v___y_4464_);
lean_dec_ref(v___x_4449_);
lean_dec(v___x_4447_);
lean_dec(v_levelParams_4445_);
v_tag_4525_ = 1;
struct lean_results_1 _res = {v___y_4512_, v_tag_4525_};
return _res;
}
v___jp_4474_:
{
lean_object* v___y_4479_; uint8_t v___y_4480_; uint8_t v___x_4481_; lean_object* v___y_4482_; uint8_t v___y_4483_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher_spec__6___redArg(v___y_4467_, v___y_4476_);
v___y_4479_ = _res.v0;
v___y_4480_ = _res.v1;
}
v___x_4481_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_4450_, v___y_4464_, v___x_4473_, v___x_4472_, v___x_4472_, v___x_4481_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_);
v___y_4482_ = _res.v0;
v___y_4483_ = _res.v1;
}
if (v___y_4483_ == 0)
{
lean_object* v___y_4484_; uint8_t v___y_4485_; 
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v___y_4482_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_);
v___y_4484_ = _res.v0;
v___y_4485_ = _res.v1;
}
if (v___y_4485_ == 0)
{
lean_object* v___y_4486_; uint8_t v___y_4487_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_4450_, v___y_4479_, v___x_4473_, v___x_4472_, v___x_4473_, v___x_4472_, v___x_4481_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_);
v___y_4486_ = _res.v0;
v___y_4487_ = _res.v1;
}
if (v___y_4487_ == 0)
{
lean_object* v___x_4488_; lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4491_; lean_object* v___y_4492_; uint8_t v___y_4493_; 
lean_inc_n(v___x_4447_, 2);
v___x_4488_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4488_, 0, v___x_4447_);
lean_ctor_set(v___x_4488_, 1, v_levelParams_4445_);
lean_ctor_set(v___x_4488_, 2, v___y_4484_);
v___x_4489_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4489_, 0, v___x_4447_);
lean_ctor_set(v___x_4489_, 1, v___x_4460_);
v___x_4490_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4490_, 0, v___x_4488_);
lean_ctor_set(v___x_4490_, 1, v___y_4486_);
lean_ctor_set(v___x_4490_, 2, v___x_4489_);
v___x_4491_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4491_, 0, v___x_4490_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_4491_, v___x_4473_, v___y_4477_, v___y_4478_);
v___y_4492_ = _res.v0;
v___y_4493_ = _res.v1;
}
if (v___y_4493_ == 0)
{
lean_object* v___y_4494_; uint8_t v___y_4495_; 
lean_dec(v___y_4492_);
lean_inc(v___x_4447_);
{
struct lean_results_1 _res = l_Lean_inferDefEqAttr(v___x_4447_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_);
v___y_4494_ = _res.v0;
v___y_4495_ = _res.v1;
}
if (v___y_4495_ == 0)
{
lean_object* v_toCold_4496_; lean_object* v_options_4497_; uint8_t v_hasTrace_4498_; 
lean_dec(v___y_4494_);
v_toCold_4496_ = lean_ctor_get(v___y_4477_, 0);
v_options_4497_ = lean_ctor_get(v_toCold_4496_, 2);
v_hasTrace_4498_ = lean_ctor_get_uint8(v_options_4497_, sizeof(void*)*1);
if (v_hasTrace_4498_ == 0)
{
lean_dec(v___x_4447_);
goto v___jp_4457_;
}
else
{
lean_object* v_inheritedTraceOptions_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; uint8_t v___x_4502_; 
v_inheritedTraceOptions_4499_ = lean_ctor_get(v_toCold_4496_, 11);
v___x_4500_ = ((lean_object*)(l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__2));
v___x_4501_ = lean_obj_once(&l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5, &l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5_once, _init_l_Lean_Elab_WF_mkUnfoldEq___lam__0___closed__5);
v___x_4502_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4499_, v_options_4497_, v___x_4501_);
if (v___x_4502_ == 0)
{
lean_dec(v___x_4447_);
goto v___jp_4457_;
}
else
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; 
v___x_4503_ = lean_obj_once(&l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__1, &l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__1_once, _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___closed__1);
v___x_4504_ = l_Lean_MessageData_ofConstName(v___x_4447_, v___x_4473_);
v___x_4505_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4505_, 0, v___x_4503_);
lean_ctor_set(v___x_4505_, 1, v___x_4504_);
return l_Lean_addTrace___at___00Lean_Elab_WF_mkUnfoldEq_spec__0(v___x_4500_, v___x_4505_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_);
}
}
}
else
{
lean_dec(v___x_4447_);
struct lean_results_1 _res = {v___y_4494_, v___y_4495_};
return _res;
}
}
else
{
lean_dec(v___x_4447_);
struct lean_results_1 _res = {v___y_4492_, v___y_4493_};
return _res;
}
}
else
{
uint8_t v_tag_4508_; 
lean_dec(v___y_4484_);
lean_dec(v___x_4447_);
lean_dec(v_levelParams_4445_);
v_tag_4508_ = 1;
struct lean_results_1 _res = {v___y_4486_, v_tag_4508_};
return _res;
}
}
else
{
uint8_t v_tag_4509_; 
lean_dec(v___y_4479_);
lean_dec(v___x_4447_);
lean_dec(v_levelParams_4445_);
v_tag_4509_ = 1;
struct lean_results_1 _res = {v___y_4484_, v_tag_4509_};
return _res;
}
}
else
{
uint8_t v_tag_4510_; 
lean_dec(v___y_4479_);
lean_dec(v___x_4447_);
lean_dec(v_levelParams_4445_);
v_tag_4510_ = 1;
struct lean_results_1 _res = {v___y_4482_, v_tag_4510_};
return _res;
}
}
}
else
{
uint8_t v_tag_4526_; 
lean_dec(v___y_4467_);
lean_dec(v___y_4464_);
lean_dec_ref(v___x_4449_);
lean_dec(v___x_4448_);
lean_dec(v___x_4447_);
lean_dec(v_levelParams_4445_);
v_tag_4526_ = 1;
struct lean_results_1 _res = {v___y_4470_, v_tag_4526_};
return _res;
}
}
else
{
uint8_t v_tag_4527_; 
lean_dec(v___y_4464_);
lean_dec_ref(v___x_4449_);
lean_dec(v___x_4448_);
lean_dec(v___x_4447_);
lean_dec(v_levelParams_4445_);
v_tag_4527_ = 1;
struct lean_results_1 _res = {v___y_4467_, v_tag_4527_};
return _res;
}
}
else
{
uint8_t v_tag_4528_; 
lean_dec_ref(v___x_4449_);
lean_dec(v___x_4448_);
lean_dec(v___x_4447_);
lean_dec(v_levelParams_4445_);
v_tag_4528_ = 1;
struct lean_results_1 _res = {v___y_4464_, v_tag_4528_};
return _res;
}
v___jp_4457_:
{
lean_object* v___x_4458_; uint8_t v_tag_4459_; 
v___x_4458_ = lean_box(0);
v_tag_4459_ = 0;
struct lean_results_1 _res = {v___x_4458_, v_tag_4459_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___boxed(lean_object* v_levelParams_4529_, lean_object* v_declName_4530_, lean_object* v___x_4531_, lean_object* v___x_4532_, lean_object* v___x_4533_, lean_object* v_xs_4534_, lean_object* v_body_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_){
_start:
{
lean_object* v_res_4541_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0(v_levelParams_4529_, v_declName_4530_, v___x_4531_, v___x_4532_, v___x_4533_, v_xs_4534_, v_body_4535_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_);
v_res_4541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4541_, 0, _res.v0);
}
lean_dec(v___y_4539_);
lean_dec_ref(v___y_4538_);
lean_dec(v___y_4537_);
lean_dec_ref(v___y_4536_);
lean_dec_ref(v_xs_4534_);
return v_res_4541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__2(lean_object* v_value_4542_, lean_object* v___f_4543_, uint8_t v___x_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_){
_start:
{
uint16_t v___y_4551_; lean_object* v___y_4552_; lean_object* v_fileName_4553_; lean_object* v_fileMap_4554_; lean_object* v_currNamespace_4555_; lean_object* v_openDecls_4556_; lean_object* v_initHeartbeats_4557_; lean_object* v_maxHeartbeats_4558_; lean_object* v_quotContext_4559_; lean_object* v_currMacroScope_4560_; lean_object* v_cancelTk_x3f_4561_; lean_object* v_inheritedTraceOptions_4562_; lean_object* v_currRecDepth_4563_; lean_object* v_ref_4564_; uint8_t v_suppressElabErrors_4565_; uint8_t v_checkDeprecated_4566_; uint8_t v_isRecordingDeps_4567_; lean_object* v___y_4568_; lean_object* v_toCold_4575_; lean_object* v_currRecDepth_4576_; lean_object* v_ref_4577_; uint8_t v_suppressElabErrors_4578_; uint8_t v_checkDeprecated_4579_; uint8_t v_isRecordingDeps_4580_; lean_object* v_fileName_4581_; lean_object* v_fileMap_4582_; lean_object* v_options_4583_; lean_object* v_currNamespace_4584_; lean_object* v_openDecls_4585_; lean_object* v_initHeartbeats_4586_; lean_object* v_maxHeartbeats_4587_; lean_object* v_quotContext_4588_; lean_object* v_currMacroScope_4589_; lean_object* v_cancelTk_x3f_4590_; lean_object* v_inheritedTraceOptions_4591_; uint8_t v___y_4593_; uint16_t v___y_4594_; lean_object* v___y_4595_; lean_object* v___y_4618_; 
v_toCold_4575_ = lean_ctor_get(v___y_4547_, 0);
v_currRecDepth_4576_ = lean_ctor_get(v___y_4547_, 1);
v_ref_4577_ = lean_ctor_get(v___y_4547_, 2);
v_suppressElabErrors_4578_ = lean_ctor_get_uint8(v___y_4547_, sizeof(void*)*3 + 2);
v_checkDeprecated_4579_ = lean_ctor_get_uint8(v___y_4547_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4580_ = lean_ctor_get_uint8(v___y_4547_, sizeof(void*)*3 + 4);
v_fileName_4581_ = lean_ctor_get(v_toCold_4575_, 0);
v_fileMap_4582_ = lean_ctor_get(v_toCold_4575_, 1);
v_options_4583_ = lean_ctor_get(v_toCold_4575_, 2);
v_currNamespace_4584_ = lean_ctor_get(v_toCold_4575_, 4);
v_openDecls_4585_ = lean_ctor_get(v_toCold_4575_, 5);
v_initHeartbeats_4586_ = lean_ctor_get(v_toCold_4575_, 6);
v_maxHeartbeats_4587_ = lean_ctor_get(v_toCold_4575_, 7);
v_quotContext_4588_ = lean_ctor_get(v_toCold_4575_, 8);
v_currMacroScope_4589_ = lean_ctor_get(v_toCold_4575_, 9);
v_cancelTk_x3f_4590_ = lean_ctor_get(v_toCold_4575_, 10);
v_inheritedTraceOptions_4591_ = lean_ctor_get(v_toCold_4575_, 11);
if (v_isRecordingDeps_4580_ == 0)
{
lean_object* v___x_4628_; lean_object* v___x_4629_; 
v___x_4628_ = l_Lean_Meta_tactic_hygienic;
lean_inc_ref(v_options_4583_);
v___x_4629_ = l_Lean_Option_set___at___00Lean_Elab_WF_mkUnfoldEq_spec__4(v_options_4583_, v___x_4628_, v_isRecordingDeps_4580_);
v___y_4618_ = v___x_4629_;
goto v___jp_4617_;
}
else
{
lean_object* v___x_4630_; 
lean_inc_ref(v_options_4583_);
v___x_4630_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_4583_);
v___y_4618_ = v___x_4630_;
goto v___jp_4617_;
}
v___jp_4550_:
{
lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___y_4573_; uint8_t v___y_4574_; 
v___x_4569_ = l_Lean_maxRecDepth;
v___x_4570_ = l_Lean_Option_get___at___00Lean_Elab_WF_mkUnfoldEq_spec__2(v___y_4552_, v___x_4569_);
v___x_4571_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4571_, 0, v_fileName_4553_);
lean_ctor_set(v___x_4571_, 1, v_fileMap_4554_);
lean_ctor_set(v___x_4571_, 2, v___y_4552_);
lean_ctor_set(v___x_4571_, 3, v___x_4570_);
lean_ctor_set(v___x_4571_, 4, v_currNamespace_4555_);
lean_ctor_set(v___x_4571_, 5, v_openDecls_4556_);
lean_ctor_set(v___x_4571_, 6, v_initHeartbeats_4557_);
lean_ctor_set(v___x_4571_, 7, v_maxHeartbeats_4558_);
lean_ctor_set(v___x_4571_, 8, v_quotContext_4559_);
lean_ctor_set(v___x_4571_, 9, v_currMacroScope_4560_);
lean_ctor_set(v___x_4571_, 10, v_cancelTk_x3f_4561_);
lean_ctor_set(v___x_4571_, 11, v_inheritedTraceOptions_4562_);
lean_inc(v_ref_4564_);
lean_inc(v_currRecDepth_4563_);
v___x_4572_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4572_, 0, v___x_4571_);
lean_ctor_set(v___x_4572_, 1, v_currRecDepth_4563_);
lean_ctor_set(v___x_4572_, 2, v_ref_4564_);
lean_ctor_set_uint16(v___x_4572_, sizeof(void*)*3, v___y_4551_);
lean_ctor_set_uint8(v___x_4572_, sizeof(void*)*3 + 2, v_suppressElabErrors_4565_);
lean_ctor_set_uint8(v___x_4572_, sizeof(void*)*3 + 3, v_checkDeprecated_4566_);
lean_ctor_set_uint8(v___x_4572_, sizeof(void*)*3 + 4, v_isRecordingDeps_4567_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_mkUnfoldEq_spec__1___redArg(v_value_4542_, v___f_4543_, v___x_4544_, v___y_4545_, v___y_4546_, v___x_4572_, v___y_4568_);
v___y_4573_ = _res.v0;
v___y_4574_ = _res.v1;
}
lean_dec_ref_known(v___x_4572_, 3);
struct lean_results_1 _res = {v___y_4573_, v___y_4574_};
return _res;
}
v___jp_4592_:
{
lean_object* v___x_4596_; lean_object* v_env_4597_; lean_object* v_nextMacroScope_4598_; lean_object* v_ngen_4599_; lean_object* v_auxDeclNGen_4600_; lean_object* v_traceState_4601_; lean_object* v_recordedDeps_4602_; lean_object* v_messages_4603_; lean_object* v_infoState_4604_; lean_object* v_snapshotTasks_4605_; lean_object* v___x_4607_; uint8_t v_isShared_4608_; uint8_t v_isSharedCheck_4615_; 
v___x_4596_ = lean_st_ref_take(v___y_4548_);
v_env_4597_ = lean_ctor_get(v___x_4596_, 0);
v_nextMacroScope_4598_ = lean_ctor_get(v___x_4596_, 1);
v_ngen_4599_ = lean_ctor_get(v___x_4596_, 2);
v_auxDeclNGen_4600_ = lean_ctor_get(v___x_4596_, 3);
v_traceState_4601_ = lean_ctor_get(v___x_4596_, 4);
v_recordedDeps_4602_ = lean_ctor_get(v___x_4596_, 6);
v_messages_4603_ = lean_ctor_get(v___x_4596_, 7);
v_infoState_4604_ = lean_ctor_get(v___x_4596_, 8);
v_snapshotTasks_4605_ = lean_ctor_get(v___x_4596_, 9);
v_isSharedCheck_4615_ = !lean_is_exclusive(v___x_4596_);
if (v_isSharedCheck_4615_ == 0)
{
lean_object* v_unused_4616_; 
v_unused_4616_ = lean_ctor_get(v___x_4596_, 5);
lean_dec(v_unused_4616_);
v___x_4607_ = v___x_4596_;
v_isShared_4608_ = v_isSharedCheck_4615_;
goto v_resetjp_4606_;
}
else
{
lean_inc(v_snapshotTasks_4605_);
lean_inc(v_infoState_4604_);
lean_inc(v_messages_4603_);
lean_inc(v_recordedDeps_4602_);
lean_inc(v_traceState_4601_);
lean_inc(v_auxDeclNGen_4600_);
lean_inc(v_ngen_4599_);
lean_inc(v_nextMacroScope_4598_);
lean_inc(v_env_4597_);
lean_dec(v___x_4596_);
v___x_4607_ = lean_box(0);
v_isShared_4608_ = v_isSharedCheck_4615_;
goto v_resetjp_4606_;
}
v_resetjp_4606_:
{
lean_object* v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4612_; 
v___x_4609_ = l_Lean_Kernel_enableDiag(v_env_4597_, v___y_4593_);
v___x_4610_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_WF_mkUnfoldEq_spec__3_spec__3___redArg___closed__1);
if (v_isShared_4608_ == 0)
{
lean_ctor_set(v___x_4607_, 5, v___x_4610_);
lean_ctor_set(v___x_4607_, 0, v___x_4609_);
v___x_4612_ = v___x_4607_;
goto v_reusejp_4611_;
}
else
{
lean_object* v_reuseFailAlloc_4614_; 
v_reuseFailAlloc_4614_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4614_, 0, v___x_4609_);
lean_ctor_set(v_reuseFailAlloc_4614_, 1, v_nextMacroScope_4598_);
lean_ctor_set(v_reuseFailAlloc_4614_, 2, v_ngen_4599_);
lean_ctor_set(v_reuseFailAlloc_4614_, 3, v_auxDeclNGen_4600_);
lean_ctor_set(v_reuseFailAlloc_4614_, 4, v_traceState_4601_);
lean_ctor_set(v_reuseFailAlloc_4614_, 5, v___x_4610_);
lean_ctor_set(v_reuseFailAlloc_4614_, 6, v_recordedDeps_4602_);
lean_ctor_set(v_reuseFailAlloc_4614_, 7, v_messages_4603_);
lean_ctor_set(v_reuseFailAlloc_4614_, 8, v_infoState_4604_);
lean_ctor_set(v_reuseFailAlloc_4614_, 9, v_snapshotTasks_4605_);
v___x_4612_ = v_reuseFailAlloc_4614_;
goto v_reusejp_4611_;
}
v_reusejp_4611_:
{
lean_object* v___x_4613_; 
v___x_4613_ = lean_st_ref_put(v___y_4548_, v___x_4612_);
lean_inc_ref(v_inheritedTraceOptions_4591_);
lean_inc(v_cancelTk_x3f_4590_);
lean_inc(v_currMacroScope_4589_);
lean_inc(v_quotContext_4588_);
lean_inc(v_maxHeartbeats_4587_);
lean_inc(v_initHeartbeats_4586_);
lean_inc(v_openDecls_4585_);
lean_inc(v_currNamespace_4584_);
lean_inc_ref(v_fileMap_4582_);
lean_inc_ref(v_fileName_4581_);
v___y_4551_ = v___y_4594_;
v___y_4552_ = v___y_4595_;
v_fileName_4553_ = v_fileName_4581_;
v_fileMap_4554_ = v_fileMap_4582_;
v_currNamespace_4555_ = v_currNamespace_4584_;
v_openDecls_4556_ = v_openDecls_4585_;
v_initHeartbeats_4557_ = v_initHeartbeats_4586_;
v_maxHeartbeats_4558_ = v_maxHeartbeats_4587_;
v_quotContext_4559_ = v_quotContext_4588_;
v_currMacroScope_4560_ = v_currMacroScope_4589_;
v_cancelTk_x3f_4561_ = v_cancelTk_x3f_4590_;
v_inheritedTraceOptions_4562_ = v_inheritedTraceOptions_4591_;
v_currRecDepth_4563_ = v_currRecDepth_4576_;
v_ref_4564_ = v_ref_4577_;
v_suppressElabErrors_4565_ = v_suppressElabErrors_4578_;
v_checkDeprecated_4566_ = v_checkDeprecated_4579_;
v_isRecordingDeps_4567_ = v_isRecordingDeps_4580_;
v___y_4568_ = v___y_4548_;
goto v___jp_4550_;
}
}
}
v___jp_4617_:
{
uint16_t v___x_4619_; lean_object* v___x_4620_; lean_object* v_env_4621_; uint8_t v___x_4622_; uint16_t v___x_4623_; uint16_t v___x_4624_; uint16_t v___x_4625_; uint8_t v___x_4626_; 
v___x_4619_ = l_Lean_OptionFlags_ofOptions(v___y_4618_);
v___x_4620_ = lean_st_ref_get(v___y_4548_);
v_env_4621_ = lean_ctor_get(v___x_4620_, 0);
lean_inc_ref(v_env_4621_);
lean_dec(v___x_4620_);
v___x_4622_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4621_);
lean_dec_ref(v_env_4621_);
v___x_4623_ = 512;
v___x_4624_ = lean_uint16_land(v___x_4619_, v___x_4623_);
v___x_4625_ = 0;
v___x_4626_ = lean_uint16_dec_eq(v___x_4624_, v___x_4625_);
if (v___x_4626_ == 0)
{
if (v___x_4622_ == 0)
{
uint8_t v___x_4627_; 
v___x_4627_ = 1;
v___y_4593_ = v___x_4627_;
v___y_4594_ = v___x_4619_;
v___y_4595_ = v___y_4618_;
goto v___jp_4592_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_4591_);
lean_inc(v_cancelTk_x3f_4590_);
lean_inc(v_currMacroScope_4589_);
lean_inc(v_quotContext_4588_);
lean_inc(v_maxHeartbeats_4587_);
lean_inc(v_initHeartbeats_4586_);
lean_inc(v_openDecls_4585_);
lean_inc(v_currNamespace_4584_);
lean_inc_ref(v_fileMap_4582_);
lean_inc_ref(v_fileName_4581_);
v___y_4551_ = v___x_4619_;
v___y_4552_ = v___y_4618_;
v_fileName_4553_ = v_fileName_4581_;
v_fileMap_4554_ = v_fileMap_4582_;
v_currNamespace_4555_ = v_currNamespace_4584_;
v_openDecls_4556_ = v_openDecls_4585_;
v_initHeartbeats_4557_ = v_initHeartbeats_4586_;
v_maxHeartbeats_4558_ = v_maxHeartbeats_4587_;
v_quotContext_4559_ = v_quotContext_4588_;
v_currMacroScope_4560_ = v_currMacroScope_4589_;
v_cancelTk_x3f_4561_ = v_cancelTk_x3f_4590_;
v_inheritedTraceOptions_4562_ = v_inheritedTraceOptions_4591_;
v_currRecDepth_4563_ = v_currRecDepth_4576_;
v_ref_4564_ = v_ref_4577_;
v_suppressElabErrors_4565_ = v_suppressElabErrors_4578_;
v_checkDeprecated_4566_ = v_checkDeprecated_4579_;
v_isRecordingDeps_4567_ = v_isRecordingDeps_4580_;
v___y_4568_ = v___y_4548_;
goto v___jp_4550_;
}
}
else
{
if (v___x_4622_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_4591_);
lean_inc(v_cancelTk_x3f_4590_);
lean_inc(v_currMacroScope_4589_);
lean_inc(v_quotContext_4588_);
lean_inc(v_maxHeartbeats_4587_);
lean_inc(v_initHeartbeats_4586_);
lean_inc(v_openDecls_4585_);
lean_inc(v_currNamespace_4584_);
lean_inc_ref(v_fileMap_4582_);
lean_inc_ref(v_fileName_4581_);
v___y_4551_ = v___x_4619_;
v___y_4552_ = v___y_4618_;
v_fileName_4553_ = v_fileName_4581_;
v_fileMap_4554_ = v_fileMap_4582_;
v_currNamespace_4555_ = v_currNamespace_4584_;
v_openDecls_4556_ = v_openDecls_4585_;
v_initHeartbeats_4557_ = v_initHeartbeats_4586_;
v_maxHeartbeats_4558_ = v_maxHeartbeats_4587_;
v_quotContext_4559_ = v_quotContext_4588_;
v_currMacroScope_4560_ = v_currMacroScope_4589_;
v_cancelTk_x3f_4561_ = v_cancelTk_x3f_4590_;
v_inheritedTraceOptions_4562_ = v_inheritedTraceOptions_4591_;
v_currRecDepth_4563_ = v_currRecDepth_4576_;
v_ref_4564_ = v_ref_4577_;
v_suppressElabErrors_4565_ = v_suppressElabErrors_4578_;
v_checkDeprecated_4566_ = v_checkDeprecated_4579_;
v_isRecordingDeps_4567_ = v_isRecordingDeps_4580_;
v___y_4568_ = v___y_4548_;
goto v___jp_4550_;
}
else
{
v___y_4593_ = v___x_4544_;
v___y_4594_ = v___x_4619_;
v___y_4595_ = v___y_4618_;
goto v___jp_4592_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__2___boxed(lean_object* v_value_4631_, lean_object* v___f_4632_, lean_object* v___x_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_){
_start:
{
uint8_t v___x_4883__boxed_4639_; lean_object* v_res_4640_; 
v___x_4883__boxed_4639_ = lean_unbox(v___x_4633_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__2(v_value_4631_, v___f_4632_, v___x_4883__boxed_4639_, v___y_4634_, v___y_4635_, v___y_4636_, v___y_4637_);
v_res_4640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4640_, 0, _res.v0);
}
lean_dec(v___y_4637_);
lean_dec_ref(v___y_4636_);
lean_dec(v___y_4635_);
lean_dec_ref(v___y_4634_);
return v_res_4640_;
}
}
static lean_object* _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__1(void){
_start:
{
lean_object* v___x_4642_; lean_object* v___x_4643_; 
v___x_4642_ = ((lean_object*)(l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__0));
v___x_4643_ = l_Lean_stringToMessageData(v___x_4642_);
return v___x_4643_;
}
}
static lean_object* _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__3(void){
_start:
{
lean_object* v___x_4645_; lean_object* v___x_4646_; 
v___x_4645_ = ((lean_object*)(l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__2));
v___x_4646_ = l_Lean_stringToMessageData(v___x_4645_);
return v___x_4646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkBinaryUnfoldEq(lean_object* v_preDef_4647_, lean_object* v_unaryPreDefName_4648_, lean_object* v_a_4649_, lean_object* v_a_4650_, lean_object* v_a_4651_, lean_object* v_a_4652_){
_start:
{
lean_object* v___x_4654_; lean_object* v_env_4655_; lean_object* v_levelParams_4656_; lean_object* v_declName_4657_; lean_object* v_value_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v_env_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___f_4670_; lean_object* v___x_4671_; lean_object* v___f_4672_; uint8_t v___x_4673_; lean_object* v___x_4674_; lean_object* v___f_4675_; lean_object* v___y_4676_; uint8_t v___y_4677_; 
v___x_4654_ = lean_st_ref_get(v_a_4652_);
v_env_4655_ = lean_ctor_get(v___x_4654_, 0);
lean_inc_ref(v_env_4655_);
lean_dec(v___x_4654_);
v_levelParams_4656_ = lean_ctor_get(v_preDef_4647_, 1);
lean_inc(v_levelParams_4656_);
v_declName_4657_ = lean_ctor_get(v_preDef_4647_, 3);
lean_inc_n(v_declName_4657_, 2);
v_value_4658_ = lean_ctor_get(v_preDef_4647_, 7);
lean_inc_ref(v_value_4658_);
lean_dec_ref(v_preDef_4647_);
v___x_4659_ = l_Lean_Meta_unfoldThmSuffix;
v___x_4660_ = l_Lean_Meta_mkEqLikeNameFor(v_env_4655_, v_declName_4657_, v___x_4659_);
v___x_4661_ = lean_st_ref_get(v_a_4652_);
v_env_4662_ = lean_ctor_get(v___x_4661_, 0);
lean_inc_ref(v_env_4662_);
lean_dec(v___x_4661_);
v___x_4663_ = l_Lean_Meta_mkEqLikeNameFor(v_env_4662_, v_unaryPreDefName_4648_, v___x_4659_);
v___x_4664_ = lean_obj_once(&l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__1, &l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__1_once, _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__1);
lean_inc(v___x_4660_);
v___x_4665_ = l_Lean_MessageData_ofName(v___x_4660_);
v___x_4666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4666_, 0, v___x_4664_);
lean_ctor_set(v___x_4666_, 1, v___x_4665_);
v___x_4667_ = lean_obj_once(&l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__3, &l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__3_once, _init_l_Lean_Elab_WF_mkBinaryUnfoldEq___closed__3);
v___x_4668_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4668_, 0, v___x_4666_);
lean_ctor_set(v___x_4668_, 1, v___x_4667_);
lean_inc(v___x_4663_);
v___x_4669_ = l_Lean_MessageData_ofName(v___x_4663_);
lean_inc_ref(v___x_4669_);
v___f_4670_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4670_, 0, v_levelParams_4656_);
lean_closure_set(v___f_4670_, 1, v_declName_4657_);
lean_closure_set(v___f_4670_, 2, v___x_4660_);
lean_closure_set(v___f_4670_, 3, v___x_4663_);
lean_closure_set(v___f_4670_, 4, v___x_4669_);
v___x_4671_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4671_, 0, v___x_4668_);
lean_ctor_set(v___x_4671_, 1, v___x_4669_);
v___f_4672_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_mkMatchArgPusher___lam__11), 2, 1);
lean_closure_set(v___f_4672_, 0, v___x_4671_);
v___x_4673_ = 0;
v___x_4674_ = lean_box(v___x_4673_);
v___f_4675_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_mkBinaryUnfoldEq___lam__2___boxed), 8, 3);
lean_closure_set(v___f_4675_, 0, v_value_4658_);
lean_closure_set(v___f_4675_, 1, v___f_4670_);
lean_closure_set(v___f_4675_, 2, v___x_4674_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___f_4675_, v___f_4672_, v_a_4649_, v_a_4650_, v_a_4651_, v_a_4652_);
v___y_4676_ = _res.v0;
v___y_4677_ = _res.v1;
}
if (v___y_4677_ == 0)
{
uint8_t v_tag_4678_; 
v_tag_4678_ = 0;
struct lean_results_1 _res = {v___y_4676_, v_tag_4678_};
return _res;
}
else
{
uint8_t v_tag_4679_; 
v_tag_4679_ = 1;
struct lean_results_1 _res = {v___y_4676_, v_tag_4679_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq___boxed(lean_object* v_preDef_4680_, lean_object* v_unaryPreDefName_4681_, lean_object* v_a_4682_, lean_object* v_a_4683_, lean_object* v_a_4684_, lean_object* v_a_4685_, lean_object* v_a_4686_){
_start:
{
lean_object* v_res_4687_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkBinaryUnfoldEq(v_preDef_4680_, v_unaryPreDefName_4681_, v_a_4682_, v_a_4683_, v_a_4684_, v_a_4685_);
v_res_4687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4687_, 0, _res.v0);
}
lean_dec(v_a_4685_);
lean_dec_ref(v_a_4684_);
lean_dec(v_a_4683_);
lean_dec_ref(v_a_4682_);
return v_res_4687_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4732_; uint8_t v___x_4733_; lean_object* v___x_4734_; 
v___x_4732_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_));
v___x_4733_ = 0;
v___x_4734_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_4732_, v___x_4733_, v___x_4734_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2____boxed(lean_object* v_a_4737_){
_start:
{
lean_object* v_res_4738_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2_();
v_res_4738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4738_, 0, _res.v0);
}
return v_res_4738_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_EqnsUtils(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Split(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Init_Simproc(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Unfold(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_EqnsUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0____regBuiltin___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_matcherPushArg_declare__19_00___x40_Lean_Elab_PreDefinition_WF_Unfold_300889135____hygCtx___hyg_10____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Unfold_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Unfold_417821031____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_WF_Unfold(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_EqnsUtils(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Split(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Init_Simproc(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_WF_Unfold(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_EqnsUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Unfold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_WF_Unfold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_WF_Unfold(builtin);
}
#ifdef __cplusplus
}
#endif
