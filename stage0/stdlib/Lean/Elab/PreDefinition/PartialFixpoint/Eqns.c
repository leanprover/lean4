// Lean compiler output
// Module: Lean.Elab.PreDefinition.PartialFixpoint.Eqns
// Imports: public import Lean.Elab.PreDefinition.FixedParams import Init.Internal.Order.Basic import Lean.Meta.Tactic.Delta import Lean.Meta.Tactic.Refl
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_TransparencyMode_lt(uint8_t, uint8_t);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Meta_smartUnfolding;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_deltaExpand(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProj(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Expr_projExpr_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_ensureEqnReservedNamesAvailable(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasExposedBody(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedFixedParamPerms_default;
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqLikeNameFor(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_addNoncomputable(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_DefKind_isTheorem(uint8_t);
extern lean_object* l_Lean_Meta_unfoldThmSuffix;
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_tactic_hygienic;
struct lean_results_1 l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_instInhabitedPreDefinition_default;
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Meta_registerGetUnfoldEqnFn(lean_object*);
static const lean_string_object l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__0 = (const lean_object*)&l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__1 = (const lean_object*)&l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__1_value;
static lean_once_cell_t l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__2;
static const lean_array_object l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__3 = (const lean_object*)&l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__3_value;
static lean_once_cell_t l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__4;
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default;
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo;
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "PartialFixpoint"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "eqnInfoExt"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(125, 126, 228, 214, 96, 108, 195, 201)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(200, 154, 190, 235, 71, 53, 215, 0)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpoint_eqnInfoExt;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Order"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fix"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(18, 104, 23, 57, 110, 104, 99, 16)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "lfp_monotone"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(226, 115, 213, 20, 156, 86, 56, 31)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "mkFixEq: unexpected body of `"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__6;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__1(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "z"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 196, 150, 181, 147, 170, 254, 79)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ndrec"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(115, 164, 251, 202, 217, 58, 77, 179)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__5;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__6_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__7_value;
static const lean_array_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__8 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__8_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "lfp_monotone_fix"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__9 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__9_value),LEAN_SCALAR_PTR_LITERAL(178, 113, 187, 250, 69, 106, 19, 81)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "fix_eq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__11 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__11_value),LEAN_SCALAR_PTR_LITERAL(83, 197, 58, 21, 58, 52, 66, 18)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__2(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__1;
static const lean_string_object l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` is not a definition"};
static const lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__2 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__3;
static const lean_string_object l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__4 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__4_value;
static const lean_string_object l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isDefn\?"};
static const lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__5 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__5_value;
static const lean_string_object l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__6 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__6_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_fix_eq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_functional"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__5;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__6;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__7;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_PartialFixpoint_registerEqnsInfo___lam__0(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpoint_registerEqnsInfo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__3(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_PartialFixpoint_registerEqnsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpoint_registerEqnsInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "deltaLHSUntilFix"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(179, 223, 150, 107, 82, 172, 43, 154)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "equality expected"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__3_value)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__4_value)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "rwFixUnder: unexpected expression "};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "p"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__2_value),LEAN_SCALAR_PTR_LITERAL(34, 153, 146, 175, 179, 220, 230, 134)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__3_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__4_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__6;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__7_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateProj!Impl"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__8 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__8_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proj expected"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__9 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__9_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__10;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrFun"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__11 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__11_value),LEAN_SCALAR_PTR_LITERAL(63, 110, 174, 29, 249, 91, 125, 152)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__12 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__12_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Lean.Elab.PreDefinition.PartialFixpoint.Eqns"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 90, .m_capacity = 90, .m_length = 89, .m_data = "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.rwFixEq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__2;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 94, .m_capacity = 94, .m_length = 93, .m_data = "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.rwFixEqWith"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__1;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__2;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "rwFixEqWith"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(21, 245, 144, 142, 29, 56, 3, 70)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__4_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "no application of `"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__6;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "` found"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3_spec__3(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "mkUnfoldEq rfl succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "mkUnfoldEq after rwFixEq:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "mkUnfoldEq after deltaLHS:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "failed to generate unfold theorem for `"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`:\n"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__4_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "partialFixpoint"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__5_value),LEAN_SCALAR_PTR_LITERAL(21, 214, 78, 192, 157, 92, 193, 45)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6_value)} };
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__7_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "mkUnfoldEq start:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__8 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_getUnfoldFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_getUnfoldFor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_getUnfoldFor_x3f___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__4(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_9_ = lean_box(0);
v___x_10_ = l_Lean_Elab_instInhabitedFixedParamPerms_default;
v___x_11_ = ((lean_object*)(l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__3));
v___x_12_ = lean_obj_once(&l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__2, &l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__2_once, _init_l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__2);
v___x_13_ = lean_box(0);
v___x_14_ = lean_box(0);
v___x_15_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_15_, 0, v___x_14_);
lean_ctor_set(v___x_15_, 1, v___x_13_);
lean_ctor_set(v___x_15_, 2, v___x_12_);
lean_ctor_set(v___x_15_, 3, v___x_12_);
lean_ctor_set(v___x_15_, 4, v___x_11_);
lean_ctor_set(v___x_15_, 5, v___x_14_);
lean_ctor_set(v___x_15_, 6, v___x_10_);
lean_ctor_set(v___x_15_, 7, v___x_11_);
lean_ctor_set(v___x_15_, 8, v___x_9_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default(void){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_once(&l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__4, &l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__4_once, _init_l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default___closed__4);
return v___x_16_;
}
}
static lean_object* _init_l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo(void){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default;
return v___x_17_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_(lean_object* v_env_18_, lean_object* v_n_19_, lean_object* v_x_20_){
_start:
{
uint8_t v___x_21_; 
v___x_21_ = l_Lean_Environment_hasExposedBody(v_env_18_, v_n_19_);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object* v_env_22_, lean_object* v_n_23_, lean_object* v_x_24_){
_start:
{
uint8_t v_res_25_; lean_object* v_r_26_; 
v_res_25_ = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_(v_env_22_, v_n_23_, v_x_24_);
lean_dec_ref(v_x_24_);
lean_dec(v_n_23_);
v_r_26_ = lean_box(v_res_25_);
return v_r_26_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_27_, lean_object* v_x_28_){
_start:
{
if (!lean_is_scalar(v_x_28_))
{
lean_object* v_k_29_; lean_object* v_v_30_; lean_object* v_l_31_; lean_object* v_r_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v_k_29_ = lean_ctor_get(v_x_28_, 1);
v_v_30_ = lean_ctor_get(v_x_28_, 2);
v_l_31_ = lean_ctor_get(v_x_28_, 3);
v_r_32_ = lean_ctor_get(v_x_28_, 4);
v___x_33_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_27_, v_l_31_);
lean_inc(v_v_30_);
lean_inc(v_k_29_);
v___x_34_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_34_, 0, v_k_29_);
lean_ctor_set(v___x_34_, 1, v_v_30_);
v___x_35_ = lean_array_push(v___x_33_, v___x_34_);
v_init_27_ = v___x_35_;
v_x_28_ = v_r_32_;
goto _start;
}
else
{
return v_init_27_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_37_, lean_object* v_x_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_37_, v_x_38_);
lean_dec(v_x_38_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_(lean_object* v_env_42_, lean_object* v_s_43_){
_start:
{
lean_object* v___f_44_; lean_object* v___x_45_; lean_object* v_all_46_; lean_object* v___x_47_; lean_object* v_exported_48_; lean_object* v___x_49_; 
v___f_44_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2____boxed), 3, 1);
lean_closure_set(v___f_44_, 0, v_env_42_);
v___x_45_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_));
v_all_46_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v___x_45_, v_s_43_);
v___x_47_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v___f_44_, v_s_43_);
v_exported_48_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v___x_45_, v___x_47_);
lean_dec(v___x_47_);
lean_inc_ref(v_exported_48_);
v___x_49_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_49_, 0, v_exported_48_);
lean_ctor_set(v___x_49_, 1, v_exported_48_);
lean_ctor_set(v___x_49_, 2, v_all_46_);
return v___x_49_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_63_; lean_object* v___x_64_; lean_object* v___x_65_; uint8_t v___x_66_; 
v___f_63_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_));
v___x_64_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_));
v___x_65_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_));
v___x_66_ = 1;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_64_, v___x_65_, v___x_66_, v___f_63_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_();
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0(lean_object* v_init_71_, lean_object* v_t_72_){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_71_, v_t_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_74_, lean_object* v_t_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2__spec__0(v_init_74_, v_t_75_);
lean_dec(v_t_75_);
return v_res_76_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg___lam__0(lean_object* v_k_77_, lean_object* v_b_78_, lean_object* v_c_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
lean_object* v___x_85_; 
lean_inc(v___y_83_);
lean_inc_ref(v___y_82_);
lean_inc(v___y_81_);
lean_inc_ref(v___y_80_);
v___x_85_ = lean_apply_7(v_k_77_, v_b_78_, v_c_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_85_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_85_);
lean_dec_ref(v___x_85_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg___lam__0___boxed(lean_object* v_k_86_, lean_object* v_b_87_, lean_object* v_c_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg___lam__0(v_k_86_, v_b_87_, v_c_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
return v_res_94_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg(lean_object* v_e_95_, lean_object* v_k_96_, uint8_t v_cleanupAnnotations_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v___f_103_; uint8_t v___x_104_; uint8_t v___x_105_; lean_object* v___x_106_; lean_object* v___y_107_; uint8_t v___y_108_; 
v___f_103_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_103_, 0, v_k_96_);
v___x_104_ = 1;
v___x_105_ = 0;
v___x_106_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_95_, v___x_104_, v___x_105_, v___x_104_, v___x_105_, v___x_106_, v___f_103_, v_cleanupAnnotations_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
v___y_107_ = _res.v0;
v___y_108_ = _res.v1;
}
if (v___y_108_ == 0)
{
uint8_t v_tag_109_; 
v_tag_109_ = 0;
struct lean_results_1 _res = {v___y_107_, v_tag_109_};
return _res;
}
else
{
uint8_t v_tag_110_; 
v_tag_110_ = 1;
struct lean_results_1 _res = {v___y_107_, v_tag_110_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg___boxed(lean_object* v_e_111_, lean_object* v_k_112_, lean_object* v_cleanupAnnotations_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_119_; lean_object* v_res_120_; 
v_cleanupAnnotations_boxed_119_ = lean_unbox(v_cleanupAnnotations_113_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg(v_e_111_, v_k_112_, v_cleanupAnnotations_boxed_119_, v___y_114_, v___y_115_, v___y_116_, v___y_117_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec(v___y_115_);
lean_dec_ref(v___y_114_);
return v_res_120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4(lean_object* v_00_u03b1_121_, lean_object* v_e_122_, lean_object* v_k_123_, uint8_t v_cleanupAnnotations_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg(v_e_122_, v_k_123_, v_cleanupAnnotations_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___boxed(lean_object* v_00_u03b1_132_, lean_object* v_e_133_, lean_object* v_k_134_, lean_object* v_cleanupAnnotations_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_141_; lean_object* v_res_142_; 
v_cleanupAnnotations_boxed_141_ = lean_unbox(v_cleanupAnnotations_135_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4(v_00_u03b1_132_, v_e_133_, v_k_134_, v_cleanupAnnotations_boxed_141_, v___y_136_, v___y_137_, v___y_138_, v___y_139_);
v_res_142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_142_, 0, _res.v0);
}
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
return v_res_142_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_143_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_144_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0);
v___x_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg(){
_start:
{
lean_object* v___x_147_; 
v___x_147_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__1);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___boxed(lean_object* v___dummy_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg();
return v_res_149_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0(void){
_start:
{
lean_object* v___x_150_; 
v___x_150_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg();
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6(lean_object* v_00_u03b2_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0);
return v___x_152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___redArg(lean_object* v_thm_153_, lean_object* v___y_154_){
_start:
{
lean_object* v___x_156_; lean_object* v_env_157_; lean_object* v_toConstantVal_158_; lean_object* v_value_159_; lean_object* v_all_160_; lean_object* v_type_167_; uint8_t v___x_168_; 
v___x_156_ = lean_st_ref_get(v___y_154_);
v_env_157_ = lean_ctor_get(v___x_156_, 0);
lean_inc_ref_n(v_env_157_, 2);
lean_dec(v___x_156_);
v_toConstantVal_158_ = lean_ctor_get(v_thm_153_, 0);
v_value_159_ = lean_ctor_get(v_thm_153_, 1);
v_all_160_ = lean_ctor_get(v_thm_153_, 2);
v_type_167_ = lean_ctor_get(v_toConstantVal_158_, 2);
v___x_168_ = l_Lean_Environment_hasUnsafe(v_env_157_, v_type_167_);
if (v___x_168_ == 0)
{
uint8_t v___x_169_; 
v___x_169_ = l_Lean_Environment_hasUnsafe(v_env_157_, v_value_159_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; uint8_t v_tag_171_; 
v___x_170_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_170_, 0, v_thm_153_);
v_tag_171_ = 0;
struct lean_results_1 _res = {v___x_170_, v_tag_171_};
return _res;
}
else
{
lean_inc(v_all_160_);
lean_inc_ref(v_value_159_);
lean_inc_ref(v_toConstantVal_158_);
lean_dec_ref(v_thm_153_);
goto v___jp_161_;
}
}
else
{
lean_inc(v_all_160_);
lean_inc_ref(v_value_159_);
lean_inc_ref(v_toConstantVal_158_);
lean_dec_ref(v_env_157_);
lean_dec_ref(v_thm_153_);
goto v___jp_161_;
}
v___jp_161_:
{
lean_object* v___x_162_; uint8_t v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v_tag_166_; 
v___x_162_ = lean_box(0);
v___x_163_ = 0;
v___x_164_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_164_, 0, v_toConstantVal_158_);
lean_ctor_set(v___x_164_, 1, v_value_159_);
lean_ctor_set(v___x_164_, 2, v___x_162_);
lean_ctor_set(v___x_164_, 3, v_all_160_);
lean_ctor_set_uint8(v___x_164_, sizeof(void*)*4, v___x_163_);
v___x_165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
v_tag_166_ = 0;
struct lean_results_1 _res = {v___x_165_, v_tag_166_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___redArg___boxed(lean_object* v_thm_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
lean_object* v_res_175_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___redArg(v_thm_172_, v___y_173_);
v_res_175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_175_, 0, _res.v0);
}
lean_dec(v___y_173_);
return v_res_175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7(lean_object* v_thm_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_){
_start:
{
return l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___redArg(v_thm_176_, v___y_180_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___boxed(lean_object* v_thm_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
lean_object* v_res_190_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7(v_thm_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_);
v_res_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_190_, 0, _res.v0);
}
lean_dec(v___y_188_);
lean_dec_ref(v___y_187_);
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
return v_res_190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0_spec__0(lean_object* v_msgData_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
lean_object* v___x_197_; lean_object* v_env_198_; uint8_t v___x_199_; lean_object* v_env_200_; lean_object* v___x_201_; lean_object* v_toCold_202_; lean_object* v_mctx_203_; lean_object* v_lctx_204_; lean_object* v_options_205_; lean_object* v___x_206_; lean_object* v___x_207_; uint8_t v_tag_208_; 
v___x_197_ = lean_st_ref_get(v___y_195_);
v_env_198_ = lean_ctor_get(v___x_197_, 0);
lean_inc_ref(v_env_198_);
lean_dec(v___x_197_);
v___x_199_ = 0;
v_env_200_ = l_Lean_Environment_setRecordingDeps(v_env_198_, v___x_199_);
v___x_201_ = lean_st_ref_get(v___y_193_);
v_toCold_202_ = lean_ctor_get(v___y_194_, 0);
v_mctx_203_ = lean_ctor_get(v___x_201_, 0);
lean_inc_ref(v_mctx_203_);
lean_dec(v___x_201_);
v_lctx_204_ = lean_ctor_get(v___y_192_, 2);
v_options_205_ = lean_ctor_get(v_toCold_202_, 2);
lean_inc_ref(v_options_205_);
lean_inc_ref(v_lctx_204_);
v___x_206_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_206_, 0, v_env_200_);
lean_ctor_set(v___x_206_, 1, v_mctx_203_);
lean_ctor_set(v___x_206_, 2, v_lctx_204_);
lean_ctor_set(v___x_206_, 3, v_options_205_);
v___x_207_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_207_, 0, v___x_206_);
lean_ctor_set(v___x_207_, 1, v_msgData_191_);
v_tag_208_ = 0;
struct lean_results_1 _res = {v___x_207_, v_tag_208_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0_spec__0___boxed(lean_object* v_msgData_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_res_215_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0_spec__0(v_msgData_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
v_res_215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_215_, 0, _res.v0);
}
lean_dec(v___y_213_);
lean_dec_ref(v___y_212_);
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
return v_res_215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg(lean_object* v_msg_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_){
_start:
{
lean_object* v_ref_222_; lean_object* v___y_223_; uint8_t v___y_224_; lean_object* v___x_225_; uint8_t v_tag_226_; 
v_ref_222_ = lean_ctor_get(v___y_219_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0_spec__0(v_msg_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_);
v___y_223_ = _res.v0;
v___y_224_ = _res.v1;
}
lean_inc(v_ref_222_);
v___x_225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_225_, 0, v_ref_222_);
lean_ctor_set(v___x_225_, 1, v___y_223_);
v_tag_226_ = 1;
struct lean_results_1 _res = {v___x_225_, v_tag_226_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg___boxed(lean_object* v_msg_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
lean_object* v_res_233_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg(v_msg_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_);
v_res_233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_233_, 0, _res.v0);
}
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
return v_res_233_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__6(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__5));
v___x_247_ = l_Lean_stringToMessageData(v___x_246_);
return v___x_247_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__8(void){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__7));
v___x_250_ = l_Lean_stringToMessageData(v___x_249_);
return v___x_250_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0(lean_object* v_declNameNonRec_251_, lean_object* v_xs_252_, lean_object* v_body_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_277_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2));
v___x_278_ = lean_unsigned_to_nat(4u);
v___x_279_ = l_Lean_Expr_isAppOfArity(v_body_253_, v___x_277_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_280_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4));
v___x_281_ = l_Lean_Expr_isAppOfArity(v_body_253_, v___x_280_, v___x_278_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___y_289_; uint8_t v___y_290_; uint8_t v_tag_291_; 
v___x_282_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__6, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__6);
v___x_283_ = l_Lean_MessageData_ofConstName(v_declNameNonRec_251_, v___x_281_);
v___x_284_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_284_, 0, v___x_282_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
v___x_285_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__8, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__8);
v___x_286_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_286_, 0, v___x_284_);
lean_ctor_set(v___x_286_, 1, v___x_285_);
v___x_287_ = l_Lean_indentExpr(v_body_253_);
v___x_288_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_288_, 0, v___x_286_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg(v___x_288_, v___y_254_, v___y_255_, v___y_256_, v___y_257_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
v_tag_291_ = 1;
struct lean_results_1 _res = {v___y_289_, v_tag_291_};
return _res;
}
else
{
lean_dec(v_declNameNonRec_251_);
goto v___jp_259_;
}
}
else
{
lean_dec(v_declNameNonRec_251_);
goto v___jp_259_;
}
v___jp_259_:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_260_ = l_Lean_Expr_appFn_x21(v_body_253_);
lean_dec_ref(v_body_253_);
v___x_261_ = l_Lean_Expr_appArg_x21(v___x_260_);
lean_dec_ref(v___x_260_);
lean_inc_ref(v___x_261_);
v___x_262_ = lean_infer_type(v___x_261_, v___y_254_, v___y_255_, v___y_256_, v___y_257_);
if (lean_ptr_tag(v___x_262_) == 0)
{
lean_object* v_a_263_; uint8_t v___x_264_; uint8_t v___x_265_; uint8_t v___x_266_; lean_object* v___y_267_; uint8_t v___y_268_; 
v_a_263_ = lean_ctor_get(v___x_262_, 0);
lean_inc(v_a_263_);
lean_dec_ref_known(v___x_262_, 1);
v___x_264_ = 0;
v___x_265_ = 1;
v___x_266_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_252_, v_a_263_, v___x_264_, v___x_265_, v___x_265_, v___x_266_, v___y_254_, v___y_255_, v___y_256_, v___y_257_);
v___y_267_ = _res.v0;
v___y_268_ = _res.v1;
}
if (v___y_268_ == 0)
{
lean_object* v___y_269_; uint8_t v___y_270_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_252_, v___x_261_, v___x_264_, v___x_265_, v___x_264_, v___x_265_, v___x_266_, v___y_254_, v___y_255_, v___y_256_, v___y_257_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
lean_object* v___x_271_; uint8_t v_tag_272_; 
v___x_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_271_, 0, v___y_267_);
lean_ctor_set(v___x_271_, 1, v___y_269_);
v_tag_272_ = 0;
struct lean_results_1 _res = {v___x_271_, v_tag_272_};
return _res;
}
else
{
uint8_t v_tag_273_; 
lean_dec(v___y_267_);
v_tag_273_ = 1;
struct lean_results_1 _res = {v___y_269_, v_tag_273_};
return _res;
}
}
else
{
uint8_t v_tag_274_; 
lean_dec_ref(v___x_261_);
v_tag_274_ = 1;
struct lean_results_1 _res = {v___y_267_, v_tag_274_};
return _res;
}
}
else
{
lean_object* v_a_275_; uint8_t v_tag_276_; 
lean_dec_ref(v___x_261_);
v_a_275_ = lean_ctor_get(v___x_262_, 0);
lean_inc(v_a_275_);
lean_dec_ref_known(v___x_262_, 1);
v_tag_276_ = 1;
struct lean_results_1 _res = {v_a_275_, v_tag_276_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___boxed(lean_object* v_declNameNonRec_292_, lean_object* v_xs_293_, lean_object* v_body_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v_res_300_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0(v_declNameNonRec_292_, v_xs_293_, v_body_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
v_res_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_300_, 0, _res.v0);
}
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec_ref(v_xs_293_);
return v_res_300_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__1(lean_object* v___x_301_, uint8_t v___x_302_, uint8_t v___x_303_, lean_object* v_z_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v___x_310_; lean_object* v___y_311_; uint8_t v___y_312_; 
lean_inc_ref_n(v_z_304_, 2);
v___x_310_ = l_Lean_Expr_app___override(v___x_301_, v_z_304_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_z_304_, v___x_310_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
v___y_311_ = _res.v0;
v___y_312_ = _res.v1;
}
if (v___y_312_ == 0)
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; lean_object* v___y_317_; uint8_t v___y_318_; 
v___x_313_ = lean_unsigned_to_nat(1u);
v___x_314_ = lean_mk_empty_array_with_capacity(v___x_313_);
v___x_315_ = lean_array_push(v___x_314_, v_z_304_);
v___x_316_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_315_, v___y_311_, v___x_302_, v___x_303_, v___x_302_, v___x_303_, v___x_316_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
v___y_317_ = _res.v0;
v___y_318_ = _res.v1;
}
lean_dec_ref(v___x_315_);
struct lean_results_1 _res = {v___y_317_, v___y_318_};
return _res;
}
else
{
lean_dec_ref(v_z_304_);
struct lean_results_1 _res = {v___y_311_, v___y_312_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__1___boxed(lean_object* v___x_319_, lean_object* v___x_320_, lean_object* v___x_321_, lean_object* v_z_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
uint8_t v___x_10770__boxed_328_; uint8_t v___x_10771__boxed_329_; lean_object* v_res_330_; 
v___x_10770__boxed_328_ = lean_unbox(v___x_320_);
v___x_10771__boxed_329_ = lean_unbox(v___x_321_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__1(v___x_319_, v___x_10770__boxed_328_, v___x_10771__boxed_329_, v_z_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v_res_330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_330_, 0, _res.v0);
}
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
return v_res_330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg___lam__0(lean_object* v_k_331_, lean_object* v_b_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_){
_start:
{
lean_object* v___x_338_; 
lean_inc(v___y_336_);
lean_inc_ref(v___y_335_);
lean_inc(v___y_334_);
lean_inc_ref(v___y_333_);
v___x_338_ = lean_apply_6(v_k_331_, v_b_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_338_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_338_);
lean_dec_ref(v___x_338_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg___lam__0___boxed(lean_object* v_k_339_, lean_object* v_b_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v_res_346_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg___lam__0(v_k_339_, v_b_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_);
v_res_346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_346_, 0, _res.v0);
}
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
lean_dec(v___y_342_);
lean_dec_ref(v___y_341_);
return v_res_346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg(lean_object* v_name_347_, uint8_t v_bi_348_, lean_object* v_type_349_, lean_object* v_k_350_, uint8_t v_kind_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
lean_object* v___f_357_; lean_object* v___y_358_; uint8_t v___y_359_; 
v___f_357_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_357_, 0, v_k_350_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_347_, v_bi_348_, v_type_349_, v___f_357_, v_kind_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v___y_358_ = _res.v0;
v___y_359_ = _res.v1;
}
if (v___y_359_ == 0)
{
uint8_t v_tag_360_; 
v_tag_360_ = 0;
struct lean_results_1 _res = {v___y_358_, v_tag_360_};
return _res;
}
else
{
uint8_t v_tag_361_; 
v_tag_361_ = 1;
struct lean_results_1 _res = {v___y_358_, v_tag_361_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg___boxed(lean_object* v_name_362_, lean_object* v_bi_363_, lean_object* v_type_364_, lean_object* v_k_365_, lean_object* v_kind_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
uint8_t v_bi_boxed_372_; uint8_t v_kind_boxed_373_; lean_object* v_res_374_; 
v_bi_boxed_372_ = lean_unbox(v_bi_363_);
v_kind_boxed_373_ = lean_unbox(v_kind_366_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg(v_name_362_, v_bi_boxed_372_, v_type_364_, v_k_365_, v_kind_boxed_373_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
return v_res_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___redArg(lean_object* v_name_375_, lean_object* v_type_376_, lean_object* v_k_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
uint8_t v___x_383_; uint8_t v___x_384_; 
v___x_383_ = 0;
v___x_384_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg(v_name_375_, v___x_383_, v_type_376_, v_k_377_, v___x_384_, v___y_378_, v___y_379_, v___y_380_, v___y_381_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___redArg___boxed(lean_object* v_name_387_, lean_object* v_type_388_, lean_object* v_k_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
lean_object* v_res_395_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___redArg(v_name_387_, v_type_388_, v_k_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_);
v_res_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_395_, 0, _res.v0);
}
lean_dec(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
return v_res_395_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__5(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = lean_unsigned_to_nat(0u);
v___x_405_ = l_Lean_Level_ofNat(v___x_404_);
return v___x_405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2(lean_object* v_declNameNonRec_422_, lean_object* v___x_423_, lean_object* v___x_424_, uint8_t v___x_425_, lean_object* v___x_426_, lean_object* v_xs_427_, lean_object* v_body_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v___x_440_; uint8_t v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___f_444_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_482_; 
lean_inc(v___x_423_);
v___x_434_ = l_Lean_mkConst(v_declNameNonRec_422_, v___x_423_);
v___x_435_ = l_Lean_mkAppN(v___x_434_, v_xs_427_);
v___x_436_ = l_Lean_mkConst(v___x_424_, v___x_423_);
v___x_437_ = l_Lean_mkAppN(v___x_436_, v_xs_427_);
lean_inc_ref(v___x_435_);
lean_inc_ref(v___x_437_);
v___x_438_ = l_Lean_Expr_app___override(v___x_437_, v___x_435_);
v___x_439_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2));
v___x_440_ = l_Lean_Expr_isAppOf(v_body_428_, v___x_439_);
v___x_441_ = 1;
v___x_442_ = lean_box(v___x_425_);
v___x_443_ = lean_box(v___x_441_);
v___f_444_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__1___boxed), 9, 3);
lean_closure_set(v___f_444_, 0, v___x_437_);
lean_closure_set(v___f_444_, 1, v___x_442_);
lean_closure_set(v___f_444_, 2, v___x_443_);
if (v___x_440_ == 0)
{
lean_object* v___x_490_; 
v___x_490_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10));
v___y_482_ = v___x_490_;
goto v___jp_481_;
}
else
{
lean_object* v___x_491_; 
v___x_491_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12));
v___y_482_ = v___x_491_;
goto v___jp_481_;
}
v___jp_445_:
{
lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_448_ = l_Lean_mkAppN(v___y_446_, v___y_447_);
lean_dec_ref(v___y_447_);
lean_inc_ref(v___x_435_);
v___x_449_ = lean_infer_type(v___x_435_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
if (lean_ptr_tag(v___x_449_) == 0)
{
lean_object* v_a_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
v_a_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc_n(v_a_450_, 2);
lean_dec_ref_known(v___x_449_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_450_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v___x_453_; lean_object* v___y_454_; uint8_t v___y_455_; 
v___x_453_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__1));
lean_inc(v_a_450_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___redArg(v___x_453_, v_a_450_, v___f_444_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
v___y_454_ = _res.v0;
v___y_455_ = _res.v1;
}
if (v___y_455_ == 0)
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___y_465_; uint8_t v___y_466_; 
v___x_456_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__4));
v___x_457_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__5, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__5);
v___x_458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_458_, 0, v___y_451_);
lean_ctor_set(v___x_458_, 1, v___x_426_);
lean_inc_ref(v___x_458_);
v___x_459_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_459_, 0, v___x_457_);
lean_ctor_set(v___x_459_, 1, v___x_458_);
v___x_460_ = l_Lean_mkConst(v___x_456_, v___x_459_);
v___x_461_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__7));
v___x_462_ = l_Lean_mkConst(v___x_461_, v___x_458_);
lean_inc_ref(v_body_428_);
lean_inc(v_a_450_);
v___x_463_ = l_Lean_mkAppB(v___x_462_, v_a_450_, v_body_428_);
lean_inc_ref(v___x_435_);
v___x_464_ = l_Lean_mkApp6(v___x_460_, v_a_450_, v_body_428_, v___y_454_, v___x_448_, v___x_435_, v___x_463_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_435_, v___x_438_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
uint8_t v___x_467_; lean_object* v___y_468_; uint8_t v___y_469_; 
v___x_467_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_427_, v___y_465_, v___x_425_, v___x_441_, v___x_441_, v___x_467_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
v___y_468_ = _res.v0;
v___y_469_ = _res.v1;
}
if (v___y_469_ == 0)
{
lean_object* v___y_470_; uint8_t v___y_471_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_427_, v___x_464_, v___x_425_, v___x_441_, v___x_425_, v___x_441_, v___x_467_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
lean_object* v___x_472_; uint8_t v_tag_473_; 
v___x_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_472_, 0, v___y_468_);
lean_ctor_set(v___x_472_, 1, v___y_470_);
v_tag_473_ = 0;
struct lean_results_1 _res = {v___x_472_, v_tag_473_};
return _res;
}
else
{
uint8_t v_tag_474_; 
lean_dec(v___y_468_);
v_tag_474_ = 1;
struct lean_results_1 _res = {v___y_470_, v_tag_474_};
return _res;
}
}
else
{
uint8_t v_tag_475_; 
lean_dec_ref(v___x_464_);
v_tag_475_ = 1;
struct lean_results_1 _res = {v___y_468_, v_tag_475_};
return _res;
}
}
else
{
uint8_t v_tag_476_; 
lean_dec_ref(v___x_464_);
v_tag_476_ = 1;
struct lean_results_1 _res = {v___y_465_, v_tag_476_};
return _res;
}
}
else
{
uint8_t v_tag_477_; 
lean_dec(v___y_451_);
lean_dec(v_a_450_);
lean_dec_ref(v___x_448_);
lean_dec_ref(v___x_438_);
lean_dec_ref(v___x_435_);
lean_dec_ref(v_body_428_);
lean_dec(v___x_426_);
v_tag_477_ = 1;
struct lean_results_1 _res = {v___y_454_, v_tag_477_};
return _res;
}
}
else
{
uint8_t v_tag_478_; 
lean_dec(v_a_450_);
lean_dec_ref(v___x_448_);
lean_dec_ref(v___f_444_);
lean_dec_ref(v___x_438_);
lean_dec_ref(v___x_435_);
lean_dec_ref(v_body_428_);
lean_dec(v___x_426_);
v_tag_478_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_478_};
return _res;
}
}
else
{
lean_object* v_a_479_; uint8_t v_tag_480_; 
lean_dec_ref(v___x_448_);
lean_dec_ref(v___f_444_);
lean_dec_ref(v___x_438_);
lean_dec_ref(v___x_435_);
lean_dec_ref(v_body_428_);
lean_dec(v___x_426_);
v_a_479_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_479_);
lean_dec_ref_known(v___x_449_, 1);
v_tag_480_ = 1;
struct lean_results_1 _res = {v_a_479_, v_tag_480_};
return _res;
}
}
v___jp_481_:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_483_ = l_Lean_Expr_getAppFn(v_body_428_);
v___x_484_ = l_Lean_Expr_constLevels_x21(v___x_483_);
lean_dec_ref(v___x_483_);
lean_inc(v___y_482_);
v___x_485_ = l_Lean_mkConst(v___y_482_, v___x_484_);
v___x_486_ = l_Lean_Expr_isApp(v_body_428_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; 
v___x_487_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__8));
v___y_446_ = v___x_485_;
v___y_447_ = v___x_487_;
goto v___jp_445_;
}
else
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = l_Lean_Expr_getAppNumArgs(v_body_428_);
v___x_489_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_488_, v_body_428_);
lean_dec(v___x_488_);
v___y_446_ = v___x_485_;
v___y_447_ = v___x_489_;
goto v___jp_445_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___boxed(lean_object* v_declNameNonRec_492_, lean_object* v___x_493_, lean_object* v___x_494_, lean_object* v___x_495_, lean_object* v___x_496_, lean_object* v_xs_497_, lean_object* v_body_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
uint8_t v___x_10960__boxed_504_; lean_object* v_res_505_; 
v___x_10960__boxed_504_ = lean_unbox(v___x_495_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2(v_declNameNonRec_492_, v___x_493_, v___x_494_, v___x_10960__boxed_504_, v___x_496_, v_xs_497_, v_body_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
v_res_505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_505_, 0, _res.v0);
}
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec_ref(v_xs_497_);
return v_res_505_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0);
v___x_507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg(){
_start:
{
lean_object* v___x_509_; 
v___x_509_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg___closed__0);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg___boxed(lean_object* v___dummy_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg();
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__2(lean_object* v_a_512_, lean_object* v_a_513_){
_start:
{
if (!lean_is_scalar(v_a_512_))
{
lean_object* v_head_515_; lean_object* v_tail_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_525_; 
v_head_515_ = lean_ctor_get(v_a_512_, 0);
v_tail_516_ = lean_ctor_get(v_a_512_, 1);
v_isSharedCheck_525_ = !lean_is_exclusive(v_a_512_);
if (v_isSharedCheck_525_ == 0)
{
v___x_518_ = v_a_512_;
v_isShared_519_ = v_isSharedCheck_525_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_tail_516_);
lean_inc(v_head_515_);
lean_dec(v_a_512_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_525_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_520_ = l_Lean_mkLevelParam(v_head_515_);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 1, v_a_513_);
lean_ctor_set(v___x_518_, 0, v___x_520_);
v___x_522_ = v___x_518_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_520_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_a_513_);
v___x_522_ = v_reuseFailAlloc_524_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
v_a_512_ = v_tail_516_;
v_a_513_ = v___x_522_;
goto _start;
}
}
}
else
{
lean_object* v___x_514_; 
v___x_514_ = l_List_reverse___redArg(v_a_513_);
return v___x_514_;
}
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_instMonadEIO___redArg();
return v___x_526_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2(lean_object* v_msg_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v_toApplicative_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_600_; 
v___x_537_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__0, &l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__0_once, _init_l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__0);
v___x_538_ = l_StateRefT_x27_instMonad___redArg(v___x_537_);
v_toApplicative_539_ = lean_ctor_get(v___x_538_, 0);
v_isSharedCheck_600_ = !lean_is_exclusive(v___x_538_);
if (v_isSharedCheck_600_ == 0)
{
lean_object* v_unused_601_; 
v_unused_601_ = lean_ctor_get(v___x_538_, 1);
lean_dec(v_unused_601_);
v___x_541_ = v___x_538_;
v_isShared_542_ = v_isSharedCheck_600_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_toApplicative_539_);
lean_dec(v___x_538_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_600_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v_toFunctor_543_; lean_object* v_toSeq_544_; lean_object* v_toSeqLeft_545_; lean_object* v_toSeqRight_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_598_; 
v_toFunctor_543_ = lean_ctor_get(v_toApplicative_539_, 0);
v_toSeq_544_ = lean_ctor_get(v_toApplicative_539_, 2);
v_toSeqLeft_545_ = lean_ctor_get(v_toApplicative_539_, 3);
v_toSeqRight_546_ = lean_ctor_get(v_toApplicative_539_, 4);
v_isSharedCheck_598_ = !lean_is_exclusive(v_toApplicative_539_);
if (v_isSharedCheck_598_ == 0)
{
lean_object* v_unused_599_; 
v_unused_599_ = lean_ctor_get(v_toApplicative_539_, 1);
lean_dec(v_unused_599_);
v___x_548_ = v_toApplicative_539_;
v_isShared_549_ = v_isSharedCheck_598_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_toSeqRight_546_);
lean_inc(v_toSeqLeft_545_);
lean_inc(v_toSeq_544_);
lean_inc(v_toFunctor_543_);
lean_dec(v_toApplicative_539_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_598_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___f_550_; lean_object* v___f_551_; lean_object* v___f_552_; lean_object* v___f_553_; lean_object* v___x_554_; lean_object* v___f_555_; lean_object* v___f_556_; lean_object* v___f_557_; lean_object* v___x_559_; 
v___f_550_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__1));
v___f_551_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__2));
lean_inc_ref(v_toFunctor_543_);
v___f_552_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_552_, 0, v_toFunctor_543_);
v___f_553_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_553_, 0, v_toFunctor_543_);
v___x_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_554_, 0, v___f_552_);
lean_ctor_set(v___x_554_, 1, v___f_553_);
v___f_555_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_555_, 0, v_toSeqRight_546_);
v___f_556_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_556_, 0, v_toSeqLeft_545_);
v___f_557_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_557_, 0, v_toSeq_544_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 4, v___f_555_);
lean_ctor_set(v___x_548_, 3, v___f_556_);
lean_ctor_set(v___x_548_, 2, v___f_557_);
lean_ctor_set(v___x_548_, 1, v___f_550_);
lean_ctor_set(v___x_548_, 0, v___x_554_);
v___x_559_ = v___x_548_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v___x_554_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v___f_550_);
lean_ctor_set(v_reuseFailAlloc_597_, 2, v___f_557_);
lean_ctor_set(v_reuseFailAlloc_597_, 3, v___f_556_);
lean_ctor_set(v_reuseFailAlloc_597_, 4, v___f_555_);
v___x_559_ = v_reuseFailAlloc_597_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
lean_object* v___x_561_; 
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 1, v___f_551_);
lean_ctor_set(v___x_541_, 0, v___x_559_);
v___x_561_ = v___x_541_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v___x_559_);
lean_ctor_set(v_reuseFailAlloc_596_, 1, v___f_551_);
v___x_561_ = v_reuseFailAlloc_596_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
lean_object* v___x_562_; lean_object* v_toApplicative_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_594_; 
v___x_562_ = l_StateRefT_x27_instMonad___redArg(v___x_561_);
v_toApplicative_563_ = lean_ctor_get(v___x_562_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_562_);
if (v_isSharedCheck_594_ == 0)
{
lean_object* v_unused_595_; 
v_unused_595_ = lean_ctor_get(v___x_562_, 1);
lean_dec(v_unused_595_);
v___x_565_ = v___x_562_;
v_isShared_566_ = v_isSharedCheck_594_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_toApplicative_563_);
lean_dec(v___x_562_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_594_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v_toFunctor_567_; lean_object* v_toSeq_568_; lean_object* v_toSeqLeft_569_; lean_object* v_toSeqRight_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_592_; 
v_toFunctor_567_ = lean_ctor_get(v_toApplicative_563_, 0);
v_toSeq_568_ = lean_ctor_get(v_toApplicative_563_, 2);
v_toSeqLeft_569_ = lean_ctor_get(v_toApplicative_563_, 3);
v_toSeqRight_570_ = lean_ctor_get(v_toApplicative_563_, 4);
v_isSharedCheck_592_ = !lean_is_exclusive(v_toApplicative_563_);
if (v_isSharedCheck_592_ == 0)
{
lean_object* v_unused_593_; 
v_unused_593_ = lean_ctor_get(v_toApplicative_563_, 1);
lean_dec(v_unused_593_);
v___x_572_ = v_toApplicative_563_;
v_isShared_573_ = v_isSharedCheck_592_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_toSeqRight_570_);
lean_inc(v_toSeqLeft_569_);
lean_inc(v_toSeq_568_);
lean_inc(v_toFunctor_567_);
lean_dec(v_toApplicative_563_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_592_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___f_574_; lean_object* v___f_575_; lean_object* v___f_576_; lean_object* v___f_577_; lean_object* v___x_578_; lean_object* v___f_579_; lean_object* v___f_580_; lean_object* v___f_581_; lean_object* v___x_583_; 
v___f_574_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__3));
v___f_575_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___closed__4));
lean_inc_ref(v_toFunctor_567_);
v___f_576_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_576_, 0, v_toFunctor_567_);
v___f_577_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_577_, 0, v_toFunctor_567_);
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v___f_576_);
lean_ctor_set(v___x_578_, 1, v___f_577_);
v___f_579_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_579_, 0, v_toSeqRight_570_);
v___f_580_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_580_, 0, v_toSeqLeft_569_);
v___f_581_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_581_, 0, v_toSeq_568_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 4, v___f_579_);
lean_ctor_set(v___x_572_, 3, v___f_580_);
lean_ctor_set(v___x_572_, 2, v___f_581_);
lean_ctor_set(v___x_572_, 1, v___f_574_);
lean_ctor_set(v___x_572_, 0, v___x_578_);
v___x_583_ = v___x_572_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v___f_574_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v___f_581_);
lean_ctor_set(v_reuseFailAlloc_591_, 3, v___f_580_);
lean_ctor_set(v_reuseFailAlloc_591_, 4, v___f_579_);
v___x_583_ = v_reuseFailAlloc_591_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v___x_585_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 1, v___f_575_);
lean_ctor_set(v___x_565_, 0, v___x_583_);
v___x_585_ = v___x_565_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_583_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v___f_575_);
v___x_585_ = v_reuseFailAlloc_590_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_9771__overap_588_; lean_object* v___x_589_; 
v___x_586_ = lean_box(0);
v___x_587_ = l_instInhabitedOfMonad___redArg(v___x_585_, v___x_586_);
v___x_9771__overap_588_ = lean_panic_fn_borrowed(v___x_587_, v_msg_531_);
lean_dec(v___x_587_);
lean_inc(v___y_535_);
lean_inc_ref(v___y_534_);
lean_inc(v___y_533_);
lean_inc_ref(v___y_532_);
v___x_589_ = lean_apply_5(v___x_9771__overap_588_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_589_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_589_);
lean_dec_ref(v___x_589_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2___boxed(lean_object* v_msg_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
lean_object* v_res_608_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2(v_msg_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
v_res_608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_608_, 0, _res.v0);
}
lean_dec(v___y_606_);
lean_dec_ref(v___y_605_);
lean_dec(v___y_604_);
lean_dec_ref(v___y_603_);
return v_res_608_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__1(void){
_start:
{
lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_610_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__0));
v___x_611_ = l_Lean_stringToMessageData(v___x_610_);
return v___x_611_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__3(void){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_613_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__2));
v___x_614_ = l_Lean_stringToMessageData(v___x_613_);
return v___x_614_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__7(void){
_start:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_618_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__6));
v___x_619_ = lean_unsigned_to_nat(11u);
v___x_620_ = lean_unsigned_to_nat(115u);
v___x_621_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__5));
v___x_622_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__4));
v___x_623_ = l_mkPanicMessageWithDecl(v___x_622_, v___x_621_, v___x_620_, v___x_619_, v___x_618_);
return v___x_623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1(lean_object* v_constName_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
lean_object* v___x_639_; lean_object* v_env_640_; uint8_t v___x_641_; lean_object* v___x_642_; 
v___x_639_ = lean_st_ref_get(v___y_628_);
v_env_640_ = lean_ctor_get(v___x_639_, 0);
lean_inc_ref(v_env_640_);
lean_dec(v___x_639_);
v___x_641_ = 0;
v___x_642_ = l_Lean_Environment_findAsync_x3f(v_env_640_, v_constName_624_, v___x_641_);
lean_dec_ref(v_env_640_);
if (lean_obj_tag(v___x_642_) == 1)
{
lean_object* v_val_643_; uint8_t v_kind_644_; 
v_val_643_ = lean_ctor_get(v___x_642_, 0);
lean_inc(v_val_643_);
lean_dec_ref_known(v___x_642_, 1);
v_kind_644_ = lean_ctor_get_uint8(v_val_643_, sizeof(void*)*3);
if (v_kind_644_ == 0)
{
lean_object* v___x_645_; 
v___x_645_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_643_);
if (lean_ptr_tag(v___x_645_) == 1)
{
lean_object* v_val_646_; uint8_t v_tag_647_; 
lean_dec(v_constName_624_);
v_val_646_ = lean_ctor_get(v___x_645_, 0);
lean_inc_ref(v_val_646_);
lean_dec_ref_known(v___x_645_, 1);
v_tag_647_ = 0;
struct lean_results_1 _res = {v_val_646_, v_tag_647_};
return _res;
}
else
{
lean_object* v___x_648_; lean_object* v___y_649_; uint8_t v___y_650_; 
lean_dec_ref(v___x_645_);
v___x_648_ = lean_obj_once(&l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__7, &l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__7_once, _init_l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1_spec__2(v___x_648_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
if (v___y_650_ == 0)
{
if (!lean_is_scalar(v___y_649_))
{
lean_object* v_val_651_; uint8_t v_tag_652_; 
lean_dec(v_constName_624_);
v_val_651_ = lean_ctor_get(v___y_649_, 0);
lean_inc(v_val_651_);
lean_dec_ref_known(v___y_649_, 1);
v_tag_652_ = 0;
struct lean_results_1 _res = {v_val_651_, v_tag_652_};
return _res;
}
else
{
goto v___jp_630_;
}
}
else
{
uint8_t v_tag_653_; 
lean_dec(v_constName_624_);
v_tag_653_ = 1;
struct lean_results_1 _res = {v___y_649_, v_tag_653_};
return _res;
}
}
}
else
{
lean_dec(v_val_643_);
goto v___jp_630_;
}
}
else
{
lean_dec(v___x_642_);
goto v___jp_630_;
}
v___jp_630_:
{
lean_object* v___x_631_; uint8_t v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_631_ = lean_obj_once(&l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__1, &l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__1_once, _init_l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__1);
v___x_632_ = 0;
v___x_633_ = l_Lean_MessageData_ofConstName(v_constName_624_, v___x_632_);
v___x_634_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_634_, 0, v___x_631_);
lean_ctor_set(v___x_634_, 1, v___x_633_);
v___x_635_ = lean_obj_once(&l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__3, &l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__3_once, _init_l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__3);
v___x_636_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_634_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg(v___x_636_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___boxed(lean_object* v_constName_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_){
_start:
{
lean_object* v_res_660_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1(v_constName_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
v_res_660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_660_, 0, _res.v0);
}
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
lean_dec(v___y_656_);
lean_dec_ref(v___y_655_);
return v_res_660_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2(void){
_start:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___redArg___closed__0);
v___x_664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
return v___x_664_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3(void){
_start:
{
lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_665_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2);
v___x_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_665_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
return v___x_666_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4(void){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8___redArg();
return v___x_667_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__5(void){
_start:
{
lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_668_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2);
v___x_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_669_, 0, v___x_668_);
lean_ctor_set(v___x_669_, 1, v___x_668_);
return v___x_669_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__6(void){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2);
v___x_672_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_672_, 0, v___x_671_);
lean_ctor_set(v___x_672_, 1, v___x_671_);
lean_ctor_set(v___x_672_, 2, v___x_670_);
return v___x_672_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__7(void){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0);
v___x_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_674_, 0, v___x_673_);
lean_ctor_set(v___x_674_, 1, v___x_673_);
return v___x_674_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_675_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__6___closed__0);
v___x_676_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__7, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__7_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__7);
v___x_677_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__6, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__6);
v___x_678_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__5, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__5);
v___x_679_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__2);
v___x_680_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4);
v___x_681_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
lean_ctor_set(v___x_681_, 1, v___x_679_);
lean_ctor_set(v___x_681_, 2, v___x_678_);
lean_ctor_set(v___x_681_, 3, v___x_679_);
lean_ctor_set(v___x_681_, 4, v___x_679_);
lean_ctor_set(v___x_681_, 5, v___x_679_);
lean_ctor_set(v___x_681_, 6, v___x_677_);
lean_ctor_set(v___x_681_, 7, v___x_676_);
lean_ctor_set(v___x_681_, 8, v___x_675_);
return v___x_681_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3(lean_object* v_declNameNonRec_682_, lean_object* v___f_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
lean_object* v___x_689_; lean_object* v_env_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v_env_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___y_697_; uint8_t v___y_698_; 
v___x_689_ = lean_st_ref_get(v___y_687_);
v_env_690_ = lean_ctor_get(v___x_689_, 0);
lean_inc_ref(v_env_690_);
lean_dec(v___x_689_);
v___x_691_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__0));
lean_inc_n(v_declNameNonRec_682_, 3);
v___x_692_ = l_Lean_Meta_mkEqLikeNameFor(v_env_690_, v_declNameNonRec_682_, v___x_691_);
v___x_693_ = lean_st_ref_get(v___y_687_);
v_env_694_ = lean_ctor_get(v___x_693_, 0);
lean_inc_ref(v_env_694_);
lean_dec(v___x_693_);
v___x_695_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__1));
v___x_696_ = l_Lean_Meta_mkEqLikeNameFor(v_env_694_, v_declNameNonRec_682_, v___x_695_);
{
struct lean_results_1 _res = l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1(v_declNameNonRec_682_, v___y_684_, v___y_685_, v___y_686_, v___y_687_);
v___y_697_ = _res.v0;
v___y_698_ = _res.v1;
}
if (v___y_698_ == 0)
{
lean_object* v_toConstantVal_699_; lean_object* v_value_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_796_; 
v_toConstantVal_699_ = lean_ctor_get(v___y_697_, 0);
v_value_700_ = lean_ctor_get(v___y_697_, 1);
v_isSharedCheck_796_ = !lean_is_exclusive(v___y_697_);
if (v_isSharedCheck_796_ == 0)
{
lean_object* v_unused_797_; lean_object* v_unused_798_; 
v_unused_797_ = lean_ctor_get(v___y_697_, 3);
lean_dec(v_unused_797_);
v_unused_798_ = lean_ctor_get(v___y_697_, 2);
lean_dec(v_unused_798_);
v___x_702_ = v___y_697_;
v_isShared_703_ = v_isSharedCheck_796_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_value_700_);
lean_inc(v_toConstantVal_699_);
lean_dec(v___y_697_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_796_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v_levelParams_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_793_; 
v_levelParams_704_ = lean_ctor_get(v_toConstantVal_699_, 1);
v_isSharedCheck_793_ = !lean_is_exclusive(v_toConstantVal_699_);
if (v_isSharedCheck_793_ == 0)
{
lean_object* v_unused_794_; lean_object* v_unused_795_; 
v_unused_794_ = lean_ctor_get(v_toConstantVal_699_, 2);
lean_dec(v_unused_794_);
v_unused_795_ = lean_ctor_get(v_toConstantVal_699_, 0);
lean_dec(v_unused_795_);
v___x_706_ = v_toConstantVal_699_;
v_isShared_707_ = v_isSharedCheck_793_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_levelParams_704_);
lean_dec(v_toConstantVal_699_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_793_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v___x_708_; lean_object* v___x_709_; uint8_t v___x_710_; lean_object* v___x_711_; lean_object* v___f_712_; lean_object* v___y_713_; uint8_t v___y_714_; 
v___x_708_ = lean_box(0);
lean_inc(v_levelParams_704_);
v___x_709_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__2(v_levelParams_704_, v___x_708_);
v___x_710_ = 0;
v___x_711_ = lean_box(v___x_710_);
lean_inc(v___x_696_);
v___f_712_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___boxed), 12, 5);
lean_closure_set(v___f_712_, 0, v_declNameNonRec_682_);
lean_closure_set(v___f_712_, 1, v___x_709_);
lean_closure_set(v___f_712_, 2, v___x_696_);
lean_closure_set(v___f_712_, 3, v___x_711_);
lean_closure_set(v___f_712_, 4, v___x_708_);
lean_inc_ref(v_value_700_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg(v_value_700_, v___f_683_, v___x_710_, v___y_684_, v___y_685_, v___y_686_, v___y_687_);
v___y_713_ = _res.v0;
v___y_714_ = _res.v1;
}
if (v___y_714_ == 0)
{
lean_object* v_fst_715_; lean_object* v_snd_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_791_; 
v_fst_715_ = lean_ctor_get(v___y_713_, 0);
v_snd_716_ = lean_ctor_get(v___y_713_, 1);
v_isSharedCheck_791_ = !lean_is_exclusive(v___y_713_);
if (v_isSharedCheck_791_ == 0)
{
v___x_718_ = v___y_713_;
v_isShared_719_ = v_isSharedCheck_791_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_snd_716_);
lean_inc(v_fst_715_);
lean_dec(v___y_713_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_791_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___x_721_; 
lean_inc(v_levelParams_704_);
lean_inc(v___x_696_);
if (v_isShared_707_ == 0)
{
lean_ctor_set(v___x_706_, 2, v_fst_715_);
lean_ctor_set(v___x_706_, 0, v___x_696_);
v___x_721_ = v___x_706_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_levelParams_704_);
lean_ctor_set(v_reuseFailAlloc_790_, 2, v_fst_715_);
v___x_721_ = v_reuseFailAlloc_790_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
lean_object* v___x_722_; uint8_t v___x_723_; lean_object* v___x_725_; 
v___x_722_ = lean_box(1);
v___x_723_ = 1;
lean_inc(v___x_696_);
if (v_isShared_719_ == 0)
{
lean_ctor_set_tag(v___x_718_, 1);
lean_ctor_set(v___x_718_, 1, v___x_708_);
lean_ctor_set(v___x_718_, 0, v___x_696_);
v___x_725_ = v___x_718_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v___x_708_);
v___x_725_ = v_reuseFailAlloc_789_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
lean_object* v___x_727_; 
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 3, v___x_725_);
lean_ctor_set(v___x_702_, 2, v___x_722_);
lean_ctor_set(v___x_702_, 1, v_snd_716_);
lean_ctor_set(v___x_702_, 0, v___x_721_);
v___x_727_ = v___x_702_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_snd_716_);
lean_ctor_set(v_reuseFailAlloc_788_, 2, v___x_722_);
lean_ctor_set(v_reuseFailAlloc_788_, 3, v___x_725_);
v___x_727_ = v_reuseFailAlloc_788_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
lean_object* v___x_728_; lean_object* v___y_729_; uint8_t v___y_730_; 
lean_ctor_set_uint8(v___x_727_, sizeof(void*)*4, v___x_723_);
v___x_728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_728_, 0, v___x_727_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_728_, v___x_710_, v___y_686_, v___y_687_);
v___y_729_ = _res.v0;
v___y_730_ = _res.v1;
}
if (v___y_730_ == 0)
{
lean_object* v___x_731_; lean_object* v_env_732_; lean_object* v_nextMacroScope_733_; lean_object* v_ngen_734_; lean_object* v_auxDeclNGen_735_; lean_object* v_traceState_736_; lean_object* v_recordedDeps_737_; lean_object* v_messages_738_; lean_object* v_infoState_739_; lean_object* v_snapshotTasks_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_785_; 
lean_dec(v___y_729_);
v___x_731_ = lean_st_ref_take(v___y_687_);
v_env_732_ = lean_ctor_get(v___x_731_, 0);
v_nextMacroScope_733_ = lean_ctor_get(v___x_731_, 1);
v_ngen_734_ = lean_ctor_get(v___x_731_, 2);
v_auxDeclNGen_735_ = lean_ctor_get(v___x_731_, 3);
v_traceState_736_ = lean_ctor_get(v___x_731_, 4);
v_recordedDeps_737_ = lean_ctor_get(v___x_731_, 6);
v_messages_738_ = lean_ctor_get(v___x_731_, 7);
v_infoState_739_ = lean_ctor_get(v___x_731_, 8);
v_snapshotTasks_740_ = lean_ctor_get(v___x_731_, 9);
v_isSharedCheck_785_ = !lean_is_exclusive(v___x_731_);
if (v_isSharedCheck_785_ == 0)
{
lean_object* v_unused_786_; 
v_unused_786_ = lean_ctor_get(v___x_731_, 5);
lean_dec(v_unused_786_);
v___x_742_ = v___x_731_;
v_isShared_743_ = v_isSharedCheck_785_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_snapshotTasks_740_);
lean_inc(v_infoState_739_);
lean_inc(v_messages_738_);
lean_inc(v_recordedDeps_737_);
lean_inc(v_traceState_736_);
lean_inc(v_auxDeclNGen_735_);
lean_inc(v_ngen_734_);
lean_inc(v_nextMacroScope_733_);
lean_inc(v_env_732_);
lean_dec(v___x_731_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_785_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_747_; 
v___x_744_ = l_Lean_addNoncomputable(v_env_732_, v___x_696_);
v___x_745_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3);
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 5, v___x_745_);
lean_ctor_set(v___x_742_, 0, v___x_744_);
v___x_747_ = v___x_742_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_nextMacroScope_733_);
lean_ctor_set(v_reuseFailAlloc_784_, 2, v_ngen_734_);
lean_ctor_set(v_reuseFailAlloc_784_, 3, v_auxDeclNGen_735_);
lean_ctor_set(v_reuseFailAlloc_784_, 4, v_traceState_736_);
lean_ctor_set(v_reuseFailAlloc_784_, 5, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_784_, 6, v_recordedDeps_737_);
lean_ctor_set(v_reuseFailAlloc_784_, 7, v_messages_738_);
lean_ctor_set(v_reuseFailAlloc_784_, 8, v_infoState_739_);
lean_ctor_set(v_reuseFailAlloc_784_, 9, v_snapshotTasks_740_);
v___x_747_ = v_reuseFailAlloc_784_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v_mctx_750_; lean_object* v_zetaDeltaFVarIds_751_; lean_object* v_postponed_752_; lean_object* v_diag_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_782_; 
v___x_748_ = lean_st_ref_put(v___y_687_, v___x_747_);
v___x_749_ = lean_st_ref_take(v___y_685_);
v_mctx_750_ = lean_ctor_get(v___x_749_, 0);
v_zetaDeltaFVarIds_751_ = lean_ctor_get(v___x_749_, 2);
v_postponed_752_ = lean_ctor_get(v___x_749_, 3);
v_diag_753_ = lean_ctor_get(v___x_749_, 4);
v_isSharedCheck_782_ = !lean_is_exclusive(v___x_749_);
if (v_isSharedCheck_782_ == 0)
{
lean_object* v_unused_783_; 
v_unused_783_ = lean_ctor_get(v___x_749_, 1);
lean_dec(v_unused_783_);
v___x_755_ = v___x_749_;
v_isShared_756_ = v_isSharedCheck_782_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_diag_753_);
lean_inc(v_postponed_752_);
lean_inc(v_zetaDeltaFVarIds_751_);
lean_inc(v_mctx_750_);
lean_dec(v___x_749_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_782_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v___x_757_; lean_object* v___x_759_; 
v___x_757_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 1, v___x_757_);
v___x_759_ = v___x_755_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_mctx_750_);
lean_ctor_set(v_reuseFailAlloc_781_, 1, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_781_, 2, v_zetaDeltaFVarIds_751_);
lean_ctor_set(v_reuseFailAlloc_781_, 3, v_postponed_752_);
lean_ctor_set(v_reuseFailAlloc_781_, 4, v_diag_753_);
v___x_759_ = v_reuseFailAlloc_781_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; lean_object* v___y_761_; uint8_t v___y_762_; 
v___x_760_ = lean_st_ref_put(v___y_685_, v___x_759_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg(v_value_700_, v___f_712_, v___x_710_, v___y_684_, v___y_685_, v___y_686_, v___y_687_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
if (v___y_762_ == 0)
{
lean_object* v_fst_763_; lean_object* v_snd_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_779_; 
v_fst_763_ = lean_ctor_get(v___y_761_, 0);
v_snd_764_ = lean_ctor_get(v___y_761_, 1);
v_isSharedCheck_779_ = !lean_is_exclusive(v___y_761_);
if (v_isSharedCheck_779_ == 0)
{
v___x_766_ = v___y_761_;
v_isShared_767_ = v_isSharedCheck_779_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_snd_764_);
lean_inc(v_fst_763_);
lean_dec(v___y_761_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_779_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v___x_768_; lean_object* v___x_770_; 
lean_inc_n(v___x_692_, 2);
v___x_768_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_768_, 0, v___x_692_);
lean_ctor_set(v___x_768_, 1, v_levelParams_704_);
lean_ctor_set(v___x_768_, 2, v_fst_763_);
if (v_isShared_767_ == 0)
{
lean_ctor_set_tag(v___x_766_, 1);
lean_ctor_set(v___x_766_, 1, v___x_708_);
lean_ctor_set(v___x_766_, 0, v___x_692_);
v___x_770_ = v___x_766_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v___x_708_);
v___x_770_ = v_reuseFailAlloc_778_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
lean_object* v___x_771_; lean_object* v___y_772_; uint8_t v___y_773_; lean_object* v___y_774_; uint8_t v___y_775_; 
v___x_771_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_771_, 0, v___x_768_);
lean_ctor_set(v___x_771_, 1, v_snd_764_);
lean_ctor_set(v___x_771_, 2, v___x_770_);
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___redArg(v___x_771_, v___y_687_);
v___y_772_ = _res.v0;
v___y_773_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_addDecl(v___y_772_, v___x_710_, v___y_686_, v___y_687_);
v___y_774_ = _res.v0;
v___y_775_ = _res.v1;
}
if (v___y_775_ == 0)
{
uint8_t v_tag_776_; 
lean_dec(v___y_774_);
v_tag_776_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_776_};
return _res;
}
else
{
uint8_t v_tag_777_; 
lean_dec(v___x_692_);
v_tag_777_ = 1;
struct lean_results_1 _res = {v___y_774_, v_tag_777_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_780_; 
lean_dec(v_levelParams_704_);
lean_dec(v___x_692_);
v_tag_780_ = 1;
struct lean_results_1 _res = {v___y_761_, v_tag_780_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_787_; 
lean_dec_ref(v___f_712_);
lean_dec(v_levelParams_704_);
lean_dec_ref(v_value_700_);
lean_dec(v___x_696_);
lean_dec(v___x_692_);
v_tag_787_ = 1;
struct lean_results_1 _res = {v___y_729_, v_tag_787_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_792_; 
lean_dec_ref(v___f_712_);
lean_del_object(v___x_706_);
lean_dec(v_levelParams_704_);
lean_del_object(v___x_702_);
lean_dec_ref(v_value_700_);
lean_dec(v___x_696_);
lean_dec(v___x_692_);
v_tag_792_ = 1;
struct lean_results_1 _res = {v___y_713_, v_tag_792_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_799_; 
lean_dec(v___x_696_);
lean_dec(v___x_692_);
lean_dec_ref(v___f_683_);
lean_dec(v_declNameNonRec_682_);
v_tag_799_ = 1;
struct lean_results_1 _res = {v___y_697_, v_tag_799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___boxed(lean_object* v_declNameNonRec_800_, lean_object* v___f_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_){
_start:
{
lean_object* v_res_807_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3(v_declNameNonRec_800_, v___f_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v___y_805_);
lean_dec_ref(v___y_804_);
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
return v_res_807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___lam__0(lean_object* v___y_808_, uint8_t v_isExporting_809_, lean_object* v___x_810_, lean_object* v___y_811_, lean_object* v___x_812_, lean_object* v_a_x3f_813_){
_start:
{
lean_object* v___x_815_; lean_object* v_env_816_; lean_object* v_nextMacroScope_817_; lean_object* v_ngen_818_; lean_object* v_auxDeclNGen_819_; lean_object* v_traceState_820_; lean_object* v_recordedDeps_821_; lean_object* v_messages_822_; lean_object* v_infoState_823_; lean_object* v_snapshotTasks_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_849_; 
v___x_815_ = lean_st_ref_take(v___y_808_);
v_env_816_ = lean_ctor_get(v___x_815_, 0);
v_nextMacroScope_817_ = lean_ctor_get(v___x_815_, 1);
v_ngen_818_ = lean_ctor_get(v___x_815_, 2);
v_auxDeclNGen_819_ = lean_ctor_get(v___x_815_, 3);
v_traceState_820_ = lean_ctor_get(v___x_815_, 4);
v_recordedDeps_821_ = lean_ctor_get(v___x_815_, 6);
v_messages_822_ = lean_ctor_get(v___x_815_, 7);
v_infoState_823_ = lean_ctor_get(v___x_815_, 8);
v_snapshotTasks_824_ = lean_ctor_get(v___x_815_, 9);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_815_);
if (v_isSharedCheck_849_ == 0)
{
lean_object* v_unused_850_; 
v_unused_850_ = lean_ctor_get(v___x_815_, 5);
lean_dec(v_unused_850_);
v___x_826_ = v___x_815_;
v_isShared_827_ = v_isSharedCheck_849_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_snapshotTasks_824_);
lean_inc(v_infoState_823_);
lean_inc(v_messages_822_);
lean_inc(v_recordedDeps_821_);
lean_inc(v_traceState_820_);
lean_inc(v_auxDeclNGen_819_);
lean_inc(v_ngen_818_);
lean_inc(v_nextMacroScope_817_);
lean_inc(v_env_816_);
lean_dec(v___x_815_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_849_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_828_ = l_Lean_Environment_setExporting(v_env_816_, v_isExporting_809_);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 5, v___x_810_);
lean_ctor_set(v___x_826_, 0, v___x_828_);
v___x_830_ = v___x_826_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v___x_828_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_nextMacroScope_817_);
lean_ctor_set(v_reuseFailAlloc_848_, 2, v_ngen_818_);
lean_ctor_set(v_reuseFailAlloc_848_, 3, v_auxDeclNGen_819_);
lean_ctor_set(v_reuseFailAlloc_848_, 4, v_traceState_820_);
lean_ctor_set(v_reuseFailAlloc_848_, 5, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_848_, 6, v_recordedDeps_821_);
lean_ctor_set(v_reuseFailAlloc_848_, 7, v_messages_822_);
lean_ctor_set(v_reuseFailAlloc_848_, 8, v_infoState_823_);
lean_ctor_set(v_reuseFailAlloc_848_, 9, v_snapshotTasks_824_);
v___x_830_ = v_reuseFailAlloc_848_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v_mctx_833_; lean_object* v_zetaDeltaFVarIds_834_; lean_object* v_postponed_835_; lean_object* v_diag_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_846_; 
v___x_831_ = lean_st_ref_put(v___y_808_, v___x_830_);
v___x_832_ = lean_st_ref_take(v___y_811_);
v_mctx_833_ = lean_ctor_get(v___x_832_, 0);
v_zetaDeltaFVarIds_834_ = lean_ctor_get(v___x_832_, 2);
v_postponed_835_ = lean_ctor_get(v___x_832_, 3);
v_diag_836_ = lean_ctor_get(v___x_832_, 4);
v_isSharedCheck_846_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_846_ == 0)
{
lean_object* v_unused_847_; 
v_unused_847_ = lean_ctor_get(v___x_832_, 1);
lean_dec(v_unused_847_);
v___x_838_ = v___x_832_;
v_isShared_839_ = v_isSharedCheck_846_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_diag_836_);
lean_inc(v_postponed_835_);
lean_inc(v_zetaDeltaFVarIds_834_);
lean_inc(v_mctx_833_);
lean_dec(v___x_832_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_846_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_840_; lean_object* v___x_842_; 
v___x_840_ = lean_box(0);
if (v_isShared_839_ == 0)
{
lean_ctor_set(v___x_838_, 1, v___x_812_);
v___x_842_ = v___x_838_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_mctx_833_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v___x_812_);
lean_ctor_set(v_reuseFailAlloc_845_, 2, v_zetaDeltaFVarIds_834_);
lean_ctor_set(v_reuseFailAlloc_845_, 3, v_postponed_835_);
lean_ctor_set(v_reuseFailAlloc_845_, 4, v_diag_836_);
v___x_842_ = v_reuseFailAlloc_845_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
lean_object* v___x_843_; uint8_t v_tag_844_; 
v___x_843_ = lean_st_ref_put(v___y_811_, v___x_842_);
v_tag_844_ = 0;
struct lean_results_1 _res = {v___x_840_, v_tag_844_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___lam__0___boxed(lean_object* v___y_851_, lean_object* v_isExporting_852_, lean_object* v___x_853_, lean_object* v___y_854_, lean_object* v___x_855_, lean_object* v_a_x3f_856_, lean_object* v___y_857_){
_start:
{
uint8_t v_isExporting_boxed_858_; lean_object* v_res_859_; 
v_isExporting_boxed_858_ = lean_unbox(v_isExporting_852_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___lam__0(v___y_851_, v_isExporting_boxed_858_, v___x_853_, v___y_854_, v___x_855_, v_a_x3f_856_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v_a_x3f_856_);
lean_dec(v___y_854_);
lean_dec(v___y_851_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg(lean_object* v_x_860_, uint8_t v_isExporting_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
lean_object* v___x_867_; lean_object* v_env_868_; lean_object* v___x_869_; uint8_t v_isModule_870_; 
v___x_867_ = lean_st_ref_get(v___y_865_);
v_env_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc_ref(v_env_868_);
lean_dec(v___x_867_);
v___x_869_ = l_Lean_Environment_header(v_env_868_);
v_isModule_870_ = lean_ctor_get_uint8(v___x_869_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_869_);
if (v_isModule_870_ == 0)
{
lean_object* v___x_871_; 
lean_dec_ref(v_env_868_);
lean_inc(v___y_865_);
lean_inc_ref(v___y_864_);
lean_inc(v___y_863_);
lean_inc_ref(v___y_862_);
v___x_871_ = lean_apply_5(v_x_860_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_871_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_871_);
lean_dec_ref(v___x_871_);
return _res;
}
else
{
uint8_t v_isExporting_872_; 
v_isExporting_872_ = lean_ctor_get_uint8(v_env_868_, sizeof(void*)*13);
lean_dec_ref(v_env_868_);
if (v_isExporting_861_ == 0)
{
if (v_isExporting_872_ == 0)
{
lean_object* v___x_927_; 
lean_inc(v___y_865_);
lean_inc_ref(v___y_864_);
lean_inc(v___y_863_);
lean_inc_ref(v___y_862_);
v___x_927_ = lean_apply_5(v_x_860_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_927_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_927_);
lean_dec_ref(v___x_927_);
return _res;
}
else
{
goto v___jp_873_;
}
}
else
{
if (v_isExporting_872_ == 0)
{
goto v___jp_873_;
}
else
{
lean_object* v___x_928_; 
lean_inc(v___y_865_);
lean_inc_ref(v___y_864_);
lean_inc(v___y_863_);
lean_inc_ref(v___y_862_);
v___x_928_ = lean_apply_5(v_x_860_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_928_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_928_);
lean_dec_ref(v___x_928_);
return _res;
}
}
v___jp_873_:
{
lean_object* v___x_874_; lean_object* v_env_875_; lean_object* v_nextMacroScope_876_; lean_object* v_ngen_877_; lean_object* v_auxDeclNGen_878_; lean_object* v_traceState_879_; lean_object* v_recordedDeps_880_; lean_object* v_messages_881_; lean_object* v_infoState_882_; lean_object* v_snapshotTasks_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_925_; 
v___x_874_ = lean_st_ref_take(v___y_865_);
v_env_875_ = lean_ctor_get(v___x_874_, 0);
v_nextMacroScope_876_ = lean_ctor_get(v___x_874_, 1);
v_ngen_877_ = lean_ctor_get(v___x_874_, 2);
v_auxDeclNGen_878_ = lean_ctor_get(v___x_874_, 3);
v_traceState_879_ = lean_ctor_get(v___x_874_, 4);
v_recordedDeps_880_ = lean_ctor_get(v___x_874_, 6);
v_messages_881_ = lean_ctor_get(v___x_874_, 7);
v_infoState_882_ = lean_ctor_get(v___x_874_, 8);
v_snapshotTasks_883_ = lean_ctor_get(v___x_874_, 9);
v_isSharedCheck_925_ = !lean_is_exclusive(v___x_874_);
if (v_isSharedCheck_925_ == 0)
{
lean_object* v_unused_926_; 
v_unused_926_ = lean_ctor_get(v___x_874_, 5);
lean_dec(v_unused_926_);
v___x_885_ = v___x_874_;
v_isShared_886_ = v_isSharedCheck_925_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_snapshotTasks_883_);
lean_inc(v_infoState_882_);
lean_inc(v_messages_881_);
lean_inc(v_recordedDeps_880_);
lean_inc(v_traceState_879_);
lean_inc(v_auxDeclNGen_878_);
lean_inc(v_ngen_877_);
lean_inc(v_nextMacroScope_876_);
lean_inc(v_env_875_);
lean_dec(v___x_874_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_925_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_890_; 
v___x_887_ = l_Lean_Environment_setExporting(v_env_875_, v_isExporting_861_);
v___x_888_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 5, v___x_888_);
lean_ctor_set(v___x_885_, 0, v___x_887_);
v___x_890_ = v___x_885_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_887_);
lean_ctor_set(v_reuseFailAlloc_924_, 1, v_nextMacroScope_876_);
lean_ctor_set(v_reuseFailAlloc_924_, 2, v_ngen_877_);
lean_ctor_set(v_reuseFailAlloc_924_, 3, v_auxDeclNGen_878_);
lean_ctor_set(v_reuseFailAlloc_924_, 4, v_traceState_879_);
lean_ctor_set(v_reuseFailAlloc_924_, 5, v___x_888_);
lean_ctor_set(v_reuseFailAlloc_924_, 6, v_recordedDeps_880_);
lean_ctor_set(v_reuseFailAlloc_924_, 7, v_messages_881_);
lean_ctor_set(v_reuseFailAlloc_924_, 8, v_infoState_882_);
lean_ctor_set(v_reuseFailAlloc_924_, 9, v_snapshotTasks_883_);
v___x_890_ = v_reuseFailAlloc_924_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v_mctx_893_; lean_object* v_zetaDeltaFVarIds_894_; lean_object* v_postponed_895_; lean_object* v_diag_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_922_; 
v___x_891_ = lean_st_ref_put(v___y_865_, v___x_890_);
v___x_892_ = lean_st_ref_take(v___y_863_);
v_mctx_893_ = lean_ctor_get(v___x_892_, 0);
v_zetaDeltaFVarIds_894_ = lean_ctor_get(v___x_892_, 2);
v_postponed_895_ = lean_ctor_get(v___x_892_, 3);
v_diag_896_ = lean_ctor_get(v___x_892_, 4);
v_isSharedCheck_922_ = !lean_is_exclusive(v___x_892_);
if (v_isSharedCheck_922_ == 0)
{
lean_object* v_unused_923_; 
v_unused_923_ = lean_ctor_get(v___x_892_, 1);
lean_dec(v_unused_923_);
v___x_898_ = v___x_892_;
v_isShared_899_ = v_isSharedCheck_922_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_diag_896_);
lean_inc(v_postponed_895_);
lean_inc(v_zetaDeltaFVarIds_894_);
lean_inc(v_mctx_893_);
lean_dec(v___x_892_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_922_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
lean_object* v___x_900_; lean_object* v___x_902_; 
v___x_900_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 1, v___x_900_);
v___x_902_ = v___x_898_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_mctx_893_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v___x_900_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_zetaDeltaFVarIds_894_);
lean_ctor_set(v_reuseFailAlloc_921_, 3, v_postponed_895_);
lean_ctor_set(v_reuseFailAlloc_921_, 4, v_diag_896_);
v___x_902_ = v_reuseFailAlloc_921_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
lean_object* v___x_903_; lean_object* v_r_904_; 
v___x_903_ = lean_st_ref_put(v___y_863_, v___x_902_);
lean_inc(v___y_865_);
lean_inc_ref(v___y_864_);
lean_inc(v___y_863_);
lean_inc_ref(v___y_862_);
v_r_904_ = lean_apply_5(v_x_860_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, lean_box(0));
if (lean_ptr_tag(v_r_904_) == 0)
{
lean_object* v_a_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_915_; 
v_a_905_ = lean_ctor_get(v_r_904_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v_r_904_);
if (v_isSharedCheck_915_ == 0)
{
v___x_907_ = v_r_904_;
v_isShared_908_ = v_isSharedCheck_915_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_a_905_);
lean_dec(v_r_904_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_915_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_910_; 
lean_inc(v_a_905_);
if (v_isShared_908_ == 0)
{
lean_ctor_set_tag(v___x_907_, 1);
v___x_910_ = v___x_907_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_a_905_);
v___x_910_ = v_reuseFailAlloc_914_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
lean_object* v___y_911_; uint8_t v___y_912_; uint8_t v_tag_913_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___lam__0(v___y_865_, v_isExporting_872_, v___x_888_, v___y_863_, v___x_900_, v___x_910_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
lean_dec_ref(v___x_910_);
lean_dec(v___y_911_);
v_tag_913_ = 0;
struct lean_results_1 _res = {v_a_905_, v_tag_913_};
return _res;
}
}
}
else
{
lean_object* v_a_916_; lean_object* v___x_917_; lean_object* v___y_918_; uint8_t v___y_919_; uint8_t v_tag_920_; 
v_a_916_ = lean_ctor_get(v_r_904_, 0);
lean_inc(v_a_916_);
lean_dec_ref_known(v_r_904_, 1);
v___x_917_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___lam__0(v___y_865_, v_isExporting_872_, v___x_888_, v___y_863_, v___x_900_, v___x_917_);
v___y_918_ = _res.v0;
v___y_919_ = _res.v1;
}
lean_dec(v___y_918_);
v_tag_920_ = 1;
struct lean_results_1 _res = {v_a_916_, v_tag_920_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg___boxed(lean_object* v_x_929_, lean_object* v_isExporting_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
uint8_t v_isExporting_boxed_936_; lean_object* v_res_937_; 
v_isExporting_boxed_936_ = lean_unbox(v_isExporting_930_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg(v_x_929_, v_isExporting_boxed_936_, v___y_931_, v___y_932_, v___y_933_, v___y_934_);
v_res_937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_937_, 0, _res.v0);
}
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
return v_res_937_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq(lean_object* v_declNameNonRec_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_){
_start:
{
lean_object* v___f_944_; lean_object* v___f_945_; lean_object* v___x_946_; lean_object* v_env_947_; uint8_t v___x_948_; 
lean_inc_n(v_declNameNonRec_938_, 2);
v___f_944_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___boxed), 8, 1);
lean_closure_set(v___f_944_, 0, v_declNameNonRec_938_);
v___f_945_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___boxed), 7, 2);
lean_closure_set(v___f_945_, 0, v_declNameNonRec_938_);
lean_closure_set(v___f_945_, 1, v___f_944_);
v___x_946_ = lean_st_ref_get(v_a_942_);
v_env_947_ = lean_ctor_get(v___x_946_, 0);
lean_inc_ref(v_env_947_);
lean_dec(v___x_946_);
v___x_948_ = l_Lean_Environment_hasExposedBody(v_env_947_, v_declNameNonRec_938_);
lean_dec(v_declNameNonRec_938_);
return l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg(v___f_945_, v___x_948_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___boxed(lean_object* v_declNameNonRec_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_){
_start:
{
lean_object* v_res_957_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq(v_declNameNonRec_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
v_res_957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_957_, 0, _res.v0);
}
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
return v_res_957_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0(lean_object* v_00_u03b1_958_, lean_object* v_msg_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg(v_msg_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___boxed(lean_object* v_00_u03b1_967_, lean_object* v_msg_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
lean_object* v_res_974_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0(v_00_u03b1_967_, v_msg_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_);
v_res_974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_974_, 0, _res.v0);
}
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
return v_res_974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5(lean_object* v_00_u03b1_975_, lean_object* v_name_976_, uint8_t v_bi_977_, lean_object* v_type_978_, lean_object* v_k_979_, uint8_t v_kind_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___redArg(v_name_976_, v_bi_977_, v_type_978_, v_k_979_, v_kind_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5___boxed(lean_object* v_00_u03b1_988_, lean_object* v_name_989_, lean_object* v_bi_990_, lean_object* v_type_991_, lean_object* v_k_992_, lean_object* v_kind_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
uint8_t v_bi_boxed_999_; uint8_t v_kind_boxed_1000_; lean_object* v_res_1001_; 
v_bi_boxed_999_ = lean_unbox(v_bi_990_);
v_kind_boxed_1000_ = lean_unbox(v_kind_993_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3_spec__5(v_00_u03b1_988_, v_name_989_, v_bi_boxed_999_, v_type_991_, v_k_992_, v_kind_boxed_1000_, v___y_994_, v___y_995_, v___y_996_, v___y_997_);
v_res_1001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1001_, 0, _res.v0);
}
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
return v_res_1001_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3(lean_object* v_00_u03b1_1002_, lean_object* v_name_1003_, lean_object* v_type_1004_, lean_object* v_k_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___redArg(v_name_1003_, v_type_1004_, v_k_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3___boxed(lean_object* v_00_u03b1_1013_, lean_object* v_name_1014_, lean_object* v_type_1015_, lean_object* v_k_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__3(v_00_u03b1_1013_, v_name_1014_, v_type_1015_, v_k_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5_spec__8(lean_object* v_00_u03b2_1023_){
_start:
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5___redArg(){
_start:
{
lean_object* v___x_1026_; 
v___x_1026_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5___redArg___boxed(lean_object* v___dummy_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5___redArg();
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__5(lean_object* v_00_u03b2_1029_){
_start:
{
lean_object* v___x_1030_; 
v___x_1030_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__4);
return v___x_1030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8(lean_object* v_00_u03b1_1031_, lean_object* v_x_1032_, uint8_t v_isExporting_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
return l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___redArg(v_x_1032_, v_isExporting_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8___boxed(lean_object* v_00_u03b1_1041_, lean_object* v_x_1042_, lean_object* v_isExporting_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
uint8_t v_isExporting_boxed_1049_; lean_object* v_res_1050_; 
v_isExporting_boxed_1049_ = lean_unbox(v_isExporting_1043_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__8(v_00_u03b1_1041_, v_x_1042_, v_isExporting_boxed_1049_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
v_res_1050_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1050_, 0, _res.v0);
}
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
return v_res_1050_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_PartialFixpoint_registerEqnsInfo___lam__0(uint8_t v___x_1051_, uint8_t v___x_1052_, uint8_t v_____do__lift_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
if (v_____do__lift_1053_ == 0)
{
uint8_t v_tag_1059_; lean_object* v___x_1060_; 
v_tag_1059_ = 0;
v___x_1060_ = lean_box(v___x_1051_);
struct lean_results_1 _res = {v___x_1060_, v_tag_1059_};
return _res;
}
else
{
uint8_t v_tag_1061_; lean_object* v___x_1062_; 
v_tag_1061_ = 0;
v___x_1062_ = lean_box(v___x_1052_);
struct lean_results_1 _res = {v___x_1062_, v_tag_1061_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpoint_registerEqnsInfo___lam__0___boxed(lean_object* v___x_1063_, lean_object* v___x_1064_, lean_object* v_____do__lift_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
uint8_t v___x_3536__boxed_1071_; uint8_t v___x_3537__boxed_1072_; uint8_t v_____do__lift_3538__boxed_1073_; lean_object* v_res_1074_; 
v___x_3536__boxed_1071_ = lean_unbox(v___x_1063_);
v___x_3537__boxed_1072_ = lean_unbox(v___x_1064_);
v_____do__lift_3538__boxed_1073_ = lean_unbox(v_____do__lift_1065_);
{
struct lean_results_1 _res = l_Lean_Elab_PartialFixpoint_registerEqnsInfo___lam__0(v___x_3536__boxed_1071_, v___x_3537__boxed_1072_, v_____do__lift_3538__boxed_1073_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v_res_1074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1074_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
return v_res_1074_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__2(lean_object* v_as_1075_, size_t v_i_1076_, size_t v_stop_1077_){
_start:
{
uint8_t v___x_1078_; 
v___x_1078_ = lean_usize_dec_eq(v_i_1076_, v_stop_1077_);
if (v___x_1078_ == 0)
{
lean_object* v___x_1079_; uint8_t v_kind_1080_; uint8_t v___x_1081_; 
v___x_1079_ = lean_array_uget_borrowed(v_as_1075_, v_i_1076_);
v_kind_1080_ = lean_ctor_get_uint8(v___x_1079_, sizeof(void*)*9);
v___x_1081_ = l_Lean_Elab_DefKind_isTheorem(v_kind_1080_);
if (v___x_1081_ == 0)
{
uint8_t v___x_1082_; 
v___x_1082_ = 1;
return v___x_1082_;
}
else
{
size_t v___x_1083_; size_t v___x_1084_; 
v___x_1083_ = ((size_t)1ULL);
v___x_1084_ = lean_usize_add(v_i_1076_, v___x_1083_);
v_i_1076_ = v___x_1084_;
goto _start;
}
}
else
{
uint8_t v___x_1086_; 
v___x_1086_ = 0;
return v___x_1086_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__2___boxed(lean_object* v_as_1087_, lean_object* v_i_1088_, lean_object* v_stop_1089_){
_start:
{
size_t v_i_boxed_1090_; size_t v_stop_boxed_1091_; uint8_t v_res_1092_; lean_object* v_r_1093_; 
v_i_boxed_1090_ = lean_unbox_usize(v_i_1088_);
lean_dec(v_i_1088_);
v_stop_boxed_1091_ = lean_unbox_usize(v_stop_1089_);
lean_dec(v_stop_1089_);
v_res_1092_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__2(v_as_1087_, v_i_boxed_1090_, v_stop_boxed_1091_);
lean_dec_ref(v_as_1087_);
v_r_1093_ = lean_box(v_res_1092_);
return v_r_1093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__0(size_t v_sz_1094_, size_t v_i_1095_, lean_object* v_bs_1096_){
_start:
{
uint8_t v___x_1097_; 
v___x_1097_ = lean_usize_dec_lt(v_i_1095_, v_sz_1094_);
if (v___x_1097_ == 0)
{
return v_bs_1096_;
}
else
{
lean_object* v_v_1098_; lean_object* v_declName_1099_; lean_object* v___x_1100_; lean_object* v_bs_x27_1101_; size_t v___x_1102_; size_t v___x_1103_; lean_object* v___x_1104_; 
v_v_1098_ = lean_array_uget_borrowed(v_bs_1096_, v_i_1095_);
v_declName_1099_ = lean_ctor_get(v_v_1098_, 3);
lean_inc(v_declName_1099_);
v___x_1100_ = lean_unsigned_to_nat(0u);
v_bs_x27_1101_ = lean_array_uset(v_bs_1096_, v_i_1095_, v___x_1100_);
v___x_1102_ = ((size_t)1ULL);
v___x_1103_ = lean_usize_add(v_i_1095_, v___x_1102_);
v___x_1104_ = lean_array_uset(v_bs_x27_1101_, v_i_1095_, v_declName_1099_);
v_i_1095_ = v___x_1103_;
v_bs_1096_ = v___x_1104_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__0___boxed(lean_object* v_sz_1106_, lean_object* v_i_1107_, lean_object* v_bs_1108_){
_start:
{
size_t v_sz_boxed_1109_; size_t v_i_boxed_1110_; lean_object* v_res_1111_; 
v_sz_boxed_1109_ = lean_unbox_usize(v_sz_1106_);
lean_dec(v_sz_1106_);
v_i_boxed_1110_ = lean_unbox_usize(v_i_1107_);
lean_dec(v_i_1107_);
v_res_1111_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__0(v_sz_boxed_1109_, v_i_boxed_1110_, v_bs_1108_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__1(lean_object* v___x_1112_, lean_object* v_declNameNonRec_1113_, lean_object* v_fixedParamPerms_1114_, lean_object* v_fixpointType_1115_, lean_object* v_fixEq_x3f_1116_, uint8_t v_a_1117_, lean_object* v_as_1118_, size_t v_i_1119_, size_t v_stop_1120_, lean_object* v_b_1121_){
_start:
{
uint8_t v___x_1122_; 
v___x_1122_ = lean_usize_dec_eq(v_i_1119_, v_stop_1120_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; lean_object* v_levelParams_1124_; lean_object* v_declName_1125_; lean_object* v_type_1126_; lean_object* v_value_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; size_t v___x_1131_; size_t v___x_1132_; 
v___x_1123_ = lean_array_uget_borrowed(v_as_1118_, v_i_1119_);
v_levelParams_1124_ = lean_ctor_get(v___x_1123_, 1);
v_declName_1125_ = lean_ctor_get(v___x_1123_, 3);
v_type_1126_ = lean_ctor_get(v___x_1123_, 6);
v_value_1127_ = lean_ctor_get(v___x_1123_, 7);
v___x_1128_ = l_Lean_Elab_PartialFixpoint_eqnInfoExt;
lean_inc(v_fixEq_x3f_1116_);
lean_inc_ref(v_fixpointType_1115_);
lean_inc_ref(v_fixedParamPerms_1114_);
lean_inc(v_declNameNonRec_1113_);
lean_inc_ref(v___x_1112_);
lean_inc_ref(v_value_1127_);
lean_inc_ref(v_type_1126_);
lean_inc(v_levelParams_1124_);
lean_inc_n(v_declName_1125_, 2);
v___x_1129_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1129_, 0, v_declName_1125_);
lean_ctor_set(v___x_1129_, 1, v_levelParams_1124_);
lean_ctor_set(v___x_1129_, 2, v_type_1126_);
lean_ctor_set(v___x_1129_, 3, v_value_1127_);
lean_ctor_set(v___x_1129_, 4, v___x_1112_);
lean_ctor_set(v___x_1129_, 5, v_declNameNonRec_1113_);
lean_ctor_set(v___x_1129_, 6, v_fixedParamPerms_1114_);
lean_ctor_set(v___x_1129_, 7, v_fixpointType_1115_);
lean_ctor_set(v___x_1129_, 8, v_fixEq_x3f_1116_);
v___x_1130_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_1128_, v_b_1121_, v_declName_1125_, v___x_1129_, v_a_1117_);
v___x_1131_ = ((size_t)1ULL);
v___x_1132_ = lean_usize_add(v_i_1119_, v___x_1131_);
v_i_1119_ = v___x_1132_;
v_b_1121_ = v___x_1130_;
goto _start;
}
else
{
lean_dec(v_fixEq_x3f_1116_);
lean_dec_ref(v_fixpointType_1115_);
lean_dec_ref(v_fixedParamPerms_1114_);
lean_dec(v_declNameNonRec_1113_);
lean_dec_ref(v___x_1112_);
return v_b_1121_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__1___boxed(lean_object* v___x_1134_, lean_object* v_declNameNonRec_1135_, lean_object* v_fixedParamPerms_1136_, lean_object* v_fixpointType_1137_, lean_object* v_fixEq_x3f_1138_, lean_object* v_a_1139_, lean_object* v_as_1140_, lean_object* v_i_1141_, lean_object* v_stop_1142_, lean_object* v_b_1143_){
_start:
{
uint8_t v_a_3597__boxed_1144_; size_t v_i_boxed_1145_; size_t v_stop_boxed_1146_; lean_object* v_res_1147_; 
v_a_3597__boxed_1144_ = lean_unbox(v_a_1139_);
v_i_boxed_1145_ = lean_unbox_usize(v_i_1141_);
lean_dec(v_i_1141_);
v_stop_boxed_1146_ = lean_unbox_usize(v_stop_1142_);
lean_dec(v_stop_1142_);
v_res_1147_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__1(v___x_1134_, v_declNameNonRec_1135_, v_fixedParamPerms_1136_, v_fixpointType_1137_, v_fixEq_x3f_1138_, v_a_3597__boxed_1144_, v_as_1140_, v_i_boxed_1145_, v_stop_boxed_1146_, v_b_1143_);
lean_dec_ref(v_as_1140_);
return v_res_1147_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___redArg(lean_object* v_as_1148_, size_t v_i_1149_, size_t v_stop_1150_, lean_object* v_b_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
uint8_t v___x_1155_; 
v___x_1155_ = lean_usize_dec_eq(v_i_1149_, v_stop_1150_);
if (v___x_1155_ == 0)
{
lean_object* v___x_1156_; lean_object* v_declName_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; 
v___x_1156_ = lean_array_uget_borrowed(v_as_1148_, v_i_1149_);
v_declName_1157_ = lean_ctor_get(v___x_1156_, 3);
lean_inc(v_declName_1157_);
{
struct lean_results_1 _res = l_Lean_Meta_ensureEqnReservedNamesAvailable(v_declName_1157_, v___y_1152_, v___y_1153_);
v___y_1158_ = _res.v0;
v___y_1159_ = _res.v1;
}
if (v___y_1159_ == 0)
{
size_t v___x_1160_; size_t v___x_1161_; 
v___x_1160_ = ((size_t)1ULL);
v___x_1161_ = lean_usize_add(v_i_1149_, v___x_1160_);
v_i_1149_ = v___x_1161_;
v_b_1151_ = v___y_1158_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1158_, v___y_1159_};
return _res;
}
}
else
{
uint8_t v_tag_1164_; 
v_tag_1164_ = 0;
struct lean_results_1 _res = {v_b_1151_, v_tag_1164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___redArg___boxed(lean_object* v_as_1165_, lean_object* v_i_1166_, lean_object* v_stop_1167_, lean_object* v_b_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
size_t v_i_boxed_1172_; size_t v_stop_boxed_1173_; lean_object* v_res_1174_; 
v_i_boxed_1172_ = lean_unbox_usize(v_i_1166_);
lean_dec(v_i_1166_);
v_stop_boxed_1173_ = lean_unbox_usize(v_stop_1167_);
lean_dec(v_stop_1167_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___redArg(v_as_1165_, v_i_boxed_1172_, v_stop_boxed_1173_, v_b_1168_, v___y_1169_, v___y_1170_);
v_res_1174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1174_, 0, _res.v0);
}
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec_ref(v_as_1165_);
return v_res_1174_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__3(uint8_t v___x_1175_, lean_object* v_as_1176_, size_t v_i_1177_, size_t v_stop_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
uint8_t v___x_1189_; 
v___x_1189_ = lean_usize_dec_eq(v_i_1177_, v_stop_1178_);
if (v___x_1189_ == 0)
{
lean_object* v___x_1190_; lean_object* v_type_1191_; uint8_t v___x_1192_; lean_object* v___y_1193_; uint8_t v___y_1194_; 
v___x_1190_ = lean_array_uget_borrowed(v_as_1176_, v_i_1177_);
v_type_1191_ = lean_ctor_get(v___x_1190_, 6);
v___x_1192_ = 1;
lean_inc_ref(v_type_1191_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_1191_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
v___y_1193_ = _res.v0;
v___y_1194_ = _res.v1;
}
if (v___y_1194_ == 0)
{
uint8_t v___x_1195_; 
v___x_1195_ = lean_unbox(v___y_1193_);
lean_dec(v___y_1193_);
if (v___x_1195_ == 0)
{
if (v___x_1175_ == 0)
{
goto v___jp_1184_;
}
else
{
uint8_t v_tag_1196_; lean_object* v___x_1197_; 
v_tag_1196_ = 0;
v___x_1197_ = lean_box(v___x_1192_);
struct lean_results_1 _res = {v___x_1197_, v_tag_1196_};
return _res;
}
}
else
{
goto v___jp_1184_;
}
}
else
{
struct lean_results_1 _res = {v___y_1193_, v___y_1194_};
return _res;
}
}
else
{
uint8_t v___x_1198_; uint8_t v_tag_1199_; lean_object* v___x_1200_; 
v___x_1198_ = 0;
v_tag_1199_ = 0;
v___x_1200_ = lean_box(v___x_1198_);
struct lean_results_1 _res = {v___x_1200_, v_tag_1199_};
return _res;
}
v___jp_1184_:
{
size_t v___x_1185_; size_t v___x_1186_; 
v___x_1185_ = ((size_t)1ULL);
v___x_1186_ = lean_usize_add(v_i_1177_, v___x_1185_);
v_i_1177_ = v___x_1186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__3___boxed(lean_object* v___x_1201_, lean_object* v_as_1202_, lean_object* v_i_1203_, lean_object* v_stop_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
uint8_t v___x_3656__boxed_1210_; size_t v_i_boxed_1211_; size_t v_stop_boxed_1212_; lean_object* v_res_1213_; 
v___x_3656__boxed_1210_ = lean_unbox(v___x_1201_);
v_i_boxed_1211_ = lean_unbox_usize(v_i_1203_);
lean_dec(v_i_1203_);
v_stop_boxed_1212_ = lean_unbox_usize(v_stop_1204_);
lean_dec(v_stop_1204_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__3(v___x_3656__boxed_1210_, v_as_1202_, v_i_boxed_1211_, v_stop_boxed_1212_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
v_res_1213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1213_, 0, _res.v0);
}
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec_ref(v_as_1202_);
return v_res_1213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_PartialFixpoint_registerEqnsInfo(lean_object* v_preDefs_1214_, lean_object* v_declNameNonRec_1215_, lean_object* v_fixedParamPerms_1216_, lean_object* v_fixpointType_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_){
_start:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___y_1232_; lean_object* v___y_1233_; lean_object* v_nextMacroScope_1234_; lean_object* v_ngen_1235_; lean_object* v_auxDeclNGen_1236_; lean_object* v_traceState_1237_; lean_object* v_recordedDeps_1238_; lean_object* v_messages_1239_; lean_object* v_infoState_1240_; lean_object* v_snapshotTasks_1241_; lean_object* v___y_1242_; lean_object* v___x_1263_; lean_object* v___y_1265_; size_t v___y_1266_; uint8_t v___y_1267_; lean_object* v_fixEq_x3f_1268_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1285_; uint8_t v___x_1319_; 
v___x_1229_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v___x_1230_ = lean_unsigned_to_nat(0u);
v___x_1263_ = lean_array_get_size(v_preDefs_1214_);
v___x_1319_ = lean_nat_dec_lt(v___x_1230_, v___x_1263_);
if (v___x_1319_ == 0)
{
goto v___jp_1307_;
}
else
{
lean_object* v___x_1320_; size_t v___x_1321_; size_t v___x_1322_; lean_object* v___y_1323_; uint8_t v___y_1324_; 
v___x_1320_ = lean_box(0);
v___x_1321_ = ((size_t)0ULL);
v___x_1322_ = lean_usize_of_nat(v___x_1263_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___redArg(v_preDefs_1214_, v___x_1321_, v___x_1322_, v___x_1320_, v_a_1220_, v_a_1221_);
v___y_1323_ = _res.v0;
v___y_1324_ = _res.v1;
}
if (v___y_1324_ == 0)
{
lean_dec(v___y_1323_);
goto v___jp_1307_;
}
else
{
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
struct lean_results_1 _res = {v___y_1323_, v___y_1324_};
return _res;
}
}
v___jp_1223_:
{
lean_object* v___x_1224_; uint8_t v_tag_1225_; 
v___x_1224_ = lean_box(0);
v_tag_1225_ = 0;
struct lean_results_1 _res = {v___x_1224_, v_tag_1225_};
return _res;
}
v___jp_1226_:
{
lean_object* v___x_1227_; uint8_t v_tag_1228_; 
v___x_1227_ = lean_box(0);
v_tag_1228_ = 0;
struct lean_results_1 _res = {v___x_1227_, v_tag_1228_};
return _res;
}
v___jp_1231_:
{
lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v_mctx_1247_; lean_object* v_zetaDeltaFVarIds_1248_; lean_object* v_postponed_1249_; lean_object* v_diag_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1261_; 
v___x_1243_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3);
v___x_1244_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1244_, 0, v___y_1242_);
lean_ctor_set(v___x_1244_, 1, v_nextMacroScope_1234_);
lean_ctor_set(v___x_1244_, 2, v_ngen_1235_);
lean_ctor_set(v___x_1244_, 3, v_auxDeclNGen_1236_);
lean_ctor_set(v___x_1244_, 4, v_traceState_1237_);
lean_ctor_set(v___x_1244_, 5, v___x_1243_);
lean_ctor_set(v___x_1244_, 6, v_recordedDeps_1238_);
lean_ctor_set(v___x_1244_, 7, v_messages_1239_);
lean_ctor_set(v___x_1244_, 8, v_infoState_1240_);
lean_ctor_set(v___x_1244_, 9, v_snapshotTasks_1241_);
v___x_1245_ = lean_st_ref_put(v___y_1233_, v___x_1244_);
v___x_1246_ = lean_st_ref_take(v___y_1232_);
v_mctx_1247_ = lean_ctor_get(v___x_1246_, 0);
v_zetaDeltaFVarIds_1248_ = lean_ctor_get(v___x_1246_, 2);
v_postponed_1249_ = lean_ctor_get(v___x_1246_, 3);
v_diag_1250_ = lean_ctor_get(v___x_1246_, 4);
v_isSharedCheck_1261_ = !lean_is_exclusive(v___x_1246_);
if (v_isSharedCheck_1261_ == 0)
{
lean_object* v_unused_1262_; 
v_unused_1262_ = lean_ctor_get(v___x_1246_, 1);
lean_dec(v_unused_1262_);
v___x_1252_ = v___x_1246_;
v_isShared_1253_ = v_isSharedCheck_1261_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_diag_1250_);
lean_inc(v_postponed_1249_);
lean_inc(v_zetaDeltaFVarIds_1248_);
lean_inc(v_mctx_1247_);
lean_dec(v___x_1246_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1261_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1257_; 
v___x_1254_ = lean_box(0);
v___x_1255_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__8);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 1, v___x_1255_);
v___x_1257_ = v___x_1252_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_mctx_1247_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v___x_1255_);
lean_ctor_set(v_reuseFailAlloc_1260_, 2, v_zetaDeltaFVarIds_1248_);
lean_ctor_set(v_reuseFailAlloc_1260_, 3, v_postponed_1249_);
lean_ctor_set(v_reuseFailAlloc_1260_, 4, v_diag_1250_);
v___x_1257_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
lean_object* v___x_1258_; uint8_t v_tag_1259_; 
v___x_1258_ = lean_st_ref_put(v___y_1232_, v___x_1257_);
v_tag_1259_ = 0;
struct lean_results_1 _res = {v___x_1254_, v_tag_1259_};
return _res;
}
}
}
v___jp_1264_:
{
lean_object* v___x_1271_; lean_object* v_env_1272_; lean_object* v_nextMacroScope_1273_; lean_object* v_ngen_1274_; lean_object* v_auxDeclNGen_1275_; lean_object* v_traceState_1276_; lean_object* v_recordedDeps_1277_; lean_object* v_messages_1278_; lean_object* v_infoState_1279_; lean_object* v_snapshotTasks_1280_; uint8_t v___x_1281_; 
v___x_1271_ = lean_st_ref_take(v___y_1270_);
v_env_1272_ = lean_ctor_get(v___x_1271_, 0);
lean_inc_ref(v_env_1272_);
v_nextMacroScope_1273_ = lean_ctor_get(v___x_1271_, 1);
lean_inc(v_nextMacroScope_1273_);
v_ngen_1274_ = lean_ctor_get(v___x_1271_, 2);
lean_inc_ref(v_ngen_1274_);
v_auxDeclNGen_1275_ = lean_ctor_get(v___x_1271_, 3);
lean_inc_ref(v_auxDeclNGen_1275_);
v_traceState_1276_ = lean_ctor_get(v___x_1271_, 4);
lean_inc_ref(v_traceState_1276_);
v_recordedDeps_1277_ = lean_ctor_get(v___x_1271_, 6);
lean_inc_ref(v_recordedDeps_1277_);
v_messages_1278_ = lean_ctor_get(v___x_1271_, 7);
lean_inc_ref(v_messages_1278_);
v_infoState_1279_ = lean_ctor_get(v___x_1271_, 8);
lean_inc_ref(v_infoState_1279_);
v_snapshotTasks_1280_ = lean_ctor_get(v___x_1271_, 9);
lean_inc_ref(v_snapshotTasks_1280_);
lean_dec(v___x_1271_);
v___x_1281_ = lean_nat_dec_lt(v___x_1230_, v___x_1263_);
if (v___x_1281_ == 0)
{
lean_dec(v_fixEq_x3f_1268_);
lean_dec_ref(v___y_1265_);
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
v___y_1232_ = v___y_1269_;
v___y_1233_ = v___y_1270_;
v_nextMacroScope_1234_ = v_nextMacroScope_1273_;
v_ngen_1235_ = v_ngen_1274_;
v_auxDeclNGen_1236_ = v_auxDeclNGen_1275_;
v_traceState_1237_ = v_traceState_1276_;
v_recordedDeps_1238_ = v_recordedDeps_1277_;
v_messages_1239_ = v_messages_1278_;
v_infoState_1240_ = v_infoState_1279_;
v_snapshotTasks_1241_ = v_snapshotTasks_1280_;
v___y_1242_ = v_env_1272_;
goto v___jp_1231_;
}
else
{
size_t v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = lean_usize_of_nat(v___x_1263_);
v___x_1283_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__1(v___y_1265_, v_declNameNonRec_1215_, v_fixedParamPerms_1216_, v_fixpointType_1217_, v_fixEq_x3f_1268_, v___y_1267_, v_preDefs_1214_, v___y_1266_, v___x_1282_, v_env_1272_);
lean_dec_ref(v_preDefs_1214_);
v___y_1232_ = v___y_1269_;
v___y_1233_ = v___y_1270_;
v_nextMacroScope_1234_ = v_nextMacroScope_1273_;
v_ngen_1235_ = v_ngen_1274_;
v_auxDeclNGen_1236_ = v_auxDeclNGen_1275_;
v_traceState_1237_ = v_traceState_1276_;
v_recordedDeps_1238_ = v_recordedDeps_1277_;
v_messages_1239_ = v_messages_1278_;
v_infoState_1240_ = v_infoState_1279_;
v_snapshotTasks_1241_ = v_snapshotTasks_1280_;
v___y_1242_ = v___x_1283_;
goto v___jp_1231_;
}
}
v___jp_1284_:
{
lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1306_; 
v_a_1286_ = lean_ctor_get(v___y_1285_, 0);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___y_1285_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1288_ = v___y_1285_;
v_isShared_1289_ = v_isSharedCheck_1306_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_dec(v___y_1285_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1306_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
uint8_t v___x_1290_; 
v___x_1290_ = lean_unbox(v_a_1286_);
if (v___x_1290_ == 0)
{
lean_object* v___x_1291_; lean_object* v_declName_1292_; size_t v_sz_1293_; size_t v___x_1294_; lean_object* v___x_1295_; uint8_t v___x_1296_; 
v___x_1291_ = lean_array_get_borrowed(v___x_1229_, v_preDefs_1214_, v___x_1230_);
v_declName_1292_ = lean_ctor_get(v___x_1291_, 3);
v_sz_1293_ = lean_array_size(v_preDefs_1214_);
v___x_1294_ = ((size_t)0ULL);
lean_inc_ref(v_preDefs_1214_);
v___x_1295_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__0(v_sz_1293_, v___x_1294_, v_preDefs_1214_);
v___x_1296_ = lean_name_eq(v_declNameNonRec_1215_, v_declName_1292_);
if (v___x_1296_ == 0)
{
lean_object* v___y_1297_; uint8_t v___y_1298_; 
lean_inc(v_declNameNonRec_1215_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq(v_declNameNonRec_1215_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_);
v___y_1297_ = _res.v0;
v___y_1298_ = _res.v1;
}
if (v___y_1298_ == 0)
{
lean_object* v___x_1300_; 
if (v_isShared_1289_ == 0)
{
lean_ctor_set_tag(v___x_1288_, 1);
lean_ctor_set(v___x_1288_, 0, v___y_1297_);
v___x_1300_ = v___x_1288_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v___y_1297_);
v___x_1300_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
uint8_t v___x_1301_; 
v___x_1301_ = lean_unbox(v_a_1286_);
lean_dec(v_a_1286_);
v___y_1265_ = v___x_1295_;
v___y_1266_ = v___x_1294_;
v___y_1267_ = v___x_1301_;
v_fixEq_x3f_1268_ = v___x_1300_;
v___y_1269_ = v_a_1219_;
v___y_1270_ = v_a_1221_;
goto v___jp_1264_;
}
}
else
{
uint8_t v_tag_1303_; 
lean_dec_ref(v___x_1295_);
lean_del_object(v___x_1288_);
lean_dec(v_a_1286_);
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
v_tag_1303_ = 1;
struct lean_results_1 _res = {v___y_1297_, v_tag_1303_};
return _res;
}
}
else
{
lean_object* v___x_1304_; uint8_t v___x_1305_; 
lean_del_object(v___x_1288_);
v___x_1304_ = lean_box(0);
v___x_1305_ = lean_unbox(v_a_1286_);
lean_dec(v_a_1286_);
v___y_1265_ = v___x_1295_;
v___y_1266_ = v___x_1294_;
v___y_1267_ = v___x_1305_;
v_fixEq_x3f_1268_ = v___x_1304_;
v___y_1269_ = v_a_1219_;
v___y_1270_ = v_a_1221_;
goto v___jp_1264_;
}
}
else
{
lean_del_object(v___x_1288_);
lean_dec(v_a_1286_);
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
goto v___jp_1223_;
}
}
}
v___jp_1307_:
{
uint8_t v___x_1308_; 
v___x_1308_ = lean_nat_dec_lt(v___x_1230_, v___x_1263_);
if (v___x_1308_ == 0)
{
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
goto v___jp_1226_;
}
else
{
if (v___x_1308_ == 0)
{
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
goto v___jp_1226_;
}
else
{
size_t v___x_1309_; size_t v___x_1310_; uint8_t v___x_1311_; 
v___x_1309_ = ((size_t)0ULL);
v___x_1310_ = lean_usize_of_nat(v___x_1263_);
v___x_1311_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__2(v_preDefs_1214_, v___x_1309_, v___x_1310_);
if (v___x_1311_ == 0)
{
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
goto v___jp_1226_;
}
else
{
uint8_t v___x_1312_; 
v___x_1312_ = 0;
if (v___x_1308_ == 0)
{
lean_object* v___x_1313_; 
{
struct lean_results_1 _res = l_Lean_Elab_PartialFixpoint_registerEqnsInfo___lam__0(v___x_1311_, v___x_1312_, v___x_1308_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_);
v___x_1313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1313_, 0, _res.v0);
}
v___y_1285_ = v___x_1313_;
goto v___jp_1284_;
}
else
{
if (v___x_1308_ == 0)
{
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
goto v___jp_1223_;
}
else
{
lean_object* v___y_1314_; uint8_t v___y_1315_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__3(v___x_1311_, v_preDefs_1214_, v___x_1309_, v___x_1310_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_);
v___y_1314_ = _res.v0;
v___y_1315_ = _res.v1;
}
if (v___y_1315_ == 0)
{
uint8_t v___x_1316_; lean_object* v___x_1317_; 
v___x_1316_ = lean_unbox(v___y_1314_);
lean_dec(v___y_1314_);
{
struct lean_results_1 _res = l_Lean_Elab_PartialFixpoint_registerEqnsInfo___lam__0(v___x_1311_, v___x_1312_, v___x_1316_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_);
v___x_1317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1317_, 0, _res.v0);
}
v___y_1285_ = v___x_1317_;
goto v___jp_1284_;
}
else
{
uint8_t v_tag_1318_; 
lean_dec_ref(v_fixpointType_1217_);
lean_dec_ref(v_fixedParamPerms_1216_);
lean_dec(v_declNameNonRec_1215_);
lean_dec_ref(v_preDefs_1214_);
v_tag_1318_ = 1;
struct lean_results_1 _res = {v___y_1314_, v_tag_1318_};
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
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpoint_registerEqnsInfo___boxed(lean_object* v_preDefs_1325_, lean_object* v_declNameNonRec_1326_, lean_object* v_fixedParamPerms_1327_, lean_object* v_fixpointType_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_){
_start:
{
lean_object* v_res_1334_; 
{
struct lean_results_1 _res = l_Lean_Elab_PartialFixpoint_registerEqnsInfo(v_preDefs_1325_, v_declNameNonRec_1326_, v_fixedParamPerms_1327_, v_fixpointType_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
v_res_1334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1334_, 0, _res.v0);
}
lean_dec(v_a_1332_);
lean_dec_ref(v_a_1331_);
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
return v_res_1334_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4(lean_object* v_as_1335_, size_t v_i_1336_, size_t v_stop_1337_, lean_object* v_b_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___redArg(v_as_1335_, v_i_1336_, v_stop_1337_, v_b_1338_, v___y_1341_, v___y_1342_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4___boxed(lean_object* v_as_1346_, lean_object* v_i_1347_, lean_object* v_stop_1348_, lean_object* v_b_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_){
_start:
{
size_t v_i_boxed_1355_; size_t v_stop_boxed_1356_; lean_object* v_res_1357_; 
v_i_boxed_1355_ = lean_unbox_usize(v_i_1347_);
lean_dec(v_i_1347_);
v_stop_boxed_1356_ = lean_unbox_usize(v_stop_1348_);
lean_dec(v_stop_1348_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_PartialFixpoint_registerEqnsInfo_spec__4(v_as_1346_, v_i_boxed_1355_, v_stop_boxed_1356_, v_b_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_);
v_res_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1357_, 0, _res.v0);
}
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec_ref(v_as_1346_);
return v_res_1357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg(lean_object* v_mvarId_1358_, lean_object* v_x_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
lean_object* v___y_1365_; uint8_t v___y_1366_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1358_, v_x_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
uint8_t v_tag_1367_; 
v_tag_1367_ = 0;
struct lean_results_1 _res = {v___y_1365_, v_tag_1367_};
return _res;
}
else
{
uint8_t v_tag_1368_; 
v_tag_1368_ = 1;
struct lean_results_1 _res = {v___y_1365_, v_tag_1368_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg___boxed(lean_object* v_mvarId_1369_, lean_object* v_x_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_){
_start:
{
lean_object* v_res_1376_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg(v_mvarId_1369_, v_x_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v_res_1376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1376_, 0, _res.v0);
}
lean_dec(v___y_1374_);
lean_dec_ref(v___y_1373_);
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
return v_res_1376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0(lean_object* v_00_u03b1_1377_, lean_object* v_mvarId_1378_, lean_object* v_x_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg(v_mvarId_1378_, v_x_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___boxed(lean_object* v_00_u03b1_1387_, lean_object* v_mvarId_1388_, lean_object* v_x_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
lean_object* v_res_1395_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0(v_00_u03b1_1387_, v_mvarId_1388_, v_x_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
v_res_1395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1395_, 0, _res.v0);
}
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
return v_res_1395_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__0(lean_object* v_declName_1396_, lean_object* v_declNameNonRec_1397_, lean_object* v_n_1398_){
_start:
{
uint8_t v___x_1399_; 
v___x_1399_ = lean_name_eq(v_n_1398_, v_declName_1396_);
if (v___x_1399_ == 0)
{
uint8_t v___x_1400_; 
v___x_1400_ = lean_name_eq(v_n_1398_, v_declNameNonRec_1397_);
return v___x_1400_;
}
else
{
return v___x_1399_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__0___boxed(lean_object* v_declName_1401_, lean_object* v_declNameNonRec_1402_, lean_object* v_n_1403_){
_start:
{
uint8_t v_res_1404_; lean_object* v_r_1405_; 
v_res_1404_ = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__0(v_declName_1401_, v_declNameNonRec_1402_, v_n_1403_);
lean_dec(v_n_1403_);
lean_dec(v_declNameNonRec_1402_);
lean_dec(v_declName_1401_);
v_r_1405_ = lean_box(v_res_1404_);
return v_r_1405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1(lean_object* v_mvarId_1418_, lean_object* v___f_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_){
_start:
{
lean_object* v___y_1425_; uint8_t v___y_1426_; 
lean_inc(v_mvarId_1418_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_1418_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
v___y_1425_ = _res.v0;
v___y_1426_ = _res.v1;
}
if (v___y_1426_ == 0)
{
lean_object* v___x_1427_; lean_object* v___x_1428_; uint8_t v___x_1429_; 
v___x_1427_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__0));
v___x_1428_ = lean_unsigned_to_nat(3u);
v___x_1429_ = l_Lean_Expr_isAppOfArity(v___y_1425_, v___x_1427_, v___x_1428_);
if (v___x_1429_ == 0)
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; 
lean_dec(v___y_1425_);
lean_dec_ref(v___f_1419_);
v___x_1430_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__2));
v___x_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1431_, 0, v_mvarId_1418_);
v___x_1432_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__6));
return l_Lean_Meta_throwTacticEx___redArg(v___x_1430_, v___x_1431_, v___x_1432_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
}
else
{
lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; uint8_t v___x_1438_; lean_object* v___y_1439_; uint8_t v___y_1440_; 
v___x_1435_ = l_Lean_Expr_appFn_x21(v___y_1425_);
v___x_1436_ = l_Lean_Expr_appArg_x21(v___x_1435_);
lean_dec_ref(v___x_1435_);
v___x_1437_ = l_Lean_Expr_appArg_x21(v___y_1425_);
lean_dec(v___y_1425_);
v___x_1438_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_deltaExpand(v___x_1436_, v___f_1419_, v___x_1438_, v___y_1422_, v___y_1423_);
v___y_1439_ = _res.v0;
v___y_1440_ = _res.v1;
}
if (v___y_1440_ == 0)
{
lean_object* v___y_1441_; uint8_t v___y_1442_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_1439_, v___x_1437_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_1418_, v___y_1441_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
}
else
{
uint8_t v_tag_1445_; 
lean_dec(v_mvarId_1418_);
v_tag_1445_ = 1;
struct lean_results_1 _res = {v___y_1441_, v_tag_1445_};
return _res;
}
}
else
{
uint8_t v_tag_1446_; 
lean_dec_ref(v___x_1437_);
lean_dec(v_mvarId_1418_);
v_tag_1446_ = 1;
struct lean_results_1 _res = {v___y_1439_, v_tag_1446_};
return _res;
}
}
}
else
{
uint8_t v_tag_1447_; 
lean_dec_ref(v___f_1419_);
lean_dec(v_mvarId_1418_);
v_tag_1447_ = 1;
struct lean_results_1 _res = {v___y_1425_, v_tag_1447_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___boxed(lean_object* v_mvarId_1448_, lean_object* v___f_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_){
_start:
{
lean_object* v_res_1455_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1(v_mvarId_1448_, v___f_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_);
v_res_1455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1455_, 0, _res.v0);
}
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
return v_res_1455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix(lean_object* v_declName_1456_, lean_object* v_declNameNonRec_1457_, lean_object* v_mvarId_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_){
_start:
{
lean_object* v___f_1464_; lean_object* v___f_1465_; 
v___f_1464_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1464_, 0, v_declName_1456_);
lean_closure_set(v___f_1464_, 1, v_declNameNonRec_1457_);
lean_inc(v_mvarId_1458_);
v___f_1465_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___boxed), 7, 2);
lean_closure_set(v___f_1465_, 0, v_mvarId_1458_);
lean_closure_set(v___f_1465_, 1, v___f_1464_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg(v_mvarId_1458_, v___f_1465_, v_a_1459_, v_a_1460_, v_a_1461_, v_a_1462_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___boxed(lean_object* v_declName_1468_, lean_object* v_declNameNonRec_1469_, lean_object* v_mvarId_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_){
_start:
{
lean_object* v_res_1476_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix(v_declName_1468_, v_declNameNonRec_1469_, v_mvarId_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
v_res_1476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1476_, 0, _res.v0);
}
lean_dec(v_a_1474_);
lean_dec_ref(v_a_1473_);
lean_dec(v_a_1472_);
lean_dec_ref(v_a_1471_);
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder_spec__0(lean_object* v_msg_1477_){
_start:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = l_Lean_instInhabitedExpr;
v___x_1479_ = lean_panic_fn_borrowed(v___x_1478_, v_msg_1477_);
return v___x_1479_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__1(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1481_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__0));
v___x_1482_ = l_Lean_stringToMessageData(v___x_1481_);
return v___x_1482_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__6(void){
_start:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1489_ = lean_unsigned_to_nat(0u);
v___x_1490_ = l_Lean_Expr_bvar___override(v___x_1489_);
return v___x_1490_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__10(void){
_start:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1494_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__9));
v___x_1495_ = lean_unsigned_to_nat(18u);
v___x_1496_ = lean_unsigned_to_nat(2017u);
v___x_1497_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__8));
v___x_1498_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__7));
v___x_1499_ = l_mkPanicMessageWithDecl(v___x_1498_, v___x_1497_, v___x_1496_, v___x_1495_, v___x_1494_);
return v___x_1499_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder(lean_object* v_lhs_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_){
_start:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; uint8_t v___x_1511_; 
v___x_1509_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__2));
v___x_1510_ = lean_unsigned_to_nat(4u);
v___x_1511_ = l_Lean_Expr_isAppOfArity(v_lhs_1503_, v___x_1509_, v___x_1510_);
if (v___x_1511_ == 0)
{
lean_object* v___x_1512_; uint8_t v___x_1513_; 
v___x_1512_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__0___closed__4));
v___x_1513_ = l_Lean_Expr_isAppOfArity(v_lhs_1503_, v___x_1512_, v___x_1510_);
if (v___x_1513_ == 0)
{
uint8_t v___x_1514_; 
v___x_1514_ = l_Lean_Expr_isApp(v_lhs_1503_);
if (v___x_1514_ == 0)
{
uint8_t v___x_1515_; 
v___x_1515_ = l_Lean_Expr_isProj(v_lhs_1503_);
if (v___x_1515_ == 0)
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1516_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__1, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__1);
v___x_1517_ = l_Lean_MessageData_ofExpr(v_lhs_1503_);
v___x_1518_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1516_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg(v___x_1518_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_);
}
else
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1521_ = l_Lean_Expr_projExpr_x21(v_lhs_1503_);
lean_inc_ref(v___x_1521_);
v___x_1522_ = lean_infer_type(v___x_1521_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_);
if (lean_ptr_tag(v___x_1522_) == 0)
{
lean_object* v_a_1523_; lean_object* v___x_1524_; uint8_t v___x_1525_; lean_object* v___y_1527_; 
v_a_1523_ = lean_ctor_get(v___x_1522_, 0);
lean_inc(v_a_1523_);
lean_dec_ref_known(v___x_1522_, 1);
v___x_1524_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__3));
v___x_1525_ = 0;
if (lean_ptr_tag(v_lhs_1503_) == 11)
{
lean_object* v_typeName_1538_; lean_object* v_idx_1539_; lean_object* v_struct_1540_; lean_object* v___x_1541_; size_t v___x_1542_; size_t v___x_1543_; uint8_t v___x_1544_; 
v_typeName_1538_ = lean_ctor_get(v_lhs_1503_, 0);
v_idx_1539_ = lean_ctor_get(v_lhs_1503_, 1);
v_struct_1540_ = lean_ctor_get(v_lhs_1503_, 2);
v___x_1541_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__6, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__6);
v___x_1542_ = lean_ptr_addr(v_struct_1540_);
v___x_1543_ = lean_ptr_addr(v___x_1541_);
v___x_1544_ = lean_usize_dec_eq(v___x_1542_, v___x_1543_);
if (v___x_1544_ == 0)
{
lean_object* v___x_1545_; 
lean_inc(v_idx_1539_);
lean_inc(v_typeName_1538_);
lean_dec_ref_known(v_lhs_1503_, 3);
v___x_1545_ = l_Lean_Expr_proj___override(v_typeName_1538_, v_idx_1539_, v___x_1541_);
v___y_1527_ = v___x_1545_;
goto v___jp_1526_;
}
else
{
v___y_1527_ = v_lhs_1503_;
goto v___jp_1526_;
}
}
else
{
lean_object* v___x_1546_; lean_object* v___x_1547_; 
lean_dec_ref(v_lhs_1503_);
v___x_1546_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__10, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__10);
v___x_1547_ = l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder_spec__0(v___x_1546_);
v___y_1527_ = v___x_1547_;
goto v___jp_1526_;
}
v___jp_1526_:
{
lean_object* v___x_1528_; lean_object* v___y_1529_; uint8_t v___y_1530_; 
v___x_1528_ = l_Lean_mkLambda(v___x_1524_, v___x_1525_, v_a_1523_, v___y_1527_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder(v___x_1521_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_);
v___y_1529_ = _res.v0;
v___y_1530_ = _res.v1;
}
if (v___y_1530_ == 0)
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; 
v___x_1531_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__5));
v___x_1532_ = lean_unsigned_to_nat(2u);
v___x_1533_ = lean_mk_empty_array_with_capacity(v___x_1532_);
v___x_1534_ = lean_array_push(v___x_1533_, v___x_1528_);
v___x_1535_ = lean_array_push(v___x_1534_, v___y_1529_);
return l_Lean_Meta_mkAppM(v___x_1531_, v___x_1535_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_);
}
else
{
lean_dec_ref(v___x_1528_);
struct lean_results_1 _res = {v___y_1529_, v___y_1530_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_1521_);
lean_dec_ref(v_lhs_1503_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1522_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1522_);
lean_dec_ref(v___x_1522_);
return _res;
}
}
}
else
{
lean_object* v___x_1548_; lean_object* v___y_1549_; uint8_t v___y_1550_; 
v___x_1548_ = l_Lean_Expr_appFn_x21(v_lhs_1503_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder(v___x_1548_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_);
v___y_1549_ = _res.v0;
v___y_1550_ = _res.v1;
}
if (v___y_1550_ == 0)
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1551_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__12));
v___x_1552_ = l_Lean_Expr_appArg_x21(v_lhs_1503_);
lean_dec_ref(v_lhs_1503_);
v___x_1553_ = lean_unsigned_to_nat(2u);
v___x_1554_ = lean_mk_empty_array_with_capacity(v___x_1553_);
v___x_1555_ = lean_array_push(v___x_1554_, v___y_1549_);
v___x_1556_ = lean_array_push(v___x_1555_, v___x_1552_);
return l_Lean_Meta_mkAppM(v___x_1551_, v___x_1556_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_);
}
else
{
lean_dec_ref(v_lhs_1503_);
struct lean_results_1 _res = {v___y_1549_, v___y_1550_};
return _res;
}
}
}
else
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___y_1564_; uint8_t v___x_1567_; 
v___x_1559_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__10));
v___x_1560_ = l_Lean_Expr_getAppFn(v_lhs_1503_);
v___x_1561_ = l_Lean_Expr_constLevels_x21(v___x_1560_);
lean_dec_ref(v___x_1560_);
v___x_1562_ = l_Lean_mkConst(v___x_1559_, v___x_1561_);
v___x_1567_ = l_Lean_Expr_isApp(v_lhs_1503_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1568_; 
lean_dec_ref(v_lhs_1503_);
v___x_1568_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__8));
v___y_1564_ = v___x_1568_;
goto v___jp_1563_;
}
else
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1569_ = l_Lean_Expr_getAppNumArgs(v_lhs_1503_);
v___x_1570_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1569_, v_lhs_1503_);
lean_dec_ref(v_lhs_1503_);
lean_dec(v___x_1569_);
v___y_1564_ = v___x_1570_;
goto v___jp_1563_;
}
v___jp_1563_:
{
lean_object* v___x_1565_; uint8_t v_tag_1566_; 
v___x_1565_ = l_Lean_mkAppN(v___x_1562_, v___y_1564_);
lean_dec_ref(v___y_1564_);
v_tag_1566_ = 0;
struct lean_results_1 _res = {v___x_1565_, v_tag_1566_};
return _res;
}
}
}
else
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___y_1576_; uint8_t v___x_1579_; 
v___x_1571_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__12));
v___x_1572_ = l_Lean_Expr_getAppFn(v_lhs_1503_);
v___x_1573_ = l_Lean_Expr_constLevels_x21(v___x_1572_);
lean_dec_ref(v___x_1572_);
v___x_1574_ = l_Lean_mkConst(v___x_1571_, v___x_1573_);
v___x_1579_ = l_Lean_Expr_isApp(v_lhs_1503_);
if (v___x_1579_ == 0)
{
lean_object* v___x_1580_; 
lean_dec_ref(v_lhs_1503_);
v___x_1580_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__8));
v___y_1576_ = v___x_1580_;
goto v___jp_1575_;
}
else
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
v___x_1581_ = l_Lean_Expr_getAppNumArgs(v_lhs_1503_);
v___x_1582_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1581_, v_lhs_1503_);
lean_dec_ref(v_lhs_1503_);
lean_dec(v___x_1581_);
v___y_1576_ = v___x_1582_;
goto v___jp_1575_;
}
v___jp_1575_:
{
lean_object* v___x_1577_; uint8_t v_tag_1578_; 
v___x_1577_ = l_Lean_mkAppN(v___x_1574_, v___y_1576_);
lean_dec_ref(v___y_1576_);
v_tag_1578_ = 0;
struct lean_results_1 _res = {v___x_1577_, v_tag_1578_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___boxed(lean_object* v_lhs_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_){
_start:
{
lean_object* v_res_1589_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder(v_lhs_1583_, v_a_1584_, v_a_1585_, v_a_1586_, v_a_1587_);
v_res_1589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1589_, 0, _res.v0);
}
lean_dec(v_a_1587_);
lean_dec_ref(v_a_1586_);
lean_dec(v_a_1585_);
lean_dec_ref(v_a_1584_);
return v_res_1589_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0(lean_object* v_msg_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_){
_start:
{
lean_object* v___f_1597_; lean_object* v___x_1425__overap_1598_; lean_object* v___x_1599_; 
v___f_1597_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0___closed__0));
v___x_1425__overap_1598_ = lean_panic_fn_borrowed(v___f_1597_, v_msg_1591_);
lean_inc(v___y_1595_);
lean_inc_ref(v___y_1594_);
lean_inc(v___y_1593_);
lean_inc_ref(v___y_1592_);
v___x_1599_ = lean_apply_5(v___x_1425__overap_1598_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1599_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1599_);
lean_dec_ref(v___x_1599_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0___boxed(lean_object* v_msg_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_){
_start:
{
lean_object* v_res_1606_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0(v_msg_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_);
v_res_1606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1606_, 0, _res.v0);
}
lean_dec(v___y_1604_);
lean_dec_ref(v___y_1603_);
lean_dec(v___y_1602_);
lean_dec_ref(v___y_1601_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_1607_, lean_object* v_x_1608_, lean_object* v_x_1609_, lean_object* v_x_1610_){
_start:
{
lean_object* v_ks_1611_; lean_object* v_vs_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1636_; 
v_ks_1611_ = lean_ctor_get(v_x_1607_, 0);
v_vs_1612_ = lean_ctor_get(v_x_1607_, 1);
v_isSharedCheck_1636_ = !lean_is_exclusive(v_x_1607_);
if (v_isSharedCheck_1636_ == 0)
{
v___x_1614_ = v_x_1607_;
v_isShared_1615_ = v_isSharedCheck_1636_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_vs_1612_);
lean_inc(v_ks_1611_);
lean_dec(v_x_1607_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1636_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1616_; uint8_t v___x_1617_; 
v___x_1616_ = lean_array_get_size(v_ks_1611_);
v___x_1617_ = lean_nat_dec_lt(v_x_1608_, v___x_1616_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1621_; 
lean_dec(v_x_1608_);
v___x_1618_ = lean_array_push(v_ks_1611_, v_x_1609_);
v___x_1619_ = lean_array_push(v_vs_1612_, v_x_1610_);
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 1, v___x_1619_);
lean_ctor_set(v___x_1614_, 0, v___x_1618_);
v___x_1621_ = v___x_1614_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v___x_1618_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v___x_1619_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
else
{
lean_object* v_k_x27_1623_; uint8_t v___x_1624_; 
v_k_x27_1623_ = lean_array_fget_borrowed(v_ks_1611_, v_x_1608_);
v___x_1624_ = l_Lean_instBEqMVarId_beq(v_x_1609_, v_k_x27_1623_);
if (v___x_1624_ == 0)
{
lean_object* v___x_1626_; 
if (v_isShared_1615_ == 0)
{
v___x_1626_ = v___x_1614_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v_ks_1611_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v_vs_1612_);
v___x_1626_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = lean_unsigned_to_nat(1u);
v___x_1628_ = lean_nat_add(v_x_1608_, v___x_1627_);
lean_dec(v_x_1608_);
v_x_1607_ = v___x_1626_;
v_x_1608_ = v___x_1628_;
goto _start;
}
}
else
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1634_; 
v___x_1631_ = lean_array_fset(v_ks_1611_, v_x_1608_, v_x_1609_);
v___x_1632_ = lean_array_fset(v_vs_1612_, v_x_1608_, v_x_1610_);
lean_dec(v_x_1608_);
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 1, v___x_1632_);
lean_ctor_set(v___x_1614_, 0, v___x_1631_);
v___x_1634_ = v___x_1614_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v___x_1632_);
v___x_1634_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
return v___x_1634_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3___redArg(lean_object* v_n_1637_, lean_object* v_k_1638_, lean_object* v_v_1639_){
_start:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1640_ = lean_unsigned_to_nat(0u);
v___x_1641_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(v_n_1637_, v___x_1640_, v_k_1638_, v_v_1639_);
return v___x_1641_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg(lean_object* v_x_1643_, size_t v_x_1644_, size_t v_x_1645_, lean_object* v_x_1646_, lean_object* v_x_1647_){
_start:
{
if (lean_ptr_tag(v_x_1643_) == 0)
{
lean_object* v_es_1648_; size_t v___x_1649_; size_t v___x_1650_; lean_object* v_j_1651_; lean_object* v___x_1652_; uint8_t v___x_1653_; 
v_es_1648_ = lean_ctor_get(v_x_1643_, 0);
v___x_1649_ = ((size_t)31ULL);
v___x_1650_ = lean_usize_land(v_x_1644_, v___x_1649_);
v_j_1651_ = lean_usize_to_nat(v___x_1650_);
v___x_1652_ = lean_array_get_size(v_es_1648_);
v___x_1653_ = lean_nat_dec_lt(v_j_1651_, v___x_1652_);
if (v___x_1653_ == 0)
{
lean_dec(v_j_1651_);
lean_dec(v_x_1647_);
lean_dec(v_x_1646_);
return v_x_1643_;
}
else
{
lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1693_; 
lean_inc_ref(v_es_1648_);
v_isSharedCheck_1693_ = !lean_is_exclusive(v_x_1643_);
if (v_isSharedCheck_1693_ == 0)
{
lean_object* v_unused_1694_; 
v_unused_1694_ = lean_ctor_get(v_x_1643_, 0);
lean_dec(v_unused_1694_);
v___x_1655_ = v_x_1643_;
v_isShared_1656_ = v_isSharedCheck_1693_;
goto v_resetjp_1654_;
}
else
{
lean_dec(v_x_1643_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1693_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v_xs_1657_; lean_object* v_v_1658_; lean_object* v___x_1659_; lean_object* v_xs_x27_1660_; lean_object* v___y_1662_; 
v_xs_1657_ = lean_ensure_exclusive_array(v_es_1648_);
v_v_1658_ = lean_array_fget_borrowed(v_xs_1657_, v_j_1651_);
v___x_1659_ = lean_box(0);
v_xs_x27_1660_ = lean_array_fset_exclusive_no_dec(v_xs_1657_, v_j_1651_, v___x_1659_);
switch(lean_obj_tag(v_v_1658_))
{
case 0:
{
lean_object* v_key_1667_; lean_object* v_val_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1678_; 
v_key_1667_ = lean_ctor_get(v_v_1658_, 0);
v_val_1668_ = lean_ctor_get(v_v_1658_, 1);
v_isSharedCheck_1678_ = !lean_is_exclusive(v_v_1658_);
if (v_isSharedCheck_1678_ == 0)
{
v___x_1670_ = v_v_1658_;
v_isShared_1671_ = v_isSharedCheck_1678_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_val_1668_);
lean_inc(v_key_1667_);
lean_dec(v_v_1658_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1678_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
uint8_t v___x_1672_; 
v___x_1672_ = l_Lean_instBEqMVarId_beq(v_x_1646_, v_key_1667_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; lean_object* v___x_1674_; 
lean_del_object(v___x_1670_);
v___x_1673_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1667_, v_val_1668_, v_x_1646_, v_x_1647_);
v___x_1674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1673_);
v___y_1662_ = v___x_1674_;
goto v___jp_1661_;
}
else
{
lean_object* v___x_1676_; 
lean_dec(v_val_1668_);
lean_dec(v_key_1667_);
if (v_isShared_1671_ == 0)
{
lean_ctor_set(v___x_1670_, 1, v_x_1647_);
lean_ctor_set(v___x_1670_, 0, v_x_1646_);
v___x_1676_ = v___x_1670_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v_x_1646_);
lean_ctor_set(v_reuseFailAlloc_1677_, 1, v_x_1647_);
v___x_1676_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
v___y_1662_ = v___x_1676_;
goto v___jp_1661_;
}
}
}
}
case 1:
{
lean_object* v_node_1679_; lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1691_; 
v_node_1679_ = lean_ctor_get(v_v_1658_, 0);
v_isSharedCheck_1691_ = !lean_is_exclusive(v_v_1658_);
if (v_isSharedCheck_1691_ == 0)
{
v___x_1681_ = v_v_1658_;
v_isShared_1682_ = v_isSharedCheck_1691_;
goto v_resetjp_1680_;
}
else
{
lean_inc(v_node_1679_);
lean_dec(v_v_1658_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1691_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
size_t v___x_1683_; size_t v___x_1684_; size_t v___x_1685_; size_t v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1689_; 
v___x_1683_ = ((size_t)5ULL);
v___x_1684_ = lean_usize_shift_right(v_x_1644_, v___x_1683_);
v___x_1685_ = ((size_t)1ULL);
v___x_1686_ = lean_usize_add(v_x_1645_, v___x_1685_);
v___x_1687_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg(v_node_1679_, v___x_1684_, v___x_1686_, v_x_1646_, v_x_1647_);
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 0, v___x_1687_);
v___x_1689_ = v___x_1681_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
v___y_1662_ = v___x_1689_;
goto v___jp_1661_;
}
}
}
case 2:
{
lean_object* v___x_1692_; 
v___x_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1692_, 0, v_x_1646_);
lean_ctor_set(v___x_1692_, 1, v_x_1647_);
v___y_1662_ = v___x_1692_;
goto v___jp_1661_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1661_:
{
lean_object* v___x_1663_; lean_object* v___x_1665_; 
v___x_1663_ = lean_array_fset(v_xs_x27_1660_, v_j_1651_, v___y_1662_);
lean_dec(v_j_1651_);
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 0, v___x_1663_);
v___x_1665_ = v___x_1655_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v___x_1663_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
return v___x_1665_;
}
}
}
}
}
else
{
lean_object* v_ks_1695_; lean_object* v_vs_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1714_; 
v_ks_1695_ = lean_ctor_get(v_x_1643_, 0);
v_vs_1696_ = lean_ctor_get(v_x_1643_, 1);
v_isSharedCheck_1714_ = !lean_is_exclusive(v_x_1643_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1698_ = v_x_1643_;
v_isShared_1699_ = v_isSharedCheck_1714_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_vs_1696_);
lean_inc(v_ks_1695_);
lean_dec(v_x_1643_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1714_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1701_; 
if (v_isShared_1699_ == 0)
{
v___x_1701_ = v___x_1698_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_ks_1695_);
lean_ctor_set(v_reuseFailAlloc_1713_, 1, v_vs_1696_);
v___x_1701_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
lean_object* v_newNode_1702_; size_t v___x_1703_; uint8_t v___x_1704_; 
v_newNode_1702_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3___redArg(v___x_1701_, v_x_1646_, v_x_1647_);
v___x_1703_ = ((size_t)7ULL);
v___x_1704_ = lean_usize_dec_le(v___x_1703_, v_x_1645_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
v___x_1705_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1702_);
v___x_1706_ = lean_unsigned_to_nat(4u);
v___x_1707_ = lean_nat_dec_lt(v___x_1705_, v___x_1706_);
lean_dec(v___x_1705_);
if (v___x_1707_ == 0)
{
lean_object* v_ks_1708_; lean_object* v_vs_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v_ks_1708_ = lean_ctor_get(v_newNode_1702_, 0);
lean_inc_ref(v_ks_1708_);
v_vs_1709_ = lean_ctor_get(v_newNode_1702_, 1);
lean_inc_ref(v_vs_1709_);
lean_dec_ref(v_newNode_1702_);
v___x_1710_ = lean_unsigned_to_nat(0u);
v___x_1711_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg___closed__0);
v___x_1712_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___redArg(v_x_1645_, v_ks_1708_, v_vs_1709_, v___x_1710_, v___x_1711_);
lean_dec_ref(v_vs_1709_);
lean_dec_ref(v_ks_1708_);
return v___x_1712_;
}
else
{
return v_newNode_1702_;
}
}
else
{
return v_newNode_1702_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___redArg(size_t v_depth_1715_, lean_object* v_keys_1716_, lean_object* v_vals_1717_, lean_object* v_i_1718_, lean_object* v_entries_1719_){
_start:
{
lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1720_ = lean_array_get_size(v_keys_1716_);
v___x_1721_ = lean_nat_dec_lt(v_i_1718_, v___x_1720_);
if (v___x_1721_ == 0)
{
lean_dec(v_i_1718_);
return v_entries_1719_;
}
else
{
lean_object* v_k_1722_; lean_object* v_v_1723_; uint64_t v___x_1724_; size_t v_h_1725_; size_t v___x_1726_; lean_object* v___x_1727_; size_t v___x_1728_; size_t v___x_1729_; size_t v___x_1730_; size_t v_h_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
v_k_1722_ = lean_array_fget_borrowed(v_keys_1716_, v_i_1718_);
v_v_1723_ = lean_array_fget_borrowed(v_vals_1717_, v_i_1718_);
v___x_1724_ = l_Lean_instHashableMVarId_hash(v_k_1722_);
v_h_1725_ = lean_uint64_to_usize(v___x_1724_);
v___x_1726_ = ((size_t)5ULL);
v___x_1727_ = lean_unsigned_to_nat(1u);
v___x_1728_ = ((size_t)1ULL);
v___x_1729_ = lean_usize_sub(v_depth_1715_, v___x_1728_);
v___x_1730_ = lean_usize_mul(v___x_1726_, v___x_1729_);
v_h_1731_ = lean_usize_shift_right(v_h_1725_, v___x_1730_);
v___x_1732_ = lean_nat_add(v_i_1718_, v___x_1727_);
lean_dec(v_i_1718_);
lean_inc(v_v_1723_);
lean_inc(v_k_1722_);
v___x_1733_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg(v_entries_1719_, v_h_1731_, v_depth_1715_, v_k_1722_, v_v_1723_);
v_i_1718_ = v___x_1732_;
v_entries_1719_ = v___x_1733_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_depth_1735_, lean_object* v_keys_1736_, lean_object* v_vals_1737_, lean_object* v_i_1738_, lean_object* v_entries_1739_){
_start:
{
size_t v_depth_boxed_1740_; lean_object* v_res_1741_; 
v_depth_boxed_1740_ = lean_unbox_usize(v_depth_1735_);
lean_dec(v_depth_1735_);
v_res_1741_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___redArg(v_depth_boxed_1740_, v_keys_1736_, v_vals_1737_, v_i_1738_, v_entries_1739_);
lean_dec_ref(v_vals_1737_);
lean_dec_ref(v_keys_1736_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_x_1742_, lean_object* v_x_1743_, lean_object* v_x_1744_, lean_object* v_x_1745_, lean_object* v_x_1746_){
_start:
{
size_t v_x_2001__boxed_1747_; size_t v_x_2002__boxed_1748_; lean_object* v_res_1749_; 
v_x_2001__boxed_1747_ = lean_unbox_usize(v_x_1743_);
lean_dec(v_x_1743_);
v_x_2002__boxed_1748_ = lean_unbox_usize(v_x_1744_);
lean_dec(v_x_1744_);
v_res_1749_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg(v_x_1742_, v_x_2001__boxed_1747_, v_x_2002__boxed_1748_, v_x_1745_, v_x_1746_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1___redArg(lean_object* v_x_1750_, lean_object* v_x_1751_, lean_object* v_x_1752_){
_start:
{
uint64_t v___x_1753_; size_t v___x_1754_; size_t v___x_1755_; lean_object* v___x_1756_; 
v___x_1753_ = l_Lean_instHashableMVarId_hash(v_x_1751_);
v___x_1754_ = lean_uint64_to_usize(v___x_1753_);
v___x_1755_ = ((size_t)1ULL);
v___x_1756_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg(v_x_1750_, v___x_1754_, v___x_1755_, v_x_1751_, v_x_1752_);
return v___x_1756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___redArg(lean_object* v_mvarId_1757_, lean_object* v_val_1758_, lean_object* v___y_1759_){
_start:
{
lean_object* v___x_1761_; lean_object* v_mctx_1762_; lean_object* v_cache_1763_; lean_object* v_zetaDeltaFVarIds_1764_; lean_object* v_postponed_1765_; lean_object* v_diag_1766_; lean_object* v___x_1768_; uint8_t v_isShared_1769_; uint8_t v_isSharedCheck_1795_; 
v___x_1761_ = lean_st_ref_take(v___y_1759_);
v_mctx_1762_ = lean_ctor_get(v___x_1761_, 0);
v_cache_1763_ = lean_ctor_get(v___x_1761_, 1);
v_zetaDeltaFVarIds_1764_ = lean_ctor_get(v___x_1761_, 2);
v_postponed_1765_ = lean_ctor_get(v___x_1761_, 3);
v_diag_1766_ = lean_ctor_get(v___x_1761_, 4);
v_isSharedCheck_1795_ = !lean_is_exclusive(v___x_1761_);
if (v_isSharedCheck_1795_ == 0)
{
v___x_1768_ = v___x_1761_;
v_isShared_1769_ = v_isSharedCheck_1795_;
goto v_resetjp_1767_;
}
else
{
lean_inc(v_diag_1766_);
lean_inc(v_postponed_1765_);
lean_inc(v_zetaDeltaFVarIds_1764_);
lean_inc(v_cache_1763_);
lean_inc(v_mctx_1762_);
lean_dec(v___x_1761_);
v___x_1768_ = lean_box(0);
v_isShared_1769_ = v_isSharedCheck_1795_;
goto v_resetjp_1767_;
}
v_resetjp_1767_:
{
lean_object* v_depth_1770_; lean_object* v_levelAssignDepth_1771_; lean_object* v_lmvarCounter_1772_; lean_object* v_mvarCounter_1773_; lean_object* v_lDecls_1774_; lean_object* v_decls_1775_; lean_object* v_userNames_1776_; lean_object* v_lAssignment_1777_; lean_object* v_eAssignment_1778_; lean_object* v_dAssignment_1779_; lean_object* v_instanceTypedMVars_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1794_; 
v_depth_1770_ = lean_ctor_get(v_mctx_1762_, 0);
v_levelAssignDepth_1771_ = lean_ctor_get(v_mctx_1762_, 1);
v_lmvarCounter_1772_ = lean_ctor_get(v_mctx_1762_, 2);
v_mvarCounter_1773_ = lean_ctor_get(v_mctx_1762_, 3);
v_lDecls_1774_ = lean_ctor_get(v_mctx_1762_, 4);
v_decls_1775_ = lean_ctor_get(v_mctx_1762_, 5);
v_userNames_1776_ = lean_ctor_get(v_mctx_1762_, 6);
v_lAssignment_1777_ = lean_ctor_get(v_mctx_1762_, 7);
v_eAssignment_1778_ = lean_ctor_get(v_mctx_1762_, 8);
v_dAssignment_1779_ = lean_ctor_get(v_mctx_1762_, 9);
v_instanceTypedMVars_1780_ = lean_ctor_get(v_mctx_1762_, 10);
v_isSharedCheck_1794_ = !lean_is_exclusive(v_mctx_1762_);
if (v_isSharedCheck_1794_ == 0)
{
v___x_1782_ = v_mctx_1762_;
v_isShared_1783_ = v_isSharedCheck_1794_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_instanceTypedMVars_1780_);
lean_inc(v_dAssignment_1779_);
lean_inc(v_eAssignment_1778_);
lean_inc(v_lAssignment_1777_);
lean_inc(v_userNames_1776_);
lean_inc(v_decls_1775_);
lean_inc(v_lDecls_1774_);
lean_inc(v_mvarCounter_1773_);
lean_inc(v_lmvarCounter_1772_);
lean_inc(v_levelAssignDepth_1771_);
lean_inc(v_depth_1770_);
lean_dec(v_mctx_1762_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1794_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1787_; 
v___x_1784_ = lean_box(0);
v___x_1785_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1___redArg(v_eAssignment_1778_, v_mvarId_1757_, v_val_1758_);
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 8, v___x_1785_);
v___x_1787_ = v___x_1782_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v_depth_1770_);
lean_ctor_set(v_reuseFailAlloc_1793_, 1, v_levelAssignDepth_1771_);
lean_ctor_set(v_reuseFailAlloc_1793_, 2, v_lmvarCounter_1772_);
lean_ctor_set(v_reuseFailAlloc_1793_, 3, v_mvarCounter_1773_);
lean_ctor_set(v_reuseFailAlloc_1793_, 4, v_lDecls_1774_);
lean_ctor_set(v_reuseFailAlloc_1793_, 5, v_decls_1775_);
lean_ctor_set(v_reuseFailAlloc_1793_, 6, v_userNames_1776_);
lean_ctor_set(v_reuseFailAlloc_1793_, 7, v_lAssignment_1777_);
lean_ctor_set(v_reuseFailAlloc_1793_, 8, v___x_1785_);
lean_ctor_set(v_reuseFailAlloc_1793_, 9, v_dAssignment_1779_);
lean_ctor_set(v_reuseFailAlloc_1793_, 10, v_instanceTypedMVars_1780_);
v___x_1787_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
lean_object* v___x_1789_; 
if (v_isShared_1769_ == 0)
{
lean_ctor_set(v___x_1768_, 0, v___x_1787_);
v___x_1789_ = v___x_1768_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v___x_1787_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v_cache_1763_);
lean_ctor_set(v_reuseFailAlloc_1792_, 2, v_zetaDeltaFVarIds_1764_);
lean_ctor_set(v_reuseFailAlloc_1792_, 3, v_postponed_1765_);
lean_ctor_set(v_reuseFailAlloc_1792_, 4, v_diag_1766_);
v___x_1789_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
lean_object* v___x_1790_; uint8_t v_tag_1791_; 
v___x_1790_ = lean_st_ref_put(v___y_1759_, v___x_1789_);
v_tag_1791_ = 0;
struct lean_results_1 _res = {v___x_1784_, v_tag_1791_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___redArg___boxed(lean_object* v_mvarId_1796_, lean_object* v_val_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_){
_start:
{
lean_object* v_res_1800_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___redArg(v_mvarId_1796_, v_val_1797_, v___y_1798_);
v_res_1800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1800_, 0, _res.v0);
}
lean_dec(v___y_1798_);
return v_res_1800_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1803_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__6));
v___x_1804_ = lean_unsigned_to_nat(41u);
v___x_1805_ = lean_unsigned_to_nat(123u);
v___x_1806_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__1));
v___x_1807_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__0));
v___x_1808_ = l_mkPanicMessageWithDecl(v___x_1807_, v___x_1806_, v___x_1805_, v___x_1804_, v___x_1803_);
return v___x_1808_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
v___x_1809_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__6));
v___x_1810_ = lean_unsigned_to_nat(51u);
v___x_1811_ = lean_unsigned_to_nat(125u);
v___x_1812_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__1));
v___x_1813_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__0));
v___x_1814_ = l_mkPanicMessageWithDecl(v___x_1813_, v___x_1812_, v___x_1811_, v___x_1810_, v___x_1809_);
return v___x_1814_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0(lean_object* v_mvarId_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_){
_start:
{
lean_object* v___y_1821_; uint8_t v___y_1822_; 
lean_inc(v_mvarId_1815_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v___y_1821_ = _res.v0;
v___y_1822_ = _res.v1;
}
if (v___y_1822_ == 0)
{
lean_object* v___x_1823_; lean_object* v___x_1824_; uint8_t v___x_1825_; 
v___x_1823_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__0));
v___x_1824_ = lean_unsigned_to_nat(3u);
v___x_1825_ = l_Lean_Expr_isAppOfArity(v___y_1821_, v___x_1823_, v___x_1824_);
if (v___x_1825_ == 0)
{
lean_object* v___x_1826_; 
lean_dec(v___y_1821_);
lean_dec(v_mvarId_1815_);
v___x_1826_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__2, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__2);
return l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0(v___x_1826_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
}
else
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___y_1832_; uint8_t v___y_1833_; 
v___x_1829_ = l_Lean_Expr_appFn_x21(v___y_1821_);
v___x_1830_ = l_Lean_Expr_appArg_x21(v___x_1829_);
lean_dec_ref(v___x_1829_);
v___x_1831_ = l_Lean_Expr_appArg_x21(v___y_1821_);
lean_dec(v___y_1821_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder(v___x_1830_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v___y_1832_ = _res.v0;
v___y_1833_ = _res.v1;
}
if (v___y_1833_ == 0)
{
lean_object* v___x_1834_; 
lean_inc(v___y_1832_);
v___x_1834_ = lean_infer_type(v___y_1832_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
if (lean_ptr_tag(v___x_1834_) == 0)
{
lean_object* v_a_1835_; uint8_t v___x_1836_; 
v_a_1835_ = lean_ctor_get(v___x_1834_, 0);
lean_inc(v_a_1835_);
lean_dec_ref_known(v___x_1834_, 1);
v___x_1836_ = l_Lean_Expr_isAppOfArity(v_a_1835_, v___x_1823_, v___x_1824_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1837_; 
lean_dec(v_a_1835_);
lean_dec(v___y_1832_);
lean_dec_ref(v___x_1831_);
lean_dec(v_mvarId_1815_);
v___x_1837_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__3, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__3);
return l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0(v___x_1837_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
}
else
{
lean_object* v___x_1840_; lean_object* v___y_1841_; uint8_t v___y_1842_; 
v___x_1840_ = l_Lean_Expr_appArg_x21(v_a_1835_);
lean_dec(v_a_1835_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_1840_, v___x_1831_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
if (v___y_1842_ == 0)
{
lean_object* v___x_1843_; lean_object* v___y_1844_; uint8_t v___y_1845_; 
v___x_1843_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_1841_, v___x_1843_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v___y_1844_ = _res.v0;
v___y_1845_ = _res.v1;
}
if (v___y_1845_ == 0)
{
lean_object* v___y_1846_; uint8_t v___y_1847_; 
lean_inc(v___y_1844_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v___y_1832_, v___y_1844_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v___y_1846_ = _res.v0;
v___y_1847_ = _res.v1;
}
if (v___y_1847_ == 0)
{
lean_object* v___y_1848_; uint8_t v___y_1849_; lean_object* v___x_1850_; uint8_t v_tag_1851_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___redArg(v_mvarId_1815_, v___y_1846_, v___y_1817_);
v___y_1848_ = _res.v0;
v___y_1849_ = _res.v1;
}
lean_dec(v___y_1848_);
v___x_1850_ = l_Lean_Expr_mvarId_x21(v___y_1844_);
lean_dec(v___y_1844_);
v_tag_1851_ = 0;
struct lean_results_1 _res = {v___x_1850_, v_tag_1851_};
return _res;
}
else
{
uint8_t v_tag_1852_; 
lean_dec(v___y_1844_);
lean_dec(v_mvarId_1815_);
v_tag_1852_ = 1;
struct lean_results_1 _res = {v___y_1846_, v_tag_1852_};
return _res;
}
}
else
{
uint8_t v_tag_1853_; 
lean_dec(v___y_1832_);
lean_dec(v_mvarId_1815_);
v_tag_1853_ = 1;
struct lean_results_1 _res = {v___y_1844_, v_tag_1853_};
return _res;
}
}
else
{
uint8_t v_tag_1854_; 
lean_dec(v___y_1832_);
lean_dec(v_mvarId_1815_);
v_tag_1854_ = 1;
struct lean_results_1 _res = {v___y_1841_, v_tag_1854_};
return _res;
}
}
}
else
{
lean_object* v_a_1855_; uint8_t v_tag_1856_; 
lean_dec(v___y_1832_);
lean_dec_ref(v___x_1831_);
lean_dec(v_mvarId_1815_);
v_a_1855_ = lean_ctor_get(v___x_1834_, 0);
lean_inc(v_a_1855_);
lean_dec_ref_known(v___x_1834_, 1);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v_a_1855_, v_tag_1856_};
return _res;
}
}
else
{
uint8_t v_tag_1857_; 
lean_dec_ref(v___x_1831_);
lean_dec(v_mvarId_1815_);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1832_, v_tag_1857_};
return _res;
}
}
}
else
{
uint8_t v_tag_1858_; 
lean_dec(v_mvarId_1815_);
v_tag_1858_ = 1;
struct lean_results_1 _res = {v___y_1821_, v_tag_1858_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___boxed(lean_object* v_mvarId_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v_res_1865_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0(v_mvarId_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_);
v_res_1865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1865_, 0, _res.v0);
}
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
return v_res_1865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq(lean_object* v_mvarId_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
lean_object* v___f_1872_; 
lean_inc(v_mvarId_1866_);
v___f_1872_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___boxed), 6, 1);
lean_closure_set(v___f_1872_, 0, v_mvarId_1866_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg(v_mvarId_1866_, v___f_1872_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___boxed(lean_object* v_mvarId_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_){
_start:
{
lean_object* v_res_1881_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq(v_mvarId_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
v_res_1881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1881_, 0, _res.v0);
}
lean_dec(v_a_1879_);
lean_dec_ref(v_a_1878_);
lean_dec(v_a_1877_);
lean_dec_ref(v_a_1876_);
return v_res_1881_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1(lean_object* v_mvarId_1882_, lean_object* v_val_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___redArg(v_mvarId_1882_, v_val_1883_, v___y_1885_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___boxed(lean_object* v_mvarId_1891_, lean_object* v_val_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_){
_start:
{
lean_object* v_res_1898_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1(v_mvarId_1891_, v_val_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_);
v_res_1898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1898_, 0, _res.v0);
}
lean_dec(v___y_1896_);
lean_dec_ref(v___y_1895_);
lean_dec(v___y_1894_);
lean_dec_ref(v___y_1893_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1(lean_object* v_00_u03b2_1899_, lean_object* v_x_1900_, lean_object* v_x_1901_, lean_object* v_x_1902_){
_start:
{
lean_object* v___x_1903_; 
v___x_1903_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1___redArg(v_x_1900_, v_x_1901_, v_x_1902_);
return v___x_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_1904_, lean_object* v_x_1905_, size_t v_x_1906_, size_t v_x_1907_, lean_object* v_x_1908_, lean_object* v_x_1909_){
_start:
{
lean_object* v___x_1910_; 
v___x_1910_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___redArg(v_x_1905_, v_x_1906_, v_x_1907_, v_x_1908_, v_x_1909_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1911_, lean_object* v_x_1912_, lean_object* v_x_1913_, lean_object* v_x_1914_, lean_object* v_x_1915_, lean_object* v_x_1916_){
_start:
{
size_t v_x_2417__boxed_1917_; size_t v_x_2418__boxed_1918_; lean_object* v_res_1919_; 
v_x_2417__boxed_1917_ = lean_unbox_usize(v_x_1913_);
lean_dec(v_x_1913_);
v_x_2418__boxed_1918_ = lean_unbox_usize(v_x_1914_);
lean_dec(v_x_1914_);
v_res_1919_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2(v_00_u03b2_1911_, v_x_1912_, v_x_2417__boxed_1917_, v_x_2418__boxed_1918_, v_x_1915_, v_x_1916_);
return v_res_1919_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_1920_, lean_object* v_n_1921_, lean_object* v_k_1922_, lean_object* v_v_1923_){
_start:
{
lean_object* v___x_1924_; 
v___x_1924_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3___redArg(v_n_1921_, v_k_1922_, v_v_1923_);
return v___x_1924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1925_, size_t v_depth_1926_, lean_object* v_keys_1927_, lean_object* v_vals_1928_, lean_object* v_heq_1929_, lean_object* v_i_1930_, lean_object* v_entries_1931_){
_start:
{
lean_object* v___x_1932_; 
v___x_1932_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___redArg(v_depth_1926_, v_keys_1927_, v_vals_1928_, v_i_1930_, v_entries_1931_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_1933_, lean_object* v_depth_1934_, lean_object* v_keys_1935_, lean_object* v_vals_1936_, lean_object* v_heq_1937_, lean_object* v_i_1938_, lean_object* v_entries_1939_){
_start:
{
size_t v_depth_boxed_1940_; lean_object* v_res_1941_; 
v_depth_boxed_1940_ = lean_unbox_usize(v_depth_1934_);
lean_dec(v_depth_1934_);
v_res_1941_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__4(v_00_u03b2_1933_, v_depth_boxed_1940_, v_keys_1935_, v_vals_1936_, v_heq_1937_, v_i_1938_, v_entries_1939_);
lean_dec_ref(v_vals_1936_);
lean_dec_ref(v_keys_1935_);
return v_res_1941_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_1942_, lean_object* v_x_1943_, lean_object* v_x_1944_, lean_object* v_x_1945_, lean_object* v_x_1946_){
_start:
{
lean_object* v___x_1947_; 
v___x_1947_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(v_x_1943_, v_x_1944_, v_x_1945_, v_x_1946_);
return v___x_1947_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__0(lean_object* v_declNameNonRec_1948_, lean_object* v_numFixed_1949_, lean_object* v_x_1950_){
_start:
{
uint8_t v___x_1951_; 
v___x_1951_ = l_Lean_Expr_isAppOfArity(v_x_1950_, v_declNameNonRec_1948_, v_numFixed_1949_);
return v___x_1951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__0___boxed(lean_object* v_declNameNonRec_1952_, lean_object* v_numFixed_1953_, lean_object* v_x_1954_){
_start:
{
uint8_t v_res_1955_; lean_object* v_r_1956_; 
v_res_1955_ = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__0(v_declNameNonRec_1952_, v_numFixed_1953_, v_x_1954_);
lean_dec_ref(v_x_1954_);
lean_dec(v_declNameNonRec_1952_);
v_r_1956_ = lean_box(v_res_1955_);
return v_r_1956_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
v___x_1958_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__6));
v___x_1959_ = lean_unsigned_to_nat(41u);
v___x_1960_ = lean_unsigned_to_nat(138u);
v___x_1961_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__0));
v___x_1962_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__0));
v___x_1963_ = l_mkPanicMessageWithDecl(v___x_1962_, v___x_1961_, v___x_1960_, v___x_1959_, v___x_1958_);
return v___x_1963_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1964_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__1___closed__6));
v___x_1965_ = lean_unsigned_to_nat(51u);
v___x_1966_ = lean_unsigned_to_nat(144u);
v___x_1967_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__0));
v___x_1968_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq___lam__0___closed__0));
v___x_1969_ = l_mkPanicMessageWithDecl(v___x_1968_, v___x_1967_, v___x_1966_, v___x_1965_, v___x_1964_);
return v___x_1969_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__6(void){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; 
v___x_1974_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__5));
v___x_1975_ = l_Lean_stringToMessageData(v___x_1974_);
return v___x_1975_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__8(void){
_start:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1977_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__7));
v___x_1978_ = l_Lean_stringToMessageData(v___x_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1(lean_object* v_mvarId_1979_, lean_object* v___f_1980_, lean_object* v_fixEq_1981_, lean_object* v_declNameNonRec_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_){
_start:
{
lean_object* v___y_1988_; uint8_t v___y_1989_; 
lean_inc(v_mvarId_1979_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_1979_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v___y_1988_ = _res.v0;
v___y_1989_ = _res.v1;
}
if (v___y_1989_ == 0)
{
lean_object* v___x_1990_; lean_object* v___x_1991_; uint8_t v___x_1992_; 
v___x_1990_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix___lam__1___closed__0));
v___x_1991_ = lean_unsigned_to_nat(3u);
v___x_1992_ = l_Lean_Expr_isAppOfArity(v___y_1988_, v___x_1990_, v___x_1991_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; 
lean_dec(v___y_1988_);
lean_dec(v_declNameNonRec_1982_);
lean_dec(v_fixEq_1981_);
lean_dec(v_mvarId_1979_);
v___x_1993_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__1, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__1);
return l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0(v___x_1993_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
}
else
{
lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1996_ = l_Lean_Expr_appFn_x21(v___y_1988_);
v___x_1997_ = l_Lean_Expr_appArg_x21(v___x_1996_);
lean_dec_ref(v___x_1996_);
v___x_1998_ = lean_find_expr(v___f_1980_, v___x_1997_);
if (lean_obj_tag(v___x_1998_) == 1)
{
lean_object* v_val_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
lean_dec(v_declNameNonRec_1982_);
v_val_1999_ = lean_ctor_get(v___x_1998_, 0);
lean_inc_n(v_val_1999_, 2);
lean_dec_ref_known(v___x_1998_, 1);
v___x_2000_ = l_Lean_Expr_appArg_x21(v___y_1988_);
lean_dec(v___y_1988_);
v___x_2001_ = lean_infer_type(v_val_1999_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
if (lean_ptr_tag(v___x_2001_) == 0)
{
lean_object* v_a_2002_; lean_object* v___x_2003_; lean_object* v___y_2004_; uint8_t v___y_2005_; 
v_a_2002_ = lean_ctor_get(v___x_2001_, 0);
lean_inc(v_a_2002_);
lean_dec_ref_known(v___x_2001_, 1);
v___x_2003_ = lean_box(0);
lean_inc(v_val_1999_);
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v___x_1997_, v_val_1999_, v___x_2003_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v___y_2004_ = _res.v0;
v___y_2005_ = _res.v1;
}
if (v___y_2005_ == 0)
{
lean_object* v___x_2006_; uint8_t v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___y_2013_; uint8_t v___x_2042_; 
v___x_2006_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixUnder___closed__3));
v___x_2007_ = 0;
v___x_2008_ = l_Lean_mkLambda(v___x_2006_, v___x_2007_, v_a_2002_, v___y_2004_);
v___x_2009_ = l_Lean_Expr_getAppFn(v_val_1999_);
v___x_2010_ = l_Lean_Expr_constLevels_x21(v___x_2009_);
lean_dec_ref(v___x_2009_);
v___x_2011_ = l_Lean_mkConst(v_fixEq_1981_, v___x_2010_);
v___x_2042_ = l_Lean_Expr_isApp(v_val_1999_);
if (v___x_2042_ == 0)
{
lean_object* v___x_2043_; 
lean_dec(v_val_1999_);
v___x_2043_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__2___closed__8));
v___y_2013_ = v___x_2043_;
goto v___jp_2012_;
}
else
{
lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2044_ = l_Lean_Expr_getAppNumArgs(v_val_1999_);
v___x_2045_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2044_, v_val_1999_);
lean_dec(v_val_1999_);
lean_dec(v___x_2044_);
v___y_2013_ = v___x_2045_;
goto v___jp_2012_;
}
v___jp_2012_:
{
lean_object* v___x_2014_; lean_object* v___y_2015_; uint8_t v___y_2016_; 
v___x_2014_ = l_Lean_mkAppN(v___x_2011_, v___y_2013_);
lean_dec_ref(v___y_2013_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v___x_2008_, v___x_2014_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v___y_2015_ = _res.v0;
v___y_2016_ = _res.v1;
}
if (v___y_2016_ == 0)
{
lean_object* v___x_2017_; 
lean_inc(v___y_2015_);
v___x_2017_ = lean_infer_type(v___y_2015_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
if (lean_ptr_tag(v___x_2017_) == 0)
{
lean_object* v_a_2018_; uint8_t v___x_2019_; 
v_a_2018_ = lean_ctor_get(v___x_2017_, 0);
lean_inc(v_a_2018_);
lean_dec_ref_known(v___x_2017_, 1);
v___x_2019_ = l_Lean_Expr_isAppOfArity(v_a_2018_, v___x_1990_, v___x_1991_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; 
lean_dec(v_a_2018_);
lean_dec(v___y_2015_);
lean_dec_ref(v___x_2000_);
lean_dec(v_mvarId_1979_);
v___x_2020_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__2, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__2);
return l_panic___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__0(v___x_2020_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
}
else
{
lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___y_2025_; uint8_t v___y_2026_; 
v___x_2023_ = l_Lean_Expr_appArg_x21(v_a_2018_);
lean_dec(v_a_2018_);
v___x_2024_ = l_Lean_Expr_headBeta(v___x_2023_);
lean_dec_ref(v___x_2023_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_2024_, v___x_2000_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
if (v___y_2026_ == 0)
{
lean_object* v___x_2027_; lean_object* v___y_2028_; uint8_t v___y_2029_; 
v___x_2027_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_2025_, v___x_2027_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v___y_2028_ = _res.v0;
v___y_2029_ = _res.v1;
}
if (v___y_2029_ == 0)
{
lean_object* v___y_2030_; uint8_t v___y_2031_; 
lean_inc(v___y_2028_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v___y_2015_, v___y_2028_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v___y_2030_ = _res.v0;
v___y_2031_ = _res.v1;
}
if (v___y_2031_ == 0)
{
lean_object* v___y_2032_; uint8_t v___y_2033_; lean_object* v___x_2034_; uint8_t v_tag_2035_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq_spec__1___redArg(v_mvarId_1979_, v___y_2030_, v___y_1984_);
v___y_2032_ = _res.v0;
v___y_2033_ = _res.v1;
}
lean_dec(v___y_2032_);
v___x_2034_ = l_Lean_Expr_mvarId_x21(v___y_2028_);
lean_dec(v___y_2028_);
v_tag_2035_ = 0;
struct lean_results_1 _res = {v___x_2034_, v_tag_2035_};
return _res;
}
else
{
uint8_t v_tag_2036_; 
lean_dec(v___y_2028_);
lean_dec(v_mvarId_1979_);
v_tag_2036_ = 1;
struct lean_results_1 _res = {v___y_2030_, v_tag_2036_};
return _res;
}
}
else
{
uint8_t v_tag_2037_; 
lean_dec(v___y_2015_);
lean_dec(v_mvarId_1979_);
v_tag_2037_ = 1;
struct lean_results_1 _res = {v___y_2028_, v_tag_2037_};
return _res;
}
}
else
{
uint8_t v_tag_2038_; 
lean_dec(v___y_2015_);
lean_dec(v_mvarId_1979_);
v_tag_2038_ = 1;
struct lean_results_1 _res = {v___y_2025_, v_tag_2038_};
return _res;
}
}
}
else
{
lean_object* v_a_2039_; uint8_t v_tag_2040_; 
lean_dec(v___y_2015_);
lean_dec_ref(v___x_2000_);
lean_dec(v_mvarId_1979_);
v_a_2039_ = lean_ctor_get(v___x_2017_, 0);
lean_inc(v_a_2039_);
lean_dec_ref_known(v___x_2017_, 1);
v_tag_2040_ = 1;
struct lean_results_1 _res = {v_a_2039_, v_tag_2040_};
return _res;
}
}
else
{
uint8_t v_tag_2041_; 
lean_dec_ref(v___x_2000_);
lean_dec(v_mvarId_1979_);
v_tag_2041_ = 1;
struct lean_results_1 _res = {v___y_2015_, v_tag_2041_};
return _res;
}
}
}
else
{
uint8_t v_tag_2046_; 
lean_dec(v_a_2002_);
lean_dec_ref(v___x_2000_);
lean_dec(v_val_1999_);
lean_dec(v_fixEq_1981_);
lean_dec(v_mvarId_1979_);
v_tag_2046_ = 1;
struct lean_results_1 _res = {v___y_2004_, v_tag_2046_};
return _res;
}
}
else
{
lean_object* v_a_2047_; uint8_t v_tag_2048_; 
lean_dec_ref(v___x_2000_);
lean_dec(v_val_1999_);
lean_dec_ref(v___x_1997_);
lean_dec(v_fixEq_1981_);
lean_dec(v_mvarId_1979_);
v_a_2047_ = lean_ctor_get(v___x_2001_, 0);
lean_inc(v_a_2047_);
lean_dec_ref_known(v___x_2001_, 1);
v_tag_2048_ = 1;
struct lean_results_1 _res = {v_a_2047_, v_tag_2048_};
return _res;
}
}
else
{
lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; uint8_t v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___y_2058_; uint8_t v___y_2059_; 
lean_dec(v___x_1998_);
lean_dec_ref(v___x_1997_);
lean_dec(v___y_1988_);
lean_dec(v_fixEq_1981_);
v___x_2049_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__4));
v___x_2050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2050_, 0, v_mvarId_1979_);
v___x_2051_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__6, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__6);
v___x_2052_ = 0;
v___x_2053_ = l_Lean_MessageData_ofConstName(v_declNameNonRec_1982_, v___x_2052_);
v___x_2054_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2051_);
lean_ctor_set(v___x_2054_, 1, v___x_2053_);
v___x_2055_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__8, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___closed__8);
v___x_2056_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2056_, 0, v___x_2054_);
lean_ctor_set(v___x_2056_, 1, v___x_2055_);
v___x_2057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2056_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_2049_, v___x_2050_, v___x_2057_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v___y_2058_ = _res.v0;
v___y_2059_ = _res.v1;
}
lean_dec_ref_known(v___x_2057_, 1);
struct lean_results_1 _res = {v___y_2058_, v___y_2059_};
return _res;
}
}
}
else
{
uint8_t v_tag_2060_; 
lean_dec(v_declNameNonRec_1982_);
lean_dec(v_fixEq_1981_);
lean_dec(v_mvarId_1979_);
v_tag_2060_ = 1;
struct lean_results_1 _res = {v___y_1988_, v_tag_2060_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___boxed(lean_object* v_mvarId_2061_, lean_object* v___f_2062_, lean_object* v_fixEq_2063_, lean_object* v_declNameNonRec_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
lean_object* v_res_2070_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1(v_mvarId_2061_, v___f_2062_, v_fixEq_2063_, v_declNameNonRec_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_);
v_res_2070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2070_, 0, _res.v0);
}
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
lean_dec_ref(v___f_2062_);
return v_res_2070_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith(lean_object* v_declNameNonRec_2071_, lean_object* v_fixEq_2072_, lean_object* v_numFixed_2073_, lean_object* v_mvarId_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_){
_start:
{
lean_object* v___f_2080_; lean_object* v___f_2081_; 
lean_inc(v_declNameNonRec_2071_);
v___f_2080_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2080_, 0, v_declNameNonRec_2071_);
lean_closure_set(v___f_2080_, 1, v_numFixed_2073_);
lean_inc(v_mvarId_2074_);
v___f_2081_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___lam__1___boxed), 9, 4);
lean_closure_set(v___f_2081_, 0, v_mvarId_2074_);
lean_closure_set(v___f_2081_, 1, v___f_2080_);
lean_closure_set(v___f_2081_, 2, v_fixEq_2072_);
lean_closure_set(v___f_2081_, 3, v_declNameNonRec_2071_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix_spec__0___redArg(v_mvarId_2074_, v___f_2081_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith___boxed(lean_object* v_declNameNonRec_2084_, lean_object* v_fixEq_2085_, lean_object* v_numFixed_2086_, lean_object* v_mvarId_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_){
_start:
{
lean_object* v_res_2093_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith(v_declNameNonRec_2084_, v_fixEq_2085_, v_numFixed_2086_, v_mvarId_2087_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_);
v_res_2093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2093_, 0, _res.v0);
}
lean_dec(v_a_2091_);
lean_dec_ref(v_a_2090_);
lean_dec(v_a_2089_);
lean_dec_ref(v_a_2088_);
return v_res_2093_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg(lean_object* v_e_2094_, lean_object* v___y_2095_){
_start:
{
uint8_t v___x_2097_; 
v___x_2097_ = l_Lean_Expr_hasMVar(v_e_2094_);
if (v___x_2097_ == 0)
{
uint8_t v_tag_2098_; 
v_tag_2098_ = 0;
struct lean_results_1 _res = {v_e_2094_, v_tag_2098_};
return _res;
}
else
{
lean_object* v___x_2099_; lean_object* v_mctx_2100_; lean_object* v___x_2101_; lean_object* v_fst_2102_; lean_object* v_snd_2103_; lean_object* v___x_2104_; lean_object* v_cache_2105_; lean_object* v_zetaDeltaFVarIds_2106_; lean_object* v_postponed_2107_; lean_object* v_diag_2108_; lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2117_; 
v___x_2099_ = lean_st_ref_get(v___y_2095_);
v_mctx_2100_ = lean_ctor_get(v___x_2099_, 0);
lean_inc_ref(v_mctx_2100_);
lean_dec(v___x_2099_);
v___x_2101_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2094_, v_mctx_2100_);
v_fst_2102_ = lean_ctor_get(v___x_2101_, 0);
lean_inc(v_fst_2102_);
v_snd_2103_ = lean_ctor_get(v___x_2101_, 1);
lean_inc(v_snd_2103_);
lean_dec_ref(v___x_2101_);
v___x_2104_ = lean_st_ref_take(v___y_2095_);
v_cache_2105_ = lean_ctor_get(v___x_2104_, 1);
v_zetaDeltaFVarIds_2106_ = lean_ctor_get(v___x_2104_, 2);
v_postponed_2107_ = lean_ctor_get(v___x_2104_, 3);
v_diag_2108_ = lean_ctor_get(v___x_2104_, 4);
v_isSharedCheck_2117_ = !lean_is_exclusive(v___x_2104_);
if (v_isSharedCheck_2117_ == 0)
{
lean_object* v_unused_2118_; 
v_unused_2118_ = lean_ctor_get(v___x_2104_, 0);
lean_dec(v_unused_2118_);
v___x_2110_ = v___x_2104_;
v_isShared_2111_ = v_isSharedCheck_2117_;
goto v_resetjp_2109_;
}
else
{
lean_inc(v_diag_2108_);
lean_inc(v_postponed_2107_);
lean_inc(v_zetaDeltaFVarIds_2106_);
lean_inc(v_cache_2105_);
lean_dec(v___x_2104_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2117_;
goto v_resetjp_2109_;
}
v_resetjp_2109_:
{
lean_object* v___x_2113_; 
if (v_isShared_2111_ == 0)
{
lean_ctor_set(v___x_2110_, 0, v_snd_2103_);
v___x_2113_ = v___x_2110_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2116_; 
v_reuseFailAlloc_2116_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2116_, 0, v_snd_2103_);
lean_ctor_set(v_reuseFailAlloc_2116_, 1, v_cache_2105_);
lean_ctor_set(v_reuseFailAlloc_2116_, 2, v_zetaDeltaFVarIds_2106_);
lean_ctor_set(v_reuseFailAlloc_2116_, 3, v_postponed_2107_);
lean_ctor_set(v_reuseFailAlloc_2116_, 4, v_diag_2108_);
v___x_2113_ = v_reuseFailAlloc_2116_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
lean_object* v___x_2114_; uint8_t v_tag_2115_; 
v___x_2114_ = lean_st_ref_put(v___y_2095_, v___x_2113_);
v_tag_2115_ = 0;
struct lean_results_1 _res = {v_fst_2102_, v_tag_2115_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg___boxed(lean_object* v_e_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_){
_start:
{
lean_object* v_res_2122_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg(v_e_2119_, v___y_2120_);
v_res_2122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2122_, 0, _res.v0);
}
lean_dec(v___y_2120_);
return v_res_2122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0(lean_object* v_e_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg(v_e_2123_, v___y_2125_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___boxed(lean_object* v_e_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_){
_start:
{
lean_object* v_res_2137_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0(v_e_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_);
v_res_2137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2137_, 0, _res.v0);
}
lean_dec(v___y_2135_);
lean_dec_ref(v___y_2134_);
lean_dec(v___y_2133_);
lean_dec_ref(v___y_2132_);
return v_res_2137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__2(lean_object* v_opts_2138_, lean_object* v_opt_2139_){
_start:
{
lean_object* v_name_2140_; lean_object* v_defValue_2141_; lean_object* v_map_2142_; lean_object* v___x_2143_; 
v_name_2140_ = lean_ctor_get(v_opt_2139_, 0);
v_defValue_2141_ = lean_ctor_get(v_opt_2139_, 1);
v_map_2142_ = lean_ctor_get(v_opts_2138_, 0);
v___x_2143_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2142_, v_name_2140_);
if (!lean_is_scalar(v___x_2143_))
{
lean_object* v_val_2144_; 
v_val_2144_ = lean_ctor_get(v___x_2143_, 0);
lean_inc(v_val_2144_);
lean_dec_ref_known(v___x_2143_, 1);
if (lean_obj_tag(v_val_2144_) == 3)
{
lean_object* v_v_2145_; 
v_v_2145_ = lean_ctor_get(v_val_2144_, 0);
lean_inc(v_v_2145_);
lean_dec_ref_known(v_val_2144_, 1);
return v_v_2145_;
}
else
{
lean_dec(v_val_2144_);
lean_inc(v_defValue_2141_);
return v_defValue_2141_;
}
}
else
{
lean_inc(v_defValue_2141_);
return v_defValue_2141_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__2___boxed(lean_object* v_opts_2146_, lean_object* v_opt_2147_){
_start:
{
lean_object* v_res_2148_; 
v_res_2148_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__2(v_opts_2146_, v_opt_2147_);
lean_dec_ref(v_opt_2147_);
lean_dec_ref(v_opts_2146_);
return v_res_2148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___redArg(lean_object* v_k_2149_, uint8_t v_allowLevelAssignments_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v___y_2156_; uint8_t v___y_2157_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_2150_, v_k_2149_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_);
v___y_2156_ = _res.v0;
v___y_2157_ = _res.v1;
}
if (v___y_2157_ == 0)
{
uint8_t v_tag_2158_; 
v_tag_2158_ = 0;
struct lean_results_1 _res = {v___y_2156_, v_tag_2158_};
return _res;
}
else
{
uint8_t v_tag_2159_; 
v_tag_2159_ = 1;
struct lean_results_1 _res = {v___y_2156_, v_tag_2159_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___redArg___boxed(lean_object* v_k_2160_, lean_object* v_allowLevelAssignments_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2167_; lean_object* v_res_2168_; 
v_allowLevelAssignments_boxed_2167_ = lean_unbox(v_allowLevelAssignments_2161_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___redArg(v_k_2160_, v_allowLevelAssignments_boxed_2167_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v_res_2168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2168_, 0, _res.v0);
}
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
return v_res_2168_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4(lean_object* v_00_u03b1_2169_, lean_object* v_k_2170_, uint8_t v_allowLevelAssignments_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___redArg(v_k_2170_, v_allowLevelAssignments_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___boxed(lean_object* v_00_u03b1_2179_, lean_object* v_k_2180_, lean_object* v_allowLevelAssignments_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2187_; lean_object* v_res_2188_; 
v_allowLevelAssignments_boxed_2187_ = lean_unbox(v_allowLevelAssignments_2181_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4(v_00_u03b1_2179_, v_k_2180_, v_allowLevelAssignments_boxed_2187_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_);
v_res_2188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2188_, 0, _res.v0);
}
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
lean_dec(v___y_2183_);
lean_dec_ref(v___y_2182_);
return v_res_2188_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0(lean_object* v___x_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_){
_start:
{
lean_object* v_toCold_2198_; lean_object* v_options_2199_; uint8_t v_hasTrace_2200_; 
v_toCold_2198_ = lean_ctor_get(v___y_2195_, 0);
v_options_2199_ = lean_ctor_get(v_toCold_2198_, 2);
v_hasTrace_2200_ = lean_ctor_get_uint8(v_options_2199_, sizeof(void*)*1);
if (v_hasTrace_2200_ == 0)
{
uint8_t v_tag_2201_; lean_object* v___x_2202_; 
lean_dec(v___x_2192_);
v_tag_2201_ = 0;
v___x_2202_ = lean_box(v_hasTrace_2200_);
struct lean_results_1 _res = {v___x_2202_, v_tag_2201_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; uint8_t v_tag_2207_; lean_object* v___x_2208_; 
v_inheritedTraceOptions_2203_ = lean_ctor_get(v_toCold_2198_, 11);
v___x_2204_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__1));
v___x_2205_ = l_Lean_Name_append(v___x_2204_, v___x_2192_);
v___x_2206_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2203_, v_options_2199_, v___x_2205_);
lean_dec(v___x_2205_);
v_tag_2207_ = 0;
v___x_2208_ = lean_box(v___x_2206_);
struct lean_results_1 _res = {v___x_2208_, v_tag_2207_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___boxed(lean_object* v___x_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v_res_2215_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0(v___x_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_);
v_res_2215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2215_, 0, _res.v0);
}
lean_dec(v___y_2213_);
lean_dec_ref(v___y_2212_);
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3_spec__3(lean_object* v_o_2216_, lean_object* v_k_2217_, uint8_t v_v_2218_){
_start:
{
lean_object* v_map_2219_; uint8_t v_hasTrace_2220_; lean_object* v___x_2222_; uint8_t v_isShared_2223_; uint8_t v_isSharedCheck_2234_; 
v_map_2219_ = lean_ctor_get(v_o_2216_, 0);
v_hasTrace_2220_ = lean_ctor_get_uint8(v_o_2216_, sizeof(void*)*1);
v_isSharedCheck_2234_ = !lean_is_exclusive(v_o_2216_);
if (v_isSharedCheck_2234_ == 0)
{
v___x_2222_ = v_o_2216_;
v_isShared_2223_ = v_isSharedCheck_2234_;
goto v_resetjp_2221_;
}
else
{
lean_inc(v_map_2219_);
lean_dec(v_o_2216_);
v___x_2222_ = lean_box(0);
v_isShared_2223_ = v_isSharedCheck_2234_;
goto v_resetjp_2221_;
}
v_resetjp_2221_:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2224_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2224_, 0, v_v_2218_);
lean_inc(v_k_2217_);
v___x_2225_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_2217_, v___x_2224_, v_map_2219_);
if (v_hasTrace_2220_ == 0)
{
lean_object* v___x_2226_; uint8_t v___x_2227_; lean_object* v___x_2229_; 
v___x_2226_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__1));
v___x_2227_ = l_Lean_Name_isPrefixOf(v___x_2226_, v_k_2217_);
lean_dec(v_k_2217_);
if (v_isShared_2223_ == 0)
{
lean_ctor_set(v___x_2222_, 0, v___x_2225_);
v___x_2229_ = v___x_2222_;
goto v_reusejp_2228_;
}
else
{
lean_object* v_reuseFailAlloc_2230_; 
v_reuseFailAlloc_2230_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2230_, 0, v___x_2225_);
v___x_2229_ = v_reuseFailAlloc_2230_;
goto v_reusejp_2228_;
}
v_reusejp_2228_:
{
lean_ctor_set_uint8(v___x_2229_, sizeof(void*)*1, v___x_2227_);
return v___x_2229_;
}
}
else
{
lean_object* v___x_2232_; 
lean_dec(v_k_2217_);
if (v_isShared_2223_ == 0)
{
lean_ctor_set(v___x_2222_, 0, v___x_2225_);
v___x_2232_ = v___x_2222_;
goto v_reusejp_2231_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v___x_2225_);
lean_ctor_set_uint8(v_reuseFailAlloc_2233_, sizeof(void*)*1, v_hasTrace_2220_);
v___x_2232_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2231_;
}
v_reusejp_2231_:
{
return v___x_2232_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3_spec__3___boxed(lean_object* v_o_2235_, lean_object* v_k_2236_, lean_object* v_v_2237_){
_start:
{
uint8_t v_v_boxed_2238_; lean_object* v_res_2239_; 
v_v_boxed_2238_ = lean_unbox(v_v_2237_);
v_res_2239_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3_spec__3(v_o_2235_, v_k_2236_, v_v_boxed_2238_);
return v_res_2239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3(lean_object* v_opts_2240_, lean_object* v_opt_2241_, uint8_t v_val_2242_){
_start:
{
lean_object* v_name_2243_; lean_object* v___x_2244_; 
v_name_2243_ = lean_ctor_get(v_opt_2241_, 0);
lean_inc(v_name_2243_);
lean_dec_ref(v_opt_2241_);
v___x_2244_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3_spec__3(v_opts_2240_, v_name_2243_, v_val_2242_);
return v___x_2244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3___boxed(lean_object* v_opts_2245_, lean_object* v_opt_2246_, lean_object* v_val_2247_){
_start:
{
uint8_t v_val_boxed_2248_; lean_object* v_res_2249_; 
v_val_boxed_2248_ = lean_unbox(v_val_2247_);
v_res_2249_ = l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3(v_opts_2245_, v_opt_2246_, v_val_boxed_2248_);
return v_res_2249_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__1(lean_object* v_mvarId_2250_, uint8_t v___x_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_){
_start:
{
uint16_t v___y_2258_; lean_object* v___y_2259_; lean_object* v_fileName_2260_; lean_object* v_fileMap_2261_; lean_object* v_currNamespace_2262_; lean_object* v_openDecls_2263_; lean_object* v_initHeartbeats_2264_; lean_object* v_maxHeartbeats_2265_; lean_object* v_quotContext_2266_; lean_object* v_currMacroScope_2267_; lean_object* v_cancelTk_x3f_2268_; lean_object* v_inheritedTraceOptions_2269_; lean_object* v_currRecDepth_2270_; lean_object* v_ref_2271_; uint8_t v_suppressElabErrors_2272_; uint8_t v_checkDeprecated_2273_; uint8_t v_isRecordingDeps_2274_; lean_object* v___y_2275_; lean_object* v_toCold_2282_; lean_object* v_currRecDepth_2283_; lean_object* v_ref_2284_; uint8_t v_suppressElabErrors_2285_; uint8_t v_checkDeprecated_2286_; uint8_t v_isRecordingDeps_2287_; lean_object* v_fileName_2288_; lean_object* v_fileMap_2289_; lean_object* v_options_2290_; lean_object* v_currNamespace_2291_; lean_object* v_openDecls_2292_; lean_object* v_initHeartbeats_2293_; lean_object* v_maxHeartbeats_2294_; lean_object* v_quotContext_2295_; lean_object* v_currMacroScope_2296_; lean_object* v_cancelTk_x3f_2297_; lean_object* v_inheritedTraceOptions_2298_; uint8_t v___y_2300_; uint16_t v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2325_; 
v_toCold_2282_ = lean_ctor_get(v___y_2254_, 0);
v_currRecDepth_2283_ = lean_ctor_get(v___y_2254_, 1);
v_ref_2284_ = lean_ctor_get(v___y_2254_, 2);
v_suppressElabErrors_2285_ = lean_ctor_get_uint8(v___y_2254_, sizeof(void*)*3 + 2);
v_checkDeprecated_2286_ = lean_ctor_get_uint8(v___y_2254_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2287_ = lean_ctor_get_uint8(v___y_2254_, sizeof(void*)*3 + 4);
v_fileName_2288_ = lean_ctor_get(v_toCold_2282_, 0);
v_fileMap_2289_ = lean_ctor_get(v_toCold_2282_, 1);
v_options_2290_ = lean_ctor_get(v_toCold_2282_, 2);
v_currNamespace_2291_ = lean_ctor_get(v_toCold_2282_, 4);
v_openDecls_2292_ = lean_ctor_get(v_toCold_2282_, 5);
v_initHeartbeats_2293_ = lean_ctor_get(v_toCold_2282_, 6);
v_maxHeartbeats_2294_ = lean_ctor_get(v_toCold_2282_, 7);
v_quotContext_2295_ = lean_ctor_get(v_toCold_2282_, 8);
v_currMacroScope_2296_ = lean_ctor_get(v_toCold_2282_, 9);
v_cancelTk_x3f_2297_ = lean_ctor_get(v_toCold_2282_, 10);
v_inheritedTraceOptions_2298_ = lean_ctor_get(v_toCold_2282_, 11);
if (v_isRecordingDeps_2287_ == 0)
{
lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2335_ = l_Lean_Meta_smartUnfolding;
lean_inc_ref(v_options_2290_);
v___x_2336_ = l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3(v_options_2290_, v___x_2335_, v_isRecordingDeps_2287_);
v___y_2325_ = v___x_2336_;
goto v___jp_2324_;
}
else
{
lean_object* v___x_2337_; 
lean_inc_ref(v_options_2290_);
v___x_2337_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_2290_);
v___y_2325_ = v___x_2337_;
goto v___jp_2324_;
}
v___jp_2257_:
{
lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___y_2280_; uint8_t v___y_2281_; 
v___x_2276_ = l_Lean_maxRecDepth;
v___x_2277_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__2(v___y_2259_, v___x_2276_);
v___x_2278_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2278_, 0, v_fileName_2260_);
lean_ctor_set(v___x_2278_, 1, v_fileMap_2261_);
lean_ctor_set(v___x_2278_, 2, v___y_2259_);
lean_ctor_set(v___x_2278_, 3, v___x_2277_);
lean_ctor_set(v___x_2278_, 4, v_currNamespace_2262_);
lean_ctor_set(v___x_2278_, 5, v_openDecls_2263_);
lean_ctor_set(v___x_2278_, 6, v_initHeartbeats_2264_);
lean_ctor_set(v___x_2278_, 7, v_maxHeartbeats_2265_);
lean_ctor_set(v___x_2278_, 8, v_quotContext_2266_);
lean_ctor_set(v___x_2278_, 9, v_currMacroScope_2267_);
lean_ctor_set(v___x_2278_, 10, v_cancelTk_x3f_2268_);
lean_ctor_set(v___x_2278_, 11, v_inheritedTraceOptions_2269_);
lean_inc(v_ref_2271_);
lean_inc(v_currRecDepth_2270_);
v___x_2279_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2279_, 0, v___x_2278_);
lean_ctor_set(v___x_2279_, 1, v_currRecDepth_2270_);
lean_ctor_set(v___x_2279_, 2, v_ref_2271_);
lean_ctor_set_uint16(v___x_2279_, sizeof(void*)*3, v___y_2258_);
lean_ctor_set_uint8(v___x_2279_, sizeof(void*)*3 + 2, v_suppressElabErrors_2272_);
lean_ctor_set_uint8(v___x_2279_, sizeof(void*)*3 + 3, v_checkDeprecated_2273_);
lean_ctor_set_uint8(v___x_2279_, sizeof(void*)*3 + 4, v_isRecordingDeps_2274_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v_mvarId_2250_, v___x_2251_, v___y_2252_, v___y_2253_, v___x_2279_, v___y_2275_);
v___y_2280_ = _res.v0;
v___y_2281_ = _res.v1;
}
lean_dec_ref_known(v___x_2279_, 3);
struct lean_results_1 _res = {v___y_2280_, v___y_2281_};
return _res;
}
v___jp_2299_:
{
lean_object* v___x_2303_; lean_object* v_env_2304_; lean_object* v_nextMacroScope_2305_; lean_object* v_ngen_2306_; lean_object* v_auxDeclNGen_2307_; lean_object* v_traceState_2308_; lean_object* v_recordedDeps_2309_; lean_object* v_messages_2310_; lean_object* v_infoState_2311_; lean_object* v_snapshotTasks_2312_; lean_object* v___x_2314_; uint8_t v_isShared_2315_; uint8_t v_isSharedCheck_2322_; 
v___x_2303_ = lean_st_ref_take(v___y_2255_);
v_env_2304_ = lean_ctor_get(v___x_2303_, 0);
v_nextMacroScope_2305_ = lean_ctor_get(v___x_2303_, 1);
v_ngen_2306_ = lean_ctor_get(v___x_2303_, 2);
v_auxDeclNGen_2307_ = lean_ctor_get(v___x_2303_, 3);
v_traceState_2308_ = lean_ctor_get(v___x_2303_, 4);
v_recordedDeps_2309_ = lean_ctor_get(v___x_2303_, 6);
v_messages_2310_ = lean_ctor_get(v___x_2303_, 7);
v_infoState_2311_ = lean_ctor_get(v___x_2303_, 8);
v_snapshotTasks_2312_ = lean_ctor_get(v___x_2303_, 9);
v_isSharedCheck_2322_ = !lean_is_exclusive(v___x_2303_);
if (v_isSharedCheck_2322_ == 0)
{
lean_object* v_unused_2323_; 
v_unused_2323_ = lean_ctor_get(v___x_2303_, 5);
lean_dec(v_unused_2323_);
v___x_2314_ = v___x_2303_;
v_isShared_2315_ = v_isSharedCheck_2322_;
goto v_resetjp_2313_;
}
else
{
lean_inc(v_snapshotTasks_2312_);
lean_inc(v_infoState_2311_);
lean_inc(v_messages_2310_);
lean_inc(v_recordedDeps_2309_);
lean_inc(v_traceState_2308_);
lean_inc(v_auxDeclNGen_2307_);
lean_inc(v_ngen_2306_);
lean_inc(v_nextMacroScope_2305_);
lean_inc(v_env_2304_);
lean_dec(v___x_2303_);
v___x_2314_ = lean_box(0);
v_isShared_2315_ = v_isSharedCheck_2322_;
goto v_resetjp_2313_;
}
v_resetjp_2313_:
{
lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2319_; 
v___x_2316_ = l_Lean_Kernel_enableDiag(v_env_2304_, v___y_2300_);
v___x_2317_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3);
if (v_isShared_2315_ == 0)
{
lean_ctor_set(v___x_2314_, 5, v___x_2317_);
lean_ctor_set(v___x_2314_, 0, v___x_2316_);
v___x_2319_ = v___x_2314_;
goto v_reusejp_2318_;
}
else
{
lean_object* v_reuseFailAlloc_2321_; 
v_reuseFailAlloc_2321_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2321_, 0, v___x_2316_);
lean_ctor_set(v_reuseFailAlloc_2321_, 1, v_nextMacroScope_2305_);
lean_ctor_set(v_reuseFailAlloc_2321_, 2, v_ngen_2306_);
lean_ctor_set(v_reuseFailAlloc_2321_, 3, v_auxDeclNGen_2307_);
lean_ctor_set(v_reuseFailAlloc_2321_, 4, v_traceState_2308_);
lean_ctor_set(v_reuseFailAlloc_2321_, 5, v___x_2317_);
lean_ctor_set(v_reuseFailAlloc_2321_, 6, v_recordedDeps_2309_);
lean_ctor_set(v_reuseFailAlloc_2321_, 7, v_messages_2310_);
lean_ctor_set(v_reuseFailAlloc_2321_, 8, v_infoState_2311_);
lean_ctor_set(v_reuseFailAlloc_2321_, 9, v_snapshotTasks_2312_);
v___x_2319_ = v_reuseFailAlloc_2321_;
goto v_reusejp_2318_;
}
v_reusejp_2318_:
{
lean_object* v___x_2320_; 
v___x_2320_ = lean_st_ref_put(v___y_2255_, v___x_2319_);
lean_inc_ref(v_inheritedTraceOptions_2298_);
lean_inc(v_cancelTk_x3f_2297_);
lean_inc(v_currMacroScope_2296_);
lean_inc(v_quotContext_2295_);
lean_inc(v_maxHeartbeats_2294_);
lean_inc(v_initHeartbeats_2293_);
lean_inc(v_openDecls_2292_);
lean_inc(v_currNamespace_2291_);
lean_inc_ref(v_fileMap_2289_);
lean_inc_ref(v_fileName_2288_);
v___y_2258_ = v___y_2301_;
v___y_2259_ = v___y_2302_;
v_fileName_2260_ = v_fileName_2288_;
v_fileMap_2261_ = v_fileMap_2289_;
v_currNamespace_2262_ = v_currNamespace_2291_;
v_openDecls_2263_ = v_openDecls_2292_;
v_initHeartbeats_2264_ = v_initHeartbeats_2293_;
v_maxHeartbeats_2265_ = v_maxHeartbeats_2294_;
v_quotContext_2266_ = v_quotContext_2295_;
v_currMacroScope_2267_ = v_currMacroScope_2296_;
v_cancelTk_x3f_2268_ = v_cancelTk_x3f_2297_;
v_inheritedTraceOptions_2269_ = v_inheritedTraceOptions_2298_;
v_currRecDepth_2270_ = v_currRecDepth_2283_;
v_ref_2271_ = v_ref_2284_;
v_suppressElabErrors_2272_ = v_suppressElabErrors_2285_;
v_checkDeprecated_2273_ = v_checkDeprecated_2286_;
v_isRecordingDeps_2274_ = v_isRecordingDeps_2287_;
v___y_2275_ = v___y_2255_;
goto v___jp_2257_;
}
}
}
v___jp_2324_:
{
uint16_t v___x_2326_; lean_object* v___x_2327_; lean_object* v_env_2328_; uint8_t v___x_2329_; uint16_t v___x_2330_; uint16_t v___x_2331_; uint16_t v___x_2332_; uint8_t v___x_2333_; 
v___x_2326_ = l_Lean_OptionFlags_ofOptions(v___y_2325_);
v___x_2327_ = lean_st_ref_get(v___y_2255_);
v_env_2328_ = lean_ctor_get(v___x_2327_, 0);
lean_inc_ref(v_env_2328_);
lean_dec(v___x_2327_);
v___x_2329_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_2328_);
lean_dec_ref(v_env_2328_);
v___x_2330_ = 512;
v___x_2331_ = lean_uint16_land(v___x_2326_, v___x_2330_);
v___x_2332_ = 0;
v___x_2333_ = lean_uint16_dec_eq(v___x_2331_, v___x_2332_);
if (v___x_2333_ == 0)
{
if (v___x_2329_ == 0)
{
v___y_2300_ = v___x_2251_;
v___y_2301_ = v___x_2326_;
v___y_2302_ = v___y_2325_;
goto v___jp_2299_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_2298_);
lean_inc(v_cancelTk_x3f_2297_);
lean_inc(v_currMacroScope_2296_);
lean_inc(v_quotContext_2295_);
lean_inc(v_maxHeartbeats_2294_);
lean_inc(v_initHeartbeats_2293_);
lean_inc(v_openDecls_2292_);
lean_inc(v_currNamespace_2291_);
lean_inc_ref(v_fileMap_2289_);
lean_inc_ref(v_fileName_2288_);
v___y_2258_ = v___x_2326_;
v___y_2259_ = v___y_2325_;
v_fileName_2260_ = v_fileName_2288_;
v_fileMap_2261_ = v_fileMap_2289_;
v_currNamespace_2262_ = v_currNamespace_2291_;
v_openDecls_2263_ = v_openDecls_2292_;
v_initHeartbeats_2264_ = v_initHeartbeats_2293_;
v_maxHeartbeats_2265_ = v_maxHeartbeats_2294_;
v_quotContext_2266_ = v_quotContext_2295_;
v_currMacroScope_2267_ = v_currMacroScope_2296_;
v_cancelTk_x3f_2268_ = v_cancelTk_x3f_2297_;
v_inheritedTraceOptions_2269_ = v_inheritedTraceOptions_2298_;
v_currRecDepth_2270_ = v_currRecDepth_2283_;
v_ref_2271_ = v_ref_2284_;
v_suppressElabErrors_2272_ = v_suppressElabErrors_2285_;
v_checkDeprecated_2273_ = v_checkDeprecated_2286_;
v_isRecordingDeps_2274_ = v_isRecordingDeps_2287_;
v___y_2275_ = v___y_2255_;
goto v___jp_2257_;
}
}
else
{
if (v___x_2329_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_2298_);
lean_inc(v_cancelTk_x3f_2297_);
lean_inc(v_currMacroScope_2296_);
lean_inc(v_quotContext_2295_);
lean_inc(v_maxHeartbeats_2294_);
lean_inc(v_initHeartbeats_2293_);
lean_inc(v_openDecls_2292_);
lean_inc(v_currNamespace_2291_);
lean_inc_ref(v_fileMap_2289_);
lean_inc_ref(v_fileName_2288_);
v___y_2258_ = v___x_2326_;
v___y_2259_ = v___y_2325_;
v_fileName_2260_ = v_fileName_2288_;
v_fileMap_2261_ = v_fileMap_2289_;
v_currNamespace_2262_ = v_currNamespace_2291_;
v_openDecls_2263_ = v_openDecls_2292_;
v_initHeartbeats_2264_ = v_initHeartbeats_2293_;
v_maxHeartbeats_2265_ = v_maxHeartbeats_2294_;
v_quotContext_2266_ = v_quotContext_2295_;
v_currMacroScope_2267_ = v_currMacroScope_2296_;
v_cancelTk_x3f_2268_ = v_cancelTk_x3f_2297_;
v_inheritedTraceOptions_2269_ = v_inheritedTraceOptions_2298_;
v_currRecDepth_2270_ = v_currRecDepth_2283_;
v_ref_2271_ = v_ref_2284_;
v_suppressElabErrors_2272_ = v_suppressElabErrors_2285_;
v_checkDeprecated_2273_ = v_checkDeprecated_2286_;
v_isRecordingDeps_2274_ = v_isRecordingDeps_2287_;
v___y_2275_ = v___y_2255_;
goto v___jp_2257_;
}
else
{
uint8_t v___x_2334_; 
v___x_2334_ = 0;
v___y_2300_ = v___x_2334_;
v___y_2301_ = v___x_2326_;
v___y_2302_ = v___y_2325_;
goto v___jp_2299_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__1___boxed(lean_object* v_mvarId_2338_, lean_object* v___x_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_){
_start:
{
uint8_t v___x_9683__boxed_2345_; lean_object* v_res_2346_; 
v___x_9683__boxed_2345_ = lean_unbox(v___x_2339_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__1(v_mvarId_2338_, v___x_9683__boxed_2345_, v___y_2340_, v___y_2341_, v___y_2342_, v___y_2343_);
v_res_2346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2346_, 0, _res.v0);
}
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
lean_dec(v___y_2341_);
lean_dec_ref(v___y_2340_);
return v_res_2346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1(lean_object* v_cls_2350_, lean_object* v_msg_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_){
_start:
{
lean_object* v_ref_2357_; lean_object* v___y_2358_; uint8_t v___y_2359_; lean_object* v___x_2360_; lean_object* v_traceState_2361_; lean_object* v_env_2362_; lean_object* v_nextMacroScope_2363_; lean_object* v_ngen_2364_; lean_object* v_auxDeclNGen_2365_; lean_object* v_cache_2366_; lean_object* v_recordedDeps_2367_; lean_object* v_messages_2368_; lean_object* v_infoState_2369_; lean_object* v_snapshotTasks_2370_; lean_object* v___x_2372_; uint8_t v_isShared_2373_; uint8_t v_isSharedCheck_2398_; 
v_ref_2357_ = lean_ctor_get(v___y_2354_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0_spec__0(v_msg_2351_, v___y_2352_, v___y_2353_, v___y_2354_, v___y_2355_);
v___y_2358_ = _res.v0;
v___y_2359_ = _res.v1;
}
v___x_2360_ = lean_st_ref_take(v___y_2355_);
v_traceState_2361_ = lean_ctor_get(v___x_2360_, 4);
v_env_2362_ = lean_ctor_get(v___x_2360_, 0);
v_nextMacroScope_2363_ = lean_ctor_get(v___x_2360_, 1);
v_ngen_2364_ = lean_ctor_get(v___x_2360_, 2);
v_auxDeclNGen_2365_ = lean_ctor_get(v___x_2360_, 3);
v_cache_2366_ = lean_ctor_get(v___x_2360_, 5);
v_recordedDeps_2367_ = lean_ctor_get(v___x_2360_, 6);
v_messages_2368_ = lean_ctor_get(v___x_2360_, 7);
v_infoState_2369_ = lean_ctor_get(v___x_2360_, 8);
v_snapshotTasks_2370_ = lean_ctor_get(v___x_2360_, 9);
v_isSharedCheck_2398_ = !lean_is_exclusive(v___x_2360_);
if (v_isSharedCheck_2398_ == 0)
{
v___x_2372_ = v___x_2360_;
v_isShared_2373_ = v_isSharedCheck_2398_;
goto v_resetjp_2371_;
}
else
{
lean_inc(v_snapshotTasks_2370_);
lean_inc(v_infoState_2369_);
lean_inc(v_messages_2368_);
lean_inc(v_recordedDeps_2367_);
lean_inc(v_cache_2366_);
lean_inc(v_traceState_2361_);
lean_inc(v_auxDeclNGen_2365_);
lean_inc(v_ngen_2364_);
lean_inc(v_nextMacroScope_2363_);
lean_inc(v_env_2362_);
lean_dec(v___x_2360_);
v___x_2372_ = lean_box(0);
v_isShared_2373_ = v_isSharedCheck_2398_;
goto v_resetjp_2371_;
}
v_resetjp_2371_:
{
uint64_t v_tid_2374_; lean_object* v_traces_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2397_; 
v_tid_2374_ = lean_ctor_get_uint64(v_traceState_2361_, sizeof(void*)*1);
v_traces_2375_ = lean_ctor_get(v_traceState_2361_, 0);
v_isSharedCheck_2397_ = !lean_is_exclusive(v_traceState_2361_);
if (v_isSharedCheck_2397_ == 0)
{
v___x_2377_ = v_traceState_2361_;
v_isShared_2378_ = v_isSharedCheck_2397_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_traces_2375_);
lean_dec(v_traceState_2361_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2397_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v___x_2379_; lean_object* v___x_2380_; double v___x_2381_; uint8_t v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2390_; 
v___x_2379_ = lean_box(0);
v___x_2380_ = lean_box(0);
v___x_2381_ = lean_float_of_bits(0ULL);
v___x_2382_ = 0;
v___x_2383_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___closed__0));
v___x_2384_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2384_, 0, v_cls_2350_);
lean_ctor_set(v___x_2384_, 1, v___x_2380_);
lean_ctor_set(v___x_2384_, 2, v___x_2383_);
lean_ctor_set_float(v___x_2384_, sizeof(void*)*3, v___x_2381_);
lean_ctor_set_float(v___x_2384_, sizeof(void*)*3 + 8, v___x_2381_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 16, v___x_2382_);
v___x_2385_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___closed__1));
v___x_2386_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2386_, 0, v___x_2384_);
lean_ctor_set(v___x_2386_, 1, v___y_2358_);
lean_ctor_set(v___x_2386_, 2, v___x_2385_);
lean_inc(v_ref_2357_);
v___x_2387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2387_, 0, v_ref_2357_);
lean_ctor_set(v___x_2387_, 1, v___x_2386_);
v___x_2388_ = l_Lean_PersistentArray_push___redArg(v_traces_2375_, v___x_2387_);
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 0, v___x_2388_);
v___x_2390_ = v___x_2377_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v___x_2388_);
lean_ctor_set_uint64(v_reuseFailAlloc_2396_, sizeof(void*)*1, v_tid_2374_);
v___x_2390_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
lean_object* v___x_2392_; 
if (v_isShared_2373_ == 0)
{
lean_ctor_set(v___x_2372_, 4, v___x_2390_);
v___x_2392_ = v___x_2372_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2395_; 
v_reuseFailAlloc_2395_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2395_, 0, v_env_2362_);
lean_ctor_set(v_reuseFailAlloc_2395_, 1, v_nextMacroScope_2363_);
lean_ctor_set(v_reuseFailAlloc_2395_, 2, v_ngen_2364_);
lean_ctor_set(v_reuseFailAlloc_2395_, 3, v_auxDeclNGen_2365_);
lean_ctor_set(v_reuseFailAlloc_2395_, 4, v___x_2390_);
lean_ctor_set(v_reuseFailAlloc_2395_, 5, v_cache_2366_);
lean_ctor_set(v_reuseFailAlloc_2395_, 6, v_recordedDeps_2367_);
lean_ctor_set(v_reuseFailAlloc_2395_, 7, v_messages_2368_);
lean_ctor_set(v_reuseFailAlloc_2395_, 8, v_infoState_2369_);
lean_ctor_set(v_reuseFailAlloc_2395_, 9, v_snapshotTasks_2370_);
v___x_2392_ = v_reuseFailAlloc_2395_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
lean_object* v___x_2393_; uint8_t v_tag_2394_; 
v___x_2393_ = lean_st_ref_put(v___y_2355_, v___x_2392_);
v_tag_2394_ = 0;
struct lean_results_1 _res = {v___x_2379_, v_tag_2394_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1___boxed(lean_object* v_cls_2399_, lean_object* v_msg_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_){
_start:
{
lean_object* v_res_2406_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1(v_cls_2399_, v_msg_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_);
v_res_2406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2406_, 0, _res.v0);
}
lean_dec(v___y_2404_);
lean_dec_ref(v___y_2403_);
lean_dec(v___y_2402_);
lean_dec_ref(v___y_2401_);
return v_res_2406_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2408_; lean_object* v___x_2409_; 
v___x_2408_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__0));
v___x_2409_ = l_Lean_stringToMessageData(v___x_2408_);
return v___x_2409_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
v___x_2411_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__2));
v___x_2412_ = l_Lean_stringToMessageData(v___x_2411_);
return v___x_2412_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5(void){
_start:
{
lean_object* v___x_2414_; lean_object* v___x_2415_; 
v___x_2414_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__4));
v___x_2415_ = l_Lean_stringToMessageData(v___x_2414_);
return v___x_2415_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2(lean_object* v_a_2416_, lean_object* v___x_2417_, lean_object* v___f_2418_, lean_object* v_fixEq_x3f_2419_, lean_object* v_declName_2420_, lean_object* v___x_2421_, lean_object* v___x_2422_, lean_object* v_fixedParamPerms_2423_, lean_object* v_declNameNonRec_2424_, lean_object* v_____r_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_){
_start:
{
lean_object* v___y_2432_; lean_object* v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v_mvarId_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v___y_2487_; 
if (lean_obj_tag(v_fixEq_x3f_2419_) == 1)
{
lean_object* v_val_2505_; lean_object* v___y_2506_; uint8_t v___y_2507_; 
v_val_2505_ = lean_ctor_get(v_fixEq_x3f_2419_, 0);
lean_inc(v_val_2505_);
lean_dec_ref_known(v_fixEq_x3f_2419_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix(v_declName_2420_, v___x_2421_, v___x_2422_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
v___y_2506_ = _res.v0;
v___y_2507_ = _res.v1;
}
if (v___y_2507_ == 0)
{
lean_object* v___y_2509_; lean_object* v___y_2510_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___x_2517_; 
lean_inc_ref(v___f_2418_);
lean_inc(v___y_2429_);
lean_inc_ref(v___y_2428_);
lean_inc(v___y_2427_);
lean_inc_ref(v___y_2426_);
v___x_2517_ = lean_apply_5(v___f_2418_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, lean_box(0));
if (lean_ptr_tag(v___x_2517_) == 0)
{
lean_object* v_a_2518_; lean_object* v___x_2520_; uint8_t v_isShared_2521_; uint8_t v_isSharedCheck_2531_; 
v_a_2518_ = lean_ctor_get(v___x_2517_, 0);
v_isSharedCheck_2531_ = !lean_is_exclusive(v___x_2517_);
if (v_isSharedCheck_2531_ == 0)
{
v___x_2520_ = v___x_2517_;
v_isShared_2521_ = v_isSharedCheck_2531_;
goto v_resetjp_2519_;
}
else
{
lean_inc(v_a_2518_);
lean_dec(v___x_2517_);
v___x_2520_ = lean_box(0);
v_isShared_2521_ = v_isSharedCheck_2531_;
goto v_resetjp_2519_;
}
v_resetjp_2519_:
{
uint8_t v___x_2522_; 
v___x_2522_ = lean_unbox(v_a_2518_);
lean_dec(v_a_2518_);
if (v___x_2522_ == 0)
{
lean_del_object(v___x_2520_);
v___y_2509_ = v___y_2426_;
v___y_2510_ = v___y_2427_;
v___y_2511_ = v___y_2428_;
v___y_2512_ = v___y_2429_;
goto v___jp_2508_;
}
else
{
lean_object* v___x_2523_; lean_object* v___x_2525_; 
v___x_2523_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5);
lean_inc(v___y_2506_);
if (v_isShared_2521_ == 0)
{
lean_ctor_set_tag(v___x_2520_, 2);
lean_ctor_set(v___x_2520_, 0, v___y_2506_);
v___x_2525_ = v___x_2520_;
goto v_reusejp_2524_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v___y_2506_);
v___x_2525_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2524_;
}
v_reusejp_2524_:
{
lean_object* v___x_2526_; lean_object* v___y_2527_; uint8_t v___y_2528_; 
v___x_2526_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2526_, 0, v___x_2523_);
lean_ctor_set(v___x_2526_, 1, v___x_2525_);
lean_inc(v___x_2417_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1(v___x_2417_, v___x_2526_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
v___y_2527_ = _res.v0;
v___y_2528_ = _res.v1;
}
if (v___y_2528_ == 0)
{
lean_dec(v___y_2527_);
v___y_2509_ = v___y_2426_;
v___y_2510_ = v___y_2427_;
v___y_2511_ = v___y_2428_;
v___y_2512_ = v___y_2429_;
goto v___jp_2508_;
}
else
{
uint8_t v_tag_2529_; 
lean_dec(v___y_2506_);
lean_dec(v_val_2505_);
lean_dec(v_declNameNonRec_2424_);
lean_dec_ref(v_fixedParamPerms_2423_);
lean_dec_ref(v___f_2418_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_tag_2529_ = 1;
struct lean_results_1 _res = {v___y_2527_, v_tag_2529_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_2532_; uint8_t v_tag_2533_; 
lean_dec(v___y_2506_);
lean_dec(v_val_2505_);
lean_dec(v_declNameNonRec_2424_);
lean_dec_ref(v_fixedParamPerms_2423_);
lean_dec_ref(v___f_2418_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_a_2532_ = lean_ctor_get(v___x_2517_, 0);
lean_inc(v_a_2532_);
lean_dec_ref_known(v___x_2517_, 1);
v_tag_2533_ = 1;
struct lean_results_1 _res = {v_a_2532_, v_tag_2533_};
return _res;
}
v___jp_2508_:
{
lean_object* v_numFixed_2513_; lean_object* v___y_2514_; uint8_t v___y_2515_; 
v_numFixed_2513_ = lean_ctor_get(v_fixedParamPerms_2423_, 0);
lean_inc(v_numFixed_2513_);
lean_dec_ref(v_fixedParamPerms_2423_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEqWith(v_declNameNonRec_2424_, v_val_2505_, v_numFixed_2513_, v___y_2506_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_);
v___y_2514_ = _res.v0;
v___y_2515_ = _res.v1;
}
if (v___y_2515_ == 0)
{
v_mvarId_2483_ = v___y_2514_;
v___y_2484_ = v___y_2509_;
v___y_2485_ = v___y_2510_;
v___y_2486_ = v___y_2511_;
v___y_2487_ = v___y_2512_;
goto v___jp_2482_;
}
else
{
uint8_t v_tag_2516_; 
lean_dec_ref(v___f_2418_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_tag_2516_ = 1;
struct lean_results_1 _res = {v___y_2514_, v_tag_2516_};
return _res;
}
}
}
else
{
uint8_t v_tag_2534_; 
lean_dec(v_val_2505_);
lean_dec(v_declNameNonRec_2424_);
lean_dec_ref(v_fixedParamPerms_2423_);
lean_dec_ref(v___f_2418_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_tag_2534_ = 1;
struct lean_results_1 _res = {v___y_2506_, v_tag_2534_};
return _res;
}
}
else
{
lean_object* v___y_2535_; uint8_t v___y_2536_; 
lean_dec_ref(v_fixedParamPerms_2423_);
lean_dec(v___x_2421_);
lean_dec(v_fixEq_x3f_2419_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_deltaLHSUntilFix(v_declName_2420_, v_declNameNonRec_2424_, v___x_2422_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
v___y_2535_ = _res.v0;
v___y_2536_ = _res.v1;
}
if (v___y_2536_ == 0)
{
lean_object* v___y_2538_; lean_object* v___y_2539_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v___x_2545_; 
lean_inc_ref(v___f_2418_);
lean_inc(v___y_2429_);
lean_inc_ref(v___y_2428_);
lean_inc(v___y_2427_);
lean_inc_ref(v___y_2426_);
v___x_2545_ = lean_apply_5(v___f_2418_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, lean_box(0));
if (lean_ptr_tag(v___x_2545_) == 0)
{
lean_object* v_a_2546_; lean_object* v___x_2548_; uint8_t v_isShared_2549_; uint8_t v_isSharedCheck_2559_; 
v_a_2546_ = lean_ctor_get(v___x_2545_, 0);
v_isSharedCheck_2559_ = !lean_is_exclusive(v___x_2545_);
if (v_isSharedCheck_2559_ == 0)
{
v___x_2548_ = v___x_2545_;
v_isShared_2549_ = v_isSharedCheck_2559_;
goto v_resetjp_2547_;
}
else
{
lean_inc(v_a_2546_);
lean_dec(v___x_2545_);
v___x_2548_ = lean_box(0);
v_isShared_2549_ = v_isSharedCheck_2559_;
goto v_resetjp_2547_;
}
v_resetjp_2547_:
{
uint8_t v___x_2550_; 
v___x_2550_ = lean_unbox(v_a_2546_);
lean_dec(v_a_2546_);
if (v___x_2550_ == 0)
{
lean_del_object(v___x_2548_);
v___y_2538_ = v___y_2426_;
v___y_2539_ = v___y_2427_;
v___y_2540_ = v___y_2428_;
v___y_2541_ = v___y_2429_;
goto v___jp_2537_;
}
else
{
lean_object* v___x_2551_; lean_object* v___x_2553_; 
v___x_2551_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__5);
lean_inc(v___y_2535_);
if (v_isShared_2549_ == 0)
{
lean_ctor_set_tag(v___x_2548_, 2);
lean_ctor_set(v___x_2548_, 0, v___y_2535_);
v___x_2553_ = v___x_2548_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2558_; 
v_reuseFailAlloc_2558_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2558_, 0, v___y_2535_);
v___x_2553_ = v_reuseFailAlloc_2558_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
lean_object* v___x_2554_; lean_object* v___y_2555_; uint8_t v___y_2556_; 
v___x_2554_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2554_, 0, v___x_2551_);
lean_ctor_set(v___x_2554_, 1, v___x_2553_);
lean_inc(v___x_2417_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1(v___x_2417_, v___x_2554_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
v___y_2555_ = _res.v0;
v___y_2556_ = _res.v1;
}
if (v___y_2556_ == 0)
{
lean_dec(v___y_2555_);
v___y_2538_ = v___y_2426_;
v___y_2539_ = v___y_2427_;
v___y_2540_ = v___y_2428_;
v___y_2541_ = v___y_2429_;
goto v___jp_2537_;
}
else
{
uint8_t v_tag_2557_; 
lean_dec(v___y_2535_);
lean_dec_ref(v___f_2418_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_tag_2557_ = 1;
struct lean_results_1 _res = {v___y_2555_, v_tag_2557_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_2560_; uint8_t v_tag_2561_; 
lean_dec(v___y_2535_);
lean_dec_ref(v___f_2418_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_a_2560_ = lean_ctor_get(v___x_2545_, 0);
lean_inc(v_a_2560_);
lean_dec_ref_known(v___x_2545_, 1);
v_tag_2561_ = 1;
struct lean_results_1 _res = {v_a_2560_, v_tag_2561_};
return _res;
}
v___jp_2537_:
{
lean_object* v___y_2542_; uint8_t v___y_2543_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_rwFixEq(v___y_2535_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_);
v___y_2542_ = _res.v0;
v___y_2543_ = _res.v1;
}
if (v___y_2543_ == 0)
{
v_mvarId_2483_ = v___y_2542_;
v___y_2484_ = v___y_2538_;
v___y_2485_ = v___y_2539_;
v___y_2486_ = v___y_2540_;
v___y_2487_ = v___y_2541_;
goto v___jp_2482_;
}
else
{
uint8_t v_tag_2544_; 
lean_dec_ref(v___f_2418_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_tag_2544_ = 1;
struct lean_results_1 _res = {v___y_2542_, v_tag_2544_};
return _res;
}
}
}
else
{
uint8_t v_tag_2562_; 
lean_dec_ref(v___f_2418_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_tag_2562_ = 1;
struct lean_results_1 _res = {v___y_2535_, v_tag_2562_};
return _res;
}
}
v___jp_2431_:
{
if (lean_ptr_tag(v___y_2436_) == 0)
{
lean_object* v_toCold_2437_; lean_object* v_options_2438_; uint8_t v_hasTrace_2439_; 
lean_dec_ref_known(v___y_2436_, 1);
v_toCold_2437_ = lean_ctor_get(v___y_2432_, 0);
v_options_2438_ = lean_ctor_get(v_toCold_2437_, 2);
v_hasTrace_2439_ = lean_ctor_get_uint8(v_options_2438_, sizeof(void*)*1);
if (v_hasTrace_2439_ == 0)
{
lean_dec(v___x_2417_);
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg(v_a_2416_, v___y_2435_);
}
else
{
lean_object* v_inheritedTraceOptions_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; uint8_t v___x_2445_; 
v_inheritedTraceOptions_2442_ = lean_ctor_get(v_toCold_2437_, 11);
v___x_2443_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0___closed__1));
lean_inc(v___x_2417_);
v___x_2444_ = l_Lean_Name_append(v___x_2443_, v___x_2417_);
v___x_2445_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2442_, v_options_2438_, v___x_2444_);
lean_dec(v___x_2444_);
if (v___x_2445_ == 0)
{
lean_dec(v___x_2417_);
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg(v_a_2416_, v___y_2435_);
}
else
{
lean_object* v___x_2448_; lean_object* v___y_2449_; uint8_t v___y_2450_; 
v___x_2448_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__1, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__1);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1(v___x_2417_, v___x_2448_, v___y_2434_, v___y_2435_, v___y_2432_, v___y_2433_);
v___y_2449_ = _res.v0;
v___y_2450_ = _res.v1;
}
if (v___y_2450_ == 0)
{
lean_dec(v___y_2449_);
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__0___redArg(v_a_2416_, v___y_2435_);
}
else
{
uint8_t v_tag_2453_; 
lean_dec_ref(v_a_2416_);
v_tag_2453_ = 1;
struct lean_results_1 _res = {v___y_2449_, v_tag_2453_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2454_; uint8_t v_tag_2455_; 
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_a_2454_ = lean_ctor_get(v___y_2436_, 0);
lean_inc(v_a_2454_);
lean_dec_ref_known(v___y_2436_, 1);
v_tag_2455_ = 1;
struct lean_results_1 _res = {v_a_2454_, v_tag_2455_};
return _res;
}
}
v___jp_2456_:
{
lean_object* v___x_2462_; uint8_t v_transparency_2463_; uint8_t v___x_2464_; uint8_t v___x_2465_; uint8_t v___x_2466_; 
v___x_2462_ = l_Lean_Meta_Context_config(v___y_2457_);
v_transparency_2463_ = lean_ctor_get_uint8(v___x_2462_, 9);
lean_dec_ref(v___x_2462_);
v___x_2464_ = 0;
v___x_2465_ = 1;
v___x_2466_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_2463_, v___x_2464_);
if (v___x_2466_ == 0)
{
lean_object* v___x_2467_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__1(v___y_2459_, v___x_2465_, v___y_2457_, v___y_2461_, v___y_2458_, v___y_2460_);
v___x_2467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2467_, 0, _res.v0);
}
v___y_2432_ = v___y_2458_;
v___y_2433_ = v___y_2460_;
v___y_2434_ = v___y_2457_;
v___y_2435_ = v___y_2461_;
v___y_2436_ = v___x_2467_;
goto v___jp_2431_;
}
else
{
lean_object* v_keyedConfig_2468_; uint8_t v_trackZetaDelta_2469_; lean_object* v_zetaDeltaSet_2470_; lean_object* v_lctx_2471_; lean_object* v_localInstances_2472_; lean_object* v_defEqCtx_x3f_2473_; lean_object* v_synthPendingDepth_2474_; lean_object* v_customCanUnfoldPredicate_x3f_2475_; uint8_t v_univApprox_2476_; uint8_t v_inTypeClassResolution_2477_; uint8_t v_cacheInferType_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; 
v_keyedConfig_2468_ = lean_ctor_get(v___y_2457_, 0);
v_trackZetaDelta_2469_ = lean_ctor_get_uint8(v___y_2457_, sizeof(void*)*7);
v_zetaDeltaSet_2470_ = lean_ctor_get(v___y_2457_, 1);
v_lctx_2471_ = lean_ctor_get(v___y_2457_, 2);
v_localInstances_2472_ = lean_ctor_get(v___y_2457_, 3);
v_defEqCtx_x3f_2473_ = lean_ctor_get(v___y_2457_, 4);
v_synthPendingDepth_2474_ = lean_ctor_get(v___y_2457_, 5);
v_customCanUnfoldPredicate_x3f_2475_ = lean_ctor_get(v___y_2457_, 6);
v_univApprox_2476_ = lean_ctor_get_uint8(v___y_2457_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2477_ = lean_ctor_get_uint8(v___y_2457_, sizeof(void*)*7 + 2);
v_cacheInferType_2478_ = lean_ctor_get_uint8(v___y_2457_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2468_);
v___x_2479_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2464_, v_keyedConfig_2468_);
lean_inc(v_customCanUnfoldPredicate_x3f_2475_);
lean_inc(v_synthPendingDepth_2474_);
lean_inc(v_defEqCtx_x3f_2473_);
lean_inc_ref(v_localInstances_2472_);
lean_inc_ref(v_lctx_2471_);
lean_inc(v_zetaDeltaSet_2470_);
v___x_2480_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2480_, 0, v___x_2479_);
lean_ctor_set(v___x_2480_, 1, v_zetaDeltaSet_2470_);
lean_ctor_set(v___x_2480_, 2, v_lctx_2471_);
lean_ctor_set(v___x_2480_, 3, v_localInstances_2472_);
lean_ctor_set(v___x_2480_, 4, v_defEqCtx_x3f_2473_);
lean_ctor_set(v___x_2480_, 5, v_synthPendingDepth_2474_);
lean_ctor_set(v___x_2480_, 6, v_customCanUnfoldPredicate_x3f_2475_);
lean_ctor_set_uint8(v___x_2480_, sizeof(void*)*7, v_trackZetaDelta_2469_);
lean_ctor_set_uint8(v___x_2480_, sizeof(void*)*7 + 1, v_univApprox_2476_);
lean_ctor_set_uint8(v___x_2480_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2477_);
lean_ctor_set_uint8(v___x_2480_, sizeof(void*)*7 + 3, v_cacheInferType_2478_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__1(v___y_2459_, v___x_2465_, v___x_2480_, v___y_2461_, v___y_2458_, v___y_2460_);
v___x_2481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2481_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2480_, 7);
v___y_2432_ = v___y_2458_;
v___y_2433_ = v___y_2460_;
v___y_2434_ = v___y_2457_;
v___y_2435_ = v___y_2461_;
v___y_2436_ = v___x_2481_;
goto v___jp_2431_;
}
}
v___jp_2482_:
{
lean_object* v___x_2488_; 
lean_inc(v___y_2487_);
lean_inc_ref(v___y_2486_);
lean_inc(v___y_2485_);
lean_inc_ref(v___y_2484_);
v___x_2488_ = lean_apply_5(v___f_2418_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_, lean_box(0));
if (lean_ptr_tag(v___x_2488_) == 0)
{
lean_object* v_a_2489_; lean_object* v___x_2491_; uint8_t v_isShared_2492_; uint8_t v_isSharedCheck_2502_; 
v_a_2489_ = lean_ctor_get(v___x_2488_, 0);
v_isSharedCheck_2502_ = !lean_is_exclusive(v___x_2488_);
if (v_isSharedCheck_2502_ == 0)
{
v___x_2491_ = v___x_2488_;
v_isShared_2492_ = v_isSharedCheck_2502_;
goto v_resetjp_2490_;
}
else
{
lean_inc(v_a_2489_);
lean_dec(v___x_2488_);
v___x_2491_ = lean_box(0);
v_isShared_2492_ = v_isSharedCheck_2502_;
goto v_resetjp_2490_;
}
v_resetjp_2490_:
{
uint8_t v___x_2493_; 
v___x_2493_ = lean_unbox(v_a_2489_);
lean_dec(v_a_2489_);
if (v___x_2493_ == 0)
{
lean_del_object(v___x_2491_);
v___y_2457_ = v___y_2484_;
v___y_2458_ = v___y_2486_;
v___y_2459_ = v_mvarId_2483_;
v___y_2460_ = v___y_2487_;
v___y_2461_ = v___y_2485_;
goto v___jp_2456_;
}
else
{
lean_object* v___x_2494_; lean_object* v___x_2496_; 
v___x_2494_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__3, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___closed__3);
lean_inc(v_mvarId_2483_);
if (v_isShared_2492_ == 0)
{
lean_ctor_set_tag(v___x_2491_, 2);
lean_ctor_set(v___x_2491_, 0, v_mvarId_2483_);
v___x_2496_ = v___x_2491_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2501_; 
v_reuseFailAlloc_2501_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2501_, 0, v_mvarId_2483_);
v___x_2496_ = v_reuseFailAlloc_2501_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
lean_object* v___x_2497_; lean_object* v___y_2498_; uint8_t v___y_2499_; 
v___x_2497_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2497_, 0, v___x_2494_);
lean_ctor_set(v___x_2497_, 1, v___x_2496_);
lean_inc(v___x_2417_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1(v___x_2417_, v___x_2497_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_);
v___y_2498_ = _res.v0;
v___y_2499_ = _res.v1;
}
if (v___y_2499_ == 0)
{
lean_dec(v___y_2498_);
v___y_2457_ = v___y_2484_;
v___y_2458_ = v___y_2486_;
v___y_2459_ = v_mvarId_2483_;
v___y_2460_ = v___y_2487_;
v___y_2461_ = v___y_2485_;
goto v___jp_2456_;
}
else
{
uint8_t v_tag_2500_; 
lean_dec(v_mvarId_2483_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_tag_2500_ = 1;
struct lean_results_1 _res = {v___y_2498_, v_tag_2500_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_2503_; uint8_t v_tag_2504_; 
lean_dec(v_mvarId_2483_);
lean_dec(v___x_2417_);
lean_dec_ref(v_a_2416_);
v_a_2503_ = lean_ctor_get(v___x_2488_, 0);
lean_inc(v_a_2503_);
lean_dec_ref_known(v___x_2488_, 1);
v_tag_2504_ = 1;
struct lean_results_1 _res = {v_a_2503_, v_tag_2504_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2___boxed(lean_object* v_a_2563_, lean_object* v___x_2564_, lean_object* v___f_2565_, lean_object* v_fixEq_x3f_2566_, lean_object* v_declName_2567_, lean_object* v___x_2568_, lean_object* v___x_2569_, lean_object* v_fixedParamPerms_2570_, lean_object* v_declNameNonRec_2571_, lean_object* v_____r_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_){
_start:
{
lean_object* v_res_2578_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2(v_a_2563_, v___x_2564_, v___f_2565_, v_fixEq_x3f_2566_, v_declName_2567_, v___x_2568_, v___x_2569_, v_fixedParamPerms_2570_, v_declNameNonRec_2571_, v_____r_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_);
v_res_2578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2578_, 0, _res.v0);
}
lean_dec(v___y_2576_);
lean_dec_ref(v___y_2575_);
lean_dec(v___y_2574_);
lean_dec_ref(v___y_2573_);
return v_res_2578_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__1(void){
_start:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; 
v___x_2580_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__0));
v___x_2581_ = l_Lean_stringToMessageData(v___x_2580_);
return v___x_2581_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__3(void){
_start:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; 
v___x_2583_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__2));
v___x_2584_ = l_Lean_stringToMessageData(v___x_2583_);
return v___x_2584_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__9(void){
_start:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; 
v___x_2594_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__8));
v___x_2595_ = l_Lean_stringToMessageData(v___x_2594_);
return v___x_2595_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3(lean_object* v_declName_2596_, lean_object* v_a_2597_, lean_object* v___x_2598_, lean_object* v_fixEq_x3f_2599_, lean_object* v_fixedParamPerms_2600_, lean_object* v_declNameNonRec_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_){
_start:
{
lean_object* v___y_2608_; lean_object* v_a_2609_; lean_object* v___y_2622_; lean_object* v___x_2624_; 
lean_inc(v___x_2598_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_2597_, v___x_2598_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_);
v___x_2624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2624_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2624_) == 0)
{
lean_object* v_a_2625_; lean_object* v___x_2627_; uint8_t v_isShared_2628_; uint8_t v_isSharedCheck_2646_; 
v_a_2625_ = lean_ctor_get(v___x_2624_, 0);
v_isSharedCheck_2646_ = !lean_is_exclusive(v___x_2624_);
if (v_isSharedCheck_2646_ == 0)
{
v___x_2627_ = v___x_2624_;
v_isShared_2628_ = v_isSharedCheck_2646_;
goto v_resetjp_2626_;
}
else
{
lean_inc(v_a_2625_);
lean_dec(v___x_2624_);
v___x_2627_ = lean_box(0);
v_isShared_2628_ = v_isSharedCheck_2646_;
goto v_resetjp_2626_;
}
v_resetjp_2626_:
{
lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___f_2631_; lean_object* v___y_2632_; uint8_t v___y_2633_; uint8_t v___x_2634_; 
v___x_2629_ = l_Lean_Expr_mvarId_x21(v_a_2625_);
v___x_2630_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__6));
v___f_2631_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__7));
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__0(v___x_2630_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_);
v___y_2632_ = _res.v0;
v___y_2633_ = _res.v1;
}
v___x_2634_ = lean_unbox(v___y_2632_);
lean_dec(v___y_2632_);
if (v___x_2634_ == 0)
{
lean_object* v___x_2635_; lean_object* v___x_2636_; 
lean_del_object(v___x_2627_);
v___x_2635_ = lean_box(0);
lean_inc(v_declName_2596_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2(v_a_2625_, v___x_2630_, v___f_2631_, v_fixEq_x3f_2599_, v_declName_2596_, v___x_2598_, v___x_2629_, v_fixedParamPerms_2600_, v_declNameNonRec_2601_, v___x_2635_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_);
v___x_2636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2636_, 0, _res.v0);
}
v___y_2622_ = v___x_2636_;
goto v___jp_2621_;
}
else
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___y_2640_; uint8_t v___y_2641_; 
v___x_2637_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__9, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__9_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__9);
lean_inc(v___x_2629_);
v___x_2638_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2629_);
v___x_2639_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2637_);
lean_ctor_set(v___x_2639_, 1, v___x_2638_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__1(v___x_2630_, v___x_2639_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_);
v___y_2640_ = _res.v0;
v___y_2641_ = _res.v1;
}
if (v___y_2641_ == 0)
{
lean_object* v___x_2642_; 
lean_del_object(v___x_2627_);
lean_inc(v_declName_2596_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__2(v_a_2625_, v___x_2630_, v___f_2631_, v_fixEq_x3f_2599_, v_declName_2596_, v___x_2598_, v___x_2629_, v_fixedParamPerms_2600_, v_declNameNonRec_2601_, v___y_2640_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_);
v___x_2642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2642_, 0, _res.v0);
}
v___y_2622_ = v___x_2642_;
goto v___jp_2621_;
}
else
{
lean_object* v___x_2644_; 
lean_dec(v___x_2629_);
lean_dec(v_a_2625_);
lean_dec(v_declNameNonRec_2601_);
lean_dec_ref(v_fixedParamPerms_2600_);
lean_dec(v_fixEq_x3f_2599_);
lean_dec(v___x_2598_);
lean_inc(v___y_2640_);
if (v_isShared_2628_ == 0)
{
lean_ctor_set_tag(v___x_2627_, 1);
lean_ctor_set(v___x_2627_, 0, v___y_2640_);
v___x_2644_ = v___x_2627_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___y_2640_);
v___x_2644_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
v___y_2608_ = v___x_2644_;
v_a_2609_ = v___y_2640_;
goto v___jp_2607_;
}
}
}
}
}
else
{
lean_object* v_a_2647_; 
lean_dec(v_declNameNonRec_2601_);
lean_dec_ref(v_fixedParamPerms_2600_);
lean_dec(v_fixEq_x3f_2599_);
lean_dec(v___x_2598_);
v_a_2647_ = lean_ctor_get(v___x_2624_, 0);
lean_inc(v_a_2647_);
v___y_2608_ = v___x_2624_;
v_a_2609_ = v_a_2647_;
goto v___jp_2607_;
}
v___jp_2607_:
{
uint8_t v___x_2610_; 
v___x_2610_ = l_Lean_Exception_isInterrupt(v_a_2609_);
if (v___x_2610_ == 0)
{
uint8_t v___x_2611_; 
lean_inc_ref(v_a_2609_);
v___x_2611_ = l_Lean_Exception_isRuntime(v_a_2609_);
if (v___x_2611_ == 0)
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; 
lean_dec_ref(v___y_2608_);
v___x_2612_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__1, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__1);
v___x_2613_ = l_Lean_MessageData_ofConstName(v_declName_2596_, v___x_2611_);
v___x_2614_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2612_);
lean_ctor_set(v___x_2614_, 1, v___x_2613_);
v___x_2615_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__3, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___closed__3);
v___x_2616_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2616_, 0, v___x_2614_);
lean_ctor_set(v___x_2616_, 1, v___x_2615_);
v___x_2617_ = l_Lean_Exception_toMessageData(v_a_2609_);
lean_dec_ref(v_a_2609_);
v___x_2618_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2616_);
lean_ctor_set(v___x_2618_, 1, v___x_2617_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__0___redArg(v___x_2618_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_);
}
else
{
lean_dec_ref(v_a_2609_);
lean_dec(v_declName_2596_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2608_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2608_);
lean_dec_ref(v___y_2608_);
return _res;
}
}
else
{
lean_dec_ref(v_a_2609_);
lean_dec(v_declName_2596_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2608_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2608_);
lean_dec_ref(v___y_2608_);
return _res;
}
}
v___jp_2621_:
{
if (lean_ptr_tag(v___y_2622_) == 0)
{
lean_dec(v_declName_2596_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2622_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2622_);
lean_dec_ref(v___y_2622_);
return _res;
}
else
{
lean_object* v_a_2623_; 
v_a_2623_ = lean_ctor_get(v___y_2622_, 0);
lean_inc(v_a_2623_);
v___y_2608_ = v___y_2622_;
v_a_2609_ = v_a_2623_;
goto v___jp_2607_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___boxed(lean_object* v_declName_2648_, lean_object* v_a_2649_, lean_object* v___x_2650_, lean_object* v_fixEq_x3f_2651_, lean_object* v_fixedParamPerms_2652_, lean_object* v_declNameNonRec_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_){
_start:
{
lean_object* v_res_2659_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3(v_declName_2648_, v_a_2649_, v___x_2650_, v_fixEq_x3f_2651_, v_fixedParamPerms_2652_, v_declNameNonRec_2653_, v___y_2654_, v___y_2655_, v___y_2656_, v___y_2657_);
v_res_2659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2659_, 0, _res.v0);
}
lean_dec(v___y_2657_);
lean_dec_ref(v___y_2656_);
lean_dec(v___y_2655_);
lean_dec_ref(v___y_2654_);
return v_res_2659_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__4(lean_object* v_levelParams_2660_, lean_object* v_declName_2661_, lean_object* v_fixEq_x3f_2662_, lean_object* v_fixedParamPerms_2663_, lean_object* v_declNameNonRec_2664_, lean_object* v_name_2665_, lean_object* v_xs_2666_, lean_object* v_body_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_){
_start:
{
lean_object* v___x_2673_; lean_object* v_us_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___y_2677_; uint8_t v___y_2678_; 
v___x_2673_ = lean_box(0);
lean_inc(v_levelParams_2660_);
v_us_2674_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__2(v_levelParams_2660_, v___x_2673_);
lean_inc(v_declName_2661_);
v___x_2675_ = l_Lean_mkConst(v_declName_2661_, v_us_2674_);
v___x_2676_ = l_Lean_mkAppN(v___x_2675_, v_xs_2666_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_2676_, v_body_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_);
v___y_2677_ = _res.v0;
v___y_2678_ = _res.v1;
}
if (v___y_2678_ == 0)
{
lean_object* v___x_2679_; lean_object* v___f_2680_; uint8_t v___x_2681_; lean_object* v___y_2682_; uint8_t v___y_2683_; 
v___x_2679_ = lean_box(0);
lean_inc(v___y_2677_);
v___f_2680_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__3___boxed), 11, 6);
lean_closure_set(v___f_2680_, 0, v_declName_2661_);
lean_closure_set(v___f_2680_, 1, v___y_2677_);
lean_closure_set(v___f_2680_, 2, v___x_2679_);
lean_closure_set(v___f_2680_, 3, v_fixEq_x3f_2662_);
lean_closure_set(v___f_2680_, 4, v_fixedParamPerms_2663_);
lean_closure_set(v___f_2680_, 5, v_declNameNonRec_2664_);
v___x_2681_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__4___redArg(v___f_2680_, v___x_2681_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_);
v___y_2682_ = _res.v0;
v___y_2683_ = _res.v1;
}
if (v___y_2683_ == 0)
{
uint8_t v___x_2684_; uint8_t v___x_2685_; lean_object* v___y_2686_; uint8_t v___y_2687_; 
v___x_2684_ = 1;
v___x_2685_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2666_, v___y_2677_, v___x_2681_, v___x_2684_, v___x_2684_, v___x_2685_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_);
v___y_2686_ = _res.v0;
v___y_2687_ = _res.v1;
}
if (v___y_2687_ == 0)
{
lean_object* v___y_2688_; uint8_t v___y_2689_; 
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v___y_2686_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_);
v___y_2688_ = _res.v0;
v___y_2689_ = _res.v1;
}
if (v___y_2689_ == 0)
{
lean_object* v___y_2690_; uint8_t v___y_2691_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2666_, v___y_2682_, v___x_2681_, v___x_2684_, v___x_2681_, v___x_2684_, v___x_2685_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_);
v___y_2690_ = _res.v0;
v___y_2691_ = _res.v1;
}
if (v___y_2691_ == 0)
{
lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___y_2695_; uint8_t v___y_2696_; 
lean_inc(v_name_2665_);
v___x_2692_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2692_, 0, v_name_2665_);
lean_ctor_set(v___x_2692_, 1, v_levelParams_2660_);
lean_ctor_set(v___x_2692_, 2, v___y_2688_);
v___x_2693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2693_, 0, v_name_2665_);
lean_ctor_set(v___x_2693_, 1, v___x_2673_);
v___x_2694_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2694_, 0, v___x_2692_);
lean_ctor_set(v___x_2694_, 1, v___y_2690_);
lean_ctor_set(v___x_2694_, 2, v___x_2693_);
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__7___redArg(v___x_2694_, v___y_2671_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
return l_Lean_addDecl(v___y_2695_, v___x_2681_, v___y_2670_, v___y_2671_);
}
else
{
uint8_t v_tag_2699_; 
lean_dec(v___y_2688_);
lean_dec(v_name_2665_);
lean_dec(v_levelParams_2660_);
v_tag_2699_ = 1;
struct lean_results_1 _res = {v___y_2690_, v_tag_2699_};
return _res;
}
}
else
{
uint8_t v_tag_2700_; 
lean_dec(v___y_2682_);
lean_dec(v_name_2665_);
lean_dec(v_levelParams_2660_);
v_tag_2700_ = 1;
struct lean_results_1 _res = {v___y_2688_, v_tag_2700_};
return _res;
}
}
else
{
uint8_t v_tag_2701_; 
lean_dec(v___y_2682_);
lean_dec(v_name_2665_);
lean_dec(v_levelParams_2660_);
v_tag_2701_ = 1;
struct lean_results_1 _res = {v___y_2686_, v_tag_2701_};
return _res;
}
}
else
{
uint8_t v_tag_2702_; 
lean_dec(v___y_2677_);
lean_dec(v_name_2665_);
lean_dec(v_levelParams_2660_);
v_tag_2702_ = 1;
struct lean_results_1 _res = {v___y_2682_, v_tag_2702_};
return _res;
}
}
else
{
uint8_t v_tag_2703_; 
lean_dec(v_name_2665_);
lean_dec(v_declNameNonRec_2664_);
lean_dec_ref(v_fixedParamPerms_2663_);
lean_dec(v_fixEq_x3f_2662_);
lean_dec(v_declName_2661_);
lean_dec(v_levelParams_2660_);
v_tag_2703_ = 1;
struct lean_results_1 _res = {v___y_2677_, v_tag_2703_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__4___boxed(lean_object* v_levelParams_2704_, lean_object* v_declName_2705_, lean_object* v_fixEq_x3f_2706_, lean_object* v_fixedParamPerms_2707_, lean_object* v_declNameNonRec_2708_, lean_object* v_name_2709_, lean_object* v_xs_2710_, lean_object* v_body_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
lean_object* v_res_2717_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__4(v_levelParams_2704_, v_declName_2705_, v_fixEq_x3f_2706_, v_fixedParamPerms_2707_, v_declNameNonRec_2708_, v_name_2709_, v_xs_2710_, v_body_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
v_res_2717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2717_, 0, _res.v0);
}
lean_dec(v___y_2715_);
lean_dec_ref(v___y_2714_);
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec_ref(v_xs_2710_);
return v_res_2717_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize(lean_object* v_declName_2718_, lean_object* v_info_2719_, lean_object* v_name_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_){
_start:
{
lean_object* v_toCold_2726_; lean_object* v_levelParams_2727_; lean_object* v_value_2728_; lean_object* v_declNameNonRec_2729_; lean_object* v_fixedParamPerms_2730_; lean_object* v_fixEq_x3f_2731_; lean_object* v_currRecDepth_2732_; lean_object* v_ref_2733_; uint8_t v_suppressElabErrors_2734_; uint8_t v_checkDeprecated_2735_; uint8_t v_isRecordingDeps_2736_; lean_object* v_fileName_2737_; lean_object* v_fileMap_2738_; lean_object* v_options_2739_; lean_object* v_currNamespace_2740_; lean_object* v_openDecls_2741_; lean_object* v_initHeartbeats_2742_; lean_object* v_maxHeartbeats_2743_; lean_object* v_quotContext_2744_; lean_object* v_currMacroScope_2745_; lean_object* v_cancelTk_x3f_2746_; lean_object* v_inheritedTraceOptions_2747_; lean_object* v___f_2748_; uint8_t v___x_2749_; uint16_t v___y_2751_; lean_object* v___y_2752_; lean_object* v_fileName_2753_; lean_object* v_fileMap_2754_; lean_object* v_currNamespace_2755_; lean_object* v_openDecls_2756_; lean_object* v_initHeartbeats_2757_; lean_object* v_maxHeartbeats_2758_; lean_object* v_quotContext_2759_; lean_object* v_currMacroScope_2760_; lean_object* v_cancelTk_x3f_2761_; lean_object* v_inheritedTraceOptions_2762_; lean_object* v_currRecDepth_2763_; lean_object* v_ref_2764_; uint8_t v_suppressElabErrors_2765_; uint8_t v_checkDeprecated_2766_; uint8_t v_isRecordingDeps_2767_; lean_object* v___y_2768_; uint8_t v___y_2776_; uint16_t v___y_2777_; lean_object* v___y_2778_; lean_object* v___y_2801_; 
v_toCold_2726_ = lean_ctor_get(v_a_2723_, 0);
v_levelParams_2727_ = lean_ctor_get(v_info_2719_, 1);
lean_inc(v_levelParams_2727_);
v_value_2728_ = lean_ctor_get(v_info_2719_, 3);
lean_inc_ref(v_value_2728_);
v_declNameNonRec_2729_ = lean_ctor_get(v_info_2719_, 5);
lean_inc(v_declNameNonRec_2729_);
v_fixedParamPerms_2730_ = lean_ctor_get(v_info_2719_, 6);
lean_inc_ref(v_fixedParamPerms_2730_);
v_fixEq_x3f_2731_ = lean_ctor_get(v_info_2719_, 8);
lean_inc(v_fixEq_x3f_2731_);
lean_dec_ref(v_info_2719_);
v_currRecDepth_2732_ = lean_ctor_get(v_a_2723_, 1);
v_ref_2733_ = lean_ctor_get(v_a_2723_, 2);
v_suppressElabErrors_2734_ = lean_ctor_get_uint8(v_a_2723_, sizeof(void*)*3 + 2);
v_checkDeprecated_2735_ = lean_ctor_get_uint8(v_a_2723_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2736_ = lean_ctor_get_uint8(v_a_2723_, sizeof(void*)*3 + 4);
v_fileName_2737_ = lean_ctor_get(v_toCold_2726_, 0);
v_fileMap_2738_ = lean_ctor_get(v_toCold_2726_, 1);
v_options_2739_ = lean_ctor_get(v_toCold_2726_, 2);
v_currNamespace_2740_ = lean_ctor_get(v_toCold_2726_, 4);
v_openDecls_2741_ = lean_ctor_get(v_toCold_2726_, 5);
v_initHeartbeats_2742_ = lean_ctor_get(v_toCold_2726_, 6);
v_maxHeartbeats_2743_ = lean_ctor_get(v_toCold_2726_, 7);
v_quotContext_2744_ = lean_ctor_get(v_toCold_2726_, 8);
v_currMacroScope_2745_ = lean_ctor_get(v_toCold_2726_, 9);
v_cancelTk_x3f_2746_ = lean_ctor_get(v_toCold_2726_, 10);
v_inheritedTraceOptions_2747_ = lean_ctor_get(v_toCold_2726_, 11);
v___f_2748_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___lam__4___boxed), 13, 6);
lean_closure_set(v___f_2748_, 0, v_levelParams_2727_);
lean_closure_set(v___f_2748_, 1, v_declName_2718_);
lean_closure_set(v___f_2748_, 2, v_fixEq_x3f_2731_);
lean_closure_set(v___f_2748_, 3, v_fixedParamPerms_2730_);
lean_closure_set(v___f_2748_, 4, v_declNameNonRec_2729_);
lean_closure_set(v___f_2748_, 5, v_name_2720_);
v___x_2749_ = 0;
if (v_isRecordingDeps_2736_ == 0)
{
lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2811_ = l_Lean_Meta_tactic_hygienic;
lean_inc_ref(v_options_2739_);
v___x_2812_ = l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__3(v_options_2739_, v___x_2811_, v_isRecordingDeps_2736_);
v___y_2801_ = v___x_2812_;
goto v___jp_2800_;
}
else
{
lean_object* v___x_2813_; 
lean_inc_ref(v_options_2739_);
v___x_2813_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_2739_);
v___y_2801_ = v___x_2813_;
goto v___jp_2800_;
}
v___jp_2750_:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___y_2773_; uint8_t v___y_2774_; 
v___x_2769_ = l_Lean_maxRecDepth;
v___x_2770_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize_spec__2(v___y_2752_, v___x_2769_);
v___x_2771_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2771_, 0, v_fileName_2753_);
lean_ctor_set(v___x_2771_, 1, v_fileMap_2754_);
lean_ctor_set(v___x_2771_, 2, v___y_2752_);
lean_ctor_set(v___x_2771_, 3, v___x_2770_);
lean_ctor_set(v___x_2771_, 4, v_currNamespace_2755_);
lean_ctor_set(v___x_2771_, 5, v_openDecls_2756_);
lean_ctor_set(v___x_2771_, 6, v_initHeartbeats_2757_);
lean_ctor_set(v___x_2771_, 7, v_maxHeartbeats_2758_);
lean_ctor_set(v___x_2771_, 8, v_quotContext_2759_);
lean_ctor_set(v___x_2771_, 9, v_currMacroScope_2760_);
lean_ctor_set(v___x_2771_, 10, v_cancelTk_x3f_2761_);
lean_ctor_set(v___x_2771_, 11, v_inheritedTraceOptions_2762_);
lean_inc(v_ref_2764_);
lean_inc(v_currRecDepth_2763_);
v___x_2772_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2772_, 0, v___x_2771_);
lean_ctor_set(v___x_2772_, 1, v_currRecDepth_2763_);
lean_ctor_set(v___x_2772_, 2, v_ref_2764_);
lean_ctor_set_uint16(v___x_2772_, sizeof(void*)*3, v___y_2751_);
lean_ctor_set_uint8(v___x_2772_, sizeof(void*)*3 + 2, v_suppressElabErrors_2765_);
lean_ctor_set_uint8(v___x_2772_, sizeof(void*)*3 + 3, v_checkDeprecated_2766_);
lean_ctor_set_uint8(v___x_2772_, sizeof(void*)*3 + 4, v_isRecordingDeps_2767_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq_spec__4___redArg(v_value_2728_, v___f_2748_, v___x_2749_, v_a_2721_, v_a_2722_, v___x_2772_, v___y_2768_);
v___y_2773_ = _res.v0;
v___y_2774_ = _res.v1;
}
lean_dec_ref_known(v___x_2772_, 3);
struct lean_results_1 _res = {v___y_2773_, v___y_2774_};
return _res;
}
v___jp_2775_:
{
lean_object* v___x_2779_; lean_object* v_env_2780_; lean_object* v_nextMacroScope_2781_; lean_object* v_ngen_2782_; lean_object* v_auxDeclNGen_2783_; lean_object* v_traceState_2784_; lean_object* v_recordedDeps_2785_; lean_object* v_messages_2786_; lean_object* v_infoState_2787_; lean_object* v_snapshotTasks_2788_; lean_object* v___x_2790_; uint8_t v_isShared_2791_; uint8_t v_isSharedCheck_2798_; 
v___x_2779_ = lean_st_ref_take(v_a_2724_);
v_env_2780_ = lean_ctor_get(v___x_2779_, 0);
v_nextMacroScope_2781_ = lean_ctor_get(v___x_2779_, 1);
v_ngen_2782_ = lean_ctor_get(v___x_2779_, 2);
v_auxDeclNGen_2783_ = lean_ctor_get(v___x_2779_, 3);
v_traceState_2784_ = lean_ctor_get(v___x_2779_, 4);
v_recordedDeps_2785_ = lean_ctor_get(v___x_2779_, 6);
v_messages_2786_ = lean_ctor_get(v___x_2779_, 7);
v_infoState_2787_ = lean_ctor_get(v___x_2779_, 8);
v_snapshotTasks_2788_ = lean_ctor_get(v___x_2779_, 9);
v_isSharedCheck_2798_ = !lean_is_exclusive(v___x_2779_);
if (v_isSharedCheck_2798_ == 0)
{
lean_object* v_unused_2799_; 
v_unused_2799_ = lean_ctor_get(v___x_2779_, 5);
lean_dec(v_unused_2799_);
v___x_2790_ = v___x_2779_;
v_isShared_2791_ = v_isSharedCheck_2798_;
goto v_resetjp_2789_;
}
else
{
lean_inc(v_snapshotTasks_2788_);
lean_inc(v_infoState_2787_);
lean_inc(v_messages_2786_);
lean_inc(v_recordedDeps_2785_);
lean_inc(v_traceState_2784_);
lean_inc(v_auxDeclNGen_2783_);
lean_inc(v_ngen_2782_);
lean_inc(v_nextMacroScope_2781_);
lean_inc(v_env_2780_);
lean_dec(v___x_2779_);
v___x_2790_ = lean_box(0);
v_isShared_2791_ = v_isSharedCheck_2798_;
goto v_resetjp_2789_;
}
v_resetjp_2789_:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2795_; 
v___x_2792_ = l_Lean_Kernel_enableDiag(v_env_2780_, v___y_2776_);
v___x_2793_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3, &l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkFixEq___lam__3___closed__3);
if (v_isShared_2791_ == 0)
{
lean_ctor_set(v___x_2790_, 5, v___x_2793_);
lean_ctor_set(v___x_2790_, 0, v___x_2792_);
v___x_2795_ = v___x_2790_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2797_; 
v_reuseFailAlloc_2797_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2797_, 0, v___x_2792_);
lean_ctor_set(v_reuseFailAlloc_2797_, 1, v_nextMacroScope_2781_);
lean_ctor_set(v_reuseFailAlloc_2797_, 2, v_ngen_2782_);
lean_ctor_set(v_reuseFailAlloc_2797_, 3, v_auxDeclNGen_2783_);
lean_ctor_set(v_reuseFailAlloc_2797_, 4, v_traceState_2784_);
lean_ctor_set(v_reuseFailAlloc_2797_, 5, v___x_2793_);
lean_ctor_set(v_reuseFailAlloc_2797_, 6, v_recordedDeps_2785_);
lean_ctor_set(v_reuseFailAlloc_2797_, 7, v_messages_2786_);
lean_ctor_set(v_reuseFailAlloc_2797_, 8, v_infoState_2787_);
lean_ctor_set(v_reuseFailAlloc_2797_, 9, v_snapshotTasks_2788_);
v___x_2795_ = v_reuseFailAlloc_2797_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
lean_object* v___x_2796_; 
v___x_2796_ = lean_st_ref_put(v_a_2724_, v___x_2795_);
lean_inc_ref(v_inheritedTraceOptions_2747_);
lean_inc(v_cancelTk_x3f_2746_);
lean_inc(v_currMacroScope_2745_);
lean_inc(v_quotContext_2744_);
lean_inc(v_maxHeartbeats_2743_);
lean_inc(v_initHeartbeats_2742_);
lean_inc(v_openDecls_2741_);
lean_inc(v_currNamespace_2740_);
lean_inc_ref(v_fileMap_2738_);
lean_inc_ref(v_fileName_2737_);
v___y_2751_ = v___y_2777_;
v___y_2752_ = v___y_2778_;
v_fileName_2753_ = v_fileName_2737_;
v_fileMap_2754_ = v_fileMap_2738_;
v_currNamespace_2755_ = v_currNamespace_2740_;
v_openDecls_2756_ = v_openDecls_2741_;
v_initHeartbeats_2757_ = v_initHeartbeats_2742_;
v_maxHeartbeats_2758_ = v_maxHeartbeats_2743_;
v_quotContext_2759_ = v_quotContext_2744_;
v_currMacroScope_2760_ = v_currMacroScope_2745_;
v_cancelTk_x3f_2761_ = v_cancelTk_x3f_2746_;
v_inheritedTraceOptions_2762_ = v_inheritedTraceOptions_2747_;
v_currRecDepth_2763_ = v_currRecDepth_2732_;
v_ref_2764_ = v_ref_2733_;
v_suppressElabErrors_2765_ = v_suppressElabErrors_2734_;
v_checkDeprecated_2766_ = v_checkDeprecated_2735_;
v_isRecordingDeps_2767_ = v_isRecordingDeps_2736_;
v___y_2768_ = v_a_2724_;
goto v___jp_2750_;
}
}
}
v___jp_2800_:
{
uint16_t v___x_2802_; lean_object* v___x_2803_; lean_object* v_env_2804_; uint8_t v___x_2805_; uint16_t v___x_2806_; uint16_t v___x_2807_; uint16_t v___x_2808_; uint8_t v___x_2809_; 
v___x_2802_ = l_Lean_OptionFlags_ofOptions(v___y_2801_);
v___x_2803_ = lean_st_ref_get(v_a_2724_);
v_env_2804_ = lean_ctor_get(v___x_2803_, 0);
lean_inc_ref(v_env_2804_);
lean_dec(v___x_2803_);
v___x_2805_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_2804_);
lean_dec_ref(v_env_2804_);
v___x_2806_ = 512;
v___x_2807_ = lean_uint16_land(v___x_2802_, v___x_2806_);
v___x_2808_ = 0;
v___x_2809_ = lean_uint16_dec_eq(v___x_2807_, v___x_2808_);
if (v___x_2809_ == 0)
{
if (v___x_2805_ == 0)
{
uint8_t v___x_2810_; 
v___x_2810_ = 1;
v___y_2776_ = v___x_2810_;
v___y_2777_ = v___x_2802_;
v___y_2778_ = v___y_2801_;
goto v___jp_2775_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_2747_);
lean_inc(v_cancelTk_x3f_2746_);
lean_inc(v_currMacroScope_2745_);
lean_inc(v_quotContext_2744_);
lean_inc(v_maxHeartbeats_2743_);
lean_inc(v_initHeartbeats_2742_);
lean_inc(v_openDecls_2741_);
lean_inc(v_currNamespace_2740_);
lean_inc_ref(v_fileMap_2738_);
lean_inc_ref(v_fileName_2737_);
v___y_2751_ = v___x_2802_;
v___y_2752_ = v___y_2801_;
v_fileName_2753_ = v_fileName_2737_;
v_fileMap_2754_ = v_fileMap_2738_;
v_currNamespace_2755_ = v_currNamespace_2740_;
v_openDecls_2756_ = v_openDecls_2741_;
v_initHeartbeats_2757_ = v_initHeartbeats_2742_;
v_maxHeartbeats_2758_ = v_maxHeartbeats_2743_;
v_quotContext_2759_ = v_quotContext_2744_;
v_currMacroScope_2760_ = v_currMacroScope_2745_;
v_cancelTk_x3f_2761_ = v_cancelTk_x3f_2746_;
v_inheritedTraceOptions_2762_ = v_inheritedTraceOptions_2747_;
v_currRecDepth_2763_ = v_currRecDepth_2732_;
v_ref_2764_ = v_ref_2733_;
v_suppressElabErrors_2765_ = v_suppressElabErrors_2734_;
v_checkDeprecated_2766_ = v_checkDeprecated_2735_;
v_isRecordingDeps_2767_ = v_isRecordingDeps_2736_;
v___y_2768_ = v_a_2724_;
goto v___jp_2750_;
}
}
else
{
if (v___x_2805_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_2747_);
lean_inc(v_cancelTk_x3f_2746_);
lean_inc(v_currMacroScope_2745_);
lean_inc(v_quotContext_2744_);
lean_inc(v_maxHeartbeats_2743_);
lean_inc(v_initHeartbeats_2742_);
lean_inc(v_openDecls_2741_);
lean_inc(v_currNamespace_2740_);
lean_inc_ref(v_fileMap_2738_);
lean_inc_ref(v_fileName_2737_);
v___y_2751_ = v___x_2802_;
v___y_2752_ = v___y_2801_;
v_fileName_2753_ = v_fileName_2737_;
v_fileMap_2754_ = v_fileMap_2738_;
v_currNamespace_2755_ = v_currNamespace_2740_;
v_openDecls_2756_ = v_openDecls_2741_;
v_initHeartbeats_2757_ = v_initHeartbeats_2742_;
v_maxHeartbeats_2758_ = v_maxHeartbeats_2743_;
v_quotContext_2759_ = v_quotContext_2744_;
v_currMacroScope_2760_ = v_currMacroScope_2745_;
v_cancelTk_x3f_2761_ = v_cancelTk_x3f_2746_;
v_inheritedTraceOptions_2762_ = v_inheritedTraceOptions_2747_;
v_currRecDepth_2763_ = v_currRecDepth_2732_;
v_ref_2764_ = v_ref_2733_;
v_suppressElabErrors_2765_ = v_suppressElabErrors_2734_;
v_checkDeprecated_2766_ = v_checkDeprecated_2735_;
v_isRecordingDeps_2767_ = v_isRecordingDeps_2736_;
v___y_2768_ = v_a_2724_;
goto v___jp_2750_;
}
else
{
v___y_2776_ = v___x_2749_;
v___y_2777_ = v___x_2802_;
v___y_2778_ = v___y_2801_;
goto v___jp_2775_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___boxed(lean_object* v_declName_2814_, lean_object* v_info_2815_, lean_object* v_name_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_){
_start:
{
lean_object* v_res_2822_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize(v_declName_2814_, v_info_2815_, v_name_2816_, v_a_2817_, v_a_2818_, v_a_2819_, v_a_2820_);
v_res_2822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2822_, 0, _res.v0);
}
lean_dec(v_a_2820_);
lean_dec_ref(v_a_2819_);
lean_dec(v_a_2818_);
lean_dec_ref(v_a_2817_);
return v_res_2822_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq(lean_object* v_declName_2823_, lean_object* v_info_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_){
_start:
{
lean_object* v___x_2830_; lean_object* v_env_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___y_2835_; uint8_t v___y_2836_; 
v___x_2830_ = lean_st_ref_get(v_a_2828_);
v_env_2831_ = lean_ctor_get(v___x_2830_, 0);
lean_inc_ref(v_env_2831_);
lean_dec(v___x_2830_);
v___x_2832_ = l_Lean_Meta_unfoldThmSuffix;
lean_inc_n(v_declName_2823_, 2);
v___x_2833_ = l_Lean_Meta_mkEqLikeNameFor(v_env_2831_, v_declName_2823_, v___x_2832_);
lean_inc_n(v___x_2833_, 2);
v___x_2834_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq_doRealize___boxed), 8, 3);
lean_closure_set(v___x_2834_, 0, v_declName_2823_);
lean_closure_set(v___x_2834_, 1, v_info_2824_);
lean_closure_set(v___x_2834_, 2, v___x_2833_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeConst(v_declName_2823_, v___x_2833_, v___x_2834_, v_a_2825_, v_a_2826_, v_a_2827_, v_a_2828_);
v___y_2835_ = _res.v0;
v___y_2836_ = _res.v1;
}
if (v___y_2836_ == 0)
{
uint8_t v_tag_2837_; 
lean_dec(v___y_2835_);
v_tag_2837_ = 0;
struct lean_results_1 _res = {v___x_2833_, v_tag_2837_};
return _res;
}
else
{
uint8_t v_tag_2838_; 
lean_dec(v___x_2833_);
v_tag_2838_ = 1;
struct lean_results_1 _res = {v___y_2835_, v_tag_2838_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq___boxed(lean_object* v_declName_2839_, lean_object* v_info_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_){
_start:
{
lean_object* v_res_2846_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq(v_declName_2839_, v_info_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_);
v_res_2846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2846_, 0, _res.v0);
}
lean_dec(v_a_2844_);
lean_dec_ref(v_a_2843_);
lean_dec(v_a_2842_);
lean_dec_ref(v_a_2841_);
return v_res_2846_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_getUnfoldFor_x3f(lean_object* v_declName_2847_, lean_object* v_a_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_){
_start:
{
lean_object* v___x_2853_; lean_object* v_env_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v_env_2858_; uint8_t v___x_2859_; uint8_t v___x_2860_; 
v___x_2853_ = lean_st_ref_get(v_a_2851_);
v_env_2854_ = lean_ctor_get(v___x_2853_, 0);
lean_inc_ref(v_env_2854_);
lean_dec(v___x_2853_);
v___x_2855_ = l_Lean_Meta_unfoldThmSuffix;
lean_inc(v_declName_2847_);
v___x_2856_ = l_Lean_Meta_mkEqLikeNameFor(v_env_2854_, v_declName_2847_, v___x_2855_);
v___x_2857_ = lean_st_ref_get(v_a_2851_);
v_env_2858_ = lean_ctor_get(v___x_2857_, 0);
lean_inc_ref(v_env_2858_);
lean_dec(v___x_2857_);
v___x_2859_ = 1;
v___x_2860_ = l_Lean_Environment_contains(v_env_2858_, v___x_2856_, v___x_2859_);
if (v___x_2860_ == 0)
{
lean_object* v___x_2861_; lean_object* v_toEnvExtension_2862_; lean_object* v_asyncMode_2863_; uint8_t v___x_2864_; lean_object* v___x_2865_; 
lean_dec(v___x_2856_);
v___x_2861_ = l_Lean_Elab_PartialFixpoint_eqnInfoExt;
v_toEnvExtension_2862_ = lean_ctor_get(v___x_2861_, 0);
v_asyncMode_2863_ = lean_ctor_get(v_toEnvExtension_2862_, 2);
v___x_2864_ = 0;
lean_inc(v_declName_2847_);
v___x_2865_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_2861_, v_env_2858_, v_declName_2847_, v_asyncMode_2863_, v___x_2864_);
lean_dec_ref(v_env_2858_);
if (lean_obj_tag(v___x_2865_) == 1)
{
lean_object* v_val_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2877_; 
v_val_2866_ = lean_ctor_get(v___x_2865_, 0);
v_isSharedCheck_2877_ = !lean_is_exclusive(v___x_2865_);
if (v_isSharedCheck_2877_ == 0)
{
v___x_2868_ = v___x_2865_;
v_isShared_2869_ = v_isSharedCheck_2877_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_val_2866_);
lean_dec(v___x_2865_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2877_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
lean_object* v___y_2870_; uint8_t v___y_2871_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_mkUnfoldEq(v_declName_2847_, v_val_2866_, v_a_2848_, v_a_2849_, v_a_2850_, v_a_2851_);
v___y_2870_ = _res.v0;
v___y_2871_ = _res.v1;
}
if (v___y_2871_ == 0)
{
lean_object* v___x_2873_; 
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v___y_2870_);
v___x_2873_ = v___x_2868_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v___y_2870_);
v___x_2873_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
uint8_t v_tag_2874_; 
v_tag_2874_ = 0;
struct lean_results_1 _res = {v___x_2873_, v_tag_2874_};
return _res;
}
}
else
{
uint8_t v_tag_2876_; 
lean_del_object(v___x_2868_);
v_tag_2876_ = 1;
struct lean_results_1 _res = {v___y_2870_, v_tag_2876_};
return _res;
}
}
}
else
{
lean_object* v___x_2878_; uint8_t v_tag_2879_; 
lean_dec(v___x_2865_);
lean_dec(v_declName_2847_);
v___x_2878_ = lean_box(0);
v_tag_2879_ = 0;
struct lean_results_1 _res = {v___x_2878_, v_tag_2879_};
return _res;
}
}
else
{
lean_object* v___x_2880_; uint8_t v_tag_2881_; 
lean_dec_ref(v_env_2858_);
lean_dec(v_declName_2847_);
v___x_2880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2880_, 0, v___x_2856_);
v_tag_2881_ = 0;
struct lean_results_1 _res = {v___x_2880_, v_tag_2881_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_getUnfoldFor_x3f___boxed(lean_object* v_declName_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_){
_start:
{
lean_object* v_res_2888_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_getUnfoldFor_x3f(v_declName_2882_, v_a_2883_, v_a_2884_, v_a_2885_, v_a_2886_);
v_res_2888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2888_, 0, _res.v0);
}
lean_dec(v_a_2886_);
lean_dec_ref(v_a_2885_);
lean_dec(v_a_2884_);
lean_dec_ref(v_a_2883_);
return v_res_2888_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2891_; 
v___x_2891_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2_));
return l_Lean_Meta_registerGetUnfoldEqnFn(v___x_2891_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2____boxed(lean_object* v_a_2894_){
_start:
{
lean_object* v_res_2895_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2_();
v_res_2895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2895_, 0, _res.v0);
}
return v_res_2895_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin);
lean_object* runtime_initialize_Init_Internal_Order_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_PartialFixpoint_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Internal_Order_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default = _init_l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default();
lean_mark_persistent(l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo_default);
l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo = _init_l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo();
lean_mark_persistent(l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo);
res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_PartialFixpoint_eqnInfoExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_PartialFixpoint_eqnInfoExt);
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_1741434721____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_PartialFixpoint_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin);
lean_object* initialize_Init_Internal_Order_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_PartialFixpoint_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Internal_Order_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_PartialFixpoint_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_PartialFixpoint_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_PartialFixpoint_Eqns(builtin);
}
#ifdef __cplusplus
}
#endif
