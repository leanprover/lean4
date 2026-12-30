// Lean compiler output
// Module: Lean.Elab.PreDefinition.Structural.Eqns
// Imports: public import Lean.Elab.PreDefinition.FixedParams import Lean.Elab.PreDefinition.EqnsUtils import Lean.Meta.Tactic.CasesOnStuckLHS import Lean.Meta.Tactic.Delta import Lean.Meta.Tactic.Simp.Main import Lean.Meta.Tactic.Delta import Lean.Meta.Tactic.CasesOnStuckLHS import Lean.Meta.Tactic.Split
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_ensureEqnReservedNamesAvailable(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint8_t l_Lean_Environment_hasExposedBody(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Meta_structuralRecArgPosExt;
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
struct lean_results_1 l_Lean_Meta_delta_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_isBRecOnRecursor(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_define(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Eqns_tryURefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Eqns_tryContradiction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Eqns_simpMatch_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Eqns_simpIf_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simpTargetStar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_casesOnStuckLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_splitTarget_x3f(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
double lean_float_of_nat(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_div(double, double);
lean_object* lean_io_mono_nanos_now();
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
extern lean_object* l_Lean_Meta_unfoldThmSuffix;
lean_object* l_Lean_Meta_mkEqLikeNameFor(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_intros(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Eqns_deltaLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_inferDefEqAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Meta_tactic_hygienic;
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* l_Lean_Meta_withEqnOptions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_registerGetUnfoldEqnFn(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedFixedParamPerms_default;
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__1 = (const lean_object*)&l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__2;
static const lean_array_object l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__3 = (const lean_object*)&l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__4;
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_instInhabitedEqnInfo_default;
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_instInhabitedEqnInfo;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "could not find `.brecOn` application in"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__4_value;
static const lean_array_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "goal not an equality"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "step:\n"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__0_value;
static const lean_array_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "no progress at goal\n"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__12 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__12_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "eqns"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__17 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__17_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structural"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__16 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__16_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__15 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__15_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__14 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__14_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__15_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__16_value),LEAN_SCALAR_PTR_LITERAL(117, 73, 239, 7, 229, 151, 237, 199)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18_value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__17_value),LEAN_SCALAR_PTR_LITERAL(83, 150, 182, 177, 14, 34, 156, 192)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__19 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__19_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__19_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "whnfReducibleLHS succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__22 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__22_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "simpMatch\? succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__24 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__24_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "simpIf\? succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__26 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__26_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "simpTargetStar closed the goal"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__28 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__28_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "deltaRHS\? succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__30 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__30_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "casesOnStuckLHS\? succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__32 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__32_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "splitTarget\? succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__34 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__34_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "simpTargetStar modified the goal"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__36 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__36_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "tryContadiction succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__38 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__38_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tryURefl succeeded"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__40 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__40_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "r"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 206, 29, 183, 206, 15, 98, 41)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "abstracting"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " from"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "eq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__6_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "theorem `"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` is not an equality\n"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__9 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__9_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "no theorem `"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__11 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`\n"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__13 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__13_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "goUnfold:\n"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "proving:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "failed to generate equational theorem for `"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Structural"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "eqnInfoExt"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__14_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(14, 221, 148, 2, 30, 47, 242, 74)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(119, 216, 81, 142, 241, 75, 113, 77)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_eqnInfoExt;
static lean_once_cell_t l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_registerEqnsInfo___closed__0;
static lean_once_cell_t l_Lean_Elab_Structural_registerEqnsInfo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_registerEqnsInfo___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_registerEqnsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_registerEqnsInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__14_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "PreDefinition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 172, 242, 185, 134, 214, 81, 182)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(201, 185, 97, 74, 150, 8, 57, 175)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Eqns"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(169, 19, 250, 232, 19, 103, 59, 84)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(236, 64, 85, 238, 73, 235, 224, 238)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(237, 241, 197, 13, 174, 23, 186, 239)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__14_value),LEAN_SCALAR_PTR_LITERAL(123, 232, 160, 88, 66, 78, 213, 243)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(141, 117, 235, 94, 194, 72, 147, 153)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(100, 146, 13, 135, 45, 158, 59, 107)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__17_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(109, 222, 70, 43, 201, 77, 119, 184)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__17_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__17_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__17_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(216, 51, 79, 28, 160, 228, 197, 175)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__14_value),LEAN_SCALAR_PTR_LITERAL(130, 14, 83, 143, 58, 41, 180, 194)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__20_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(197, 131, 204, 33, 154, 17, 78, 114)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__20_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__20_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__21_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__20_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(51, 169, 96, 182, 175, 131, 16, 69)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__21_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__21_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__21_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(171, 31, 30, 186, 131, 197, 38, 7)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__4(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_9_ = l_Lean_Elab_instInhabitedFixedParamPerms_default;
v___x_10_ = ((lean_object*)(l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__3));
v___x_11_ = lean_unsigned_to_nat(0u);
v___x_12_ = lean_obj_once(&l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__2, &l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__2_once, _init_l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__2);
v___x_13_ = lean_box(0);
v___x_14_ = lean_box(0);
v___x_15_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_15_, 0, v___x_14_);
lean_ctor_set(v___x_15_, 1, v___x_13_);
lean_ctor_set(v___x_15_, 2, v___x_12_);
lean_ctor_set(v___x_15_, 3, v___x_12_);
lean_ctor_set(v___x_15_, 4, v___x_11_);
lean_ctor_set(v___x_15_, 5, v___x_10_);
lean_ctor_set(v___x_15_, 6, v___x_9_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_instInhabitedEqnInfo_default(void){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_once(&l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__4, &l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__4_once, _init_l_Lean_Elab_Structural_instInhabitedEqnInfo_default___closed__4);
return v___x_16_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_instInhabitedEqnInfo(void){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = l_Lean_Elab_Structural_instInhabitedEqnInfo_default;
return v___x_17_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0(lean_object* v_k_18_, lean_object* v_b_19_, lean_object* v_c_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0___boxed(lean_object* v_k_27_, lean_object* v_b_28_, lean_object* v_c_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
lean_object* v_res_35_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0(v_k_27_, v_b_28_, v_c_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(lean_object* v_type_36_, lean_object* v_k_37_, uint8_t v_cleanupAnnotations_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v___f_44_; uint8_t v___x_45_; lean_object* v___x_46_; lean_object* v___y_47_; uint8_t v___y_48_; 
v___f_44_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_44_, 0, v_k_37_);
v___x_45_ = 0;
v___x_46_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_45_, v___x_46_, v_type_36_, v___f_44_, v_cleanupAnnotations_38_, v___x_45_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___boxed(lean_object* v_type_51_, lean_object* v_k_52_, lean_object* v_cleanupAnnotations_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_59_; lean_object* v_res_60_; 
v_cleanupAnnotations_boxed_59_ = lean_unbox(v_cleanupAnnotations_53_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(v_type_51_, v_k_52_, v_cleanupAnnotations_boxed_59_, v___y_54_, v___y_55_, v___y_56_, v___y_57_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1(lean_object* v_00_u03b1_61_, lean_object* v_type_62_, lean_object* v_k_63_, uint8_t v_cleanupAnnotations_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(v_type_62_, v_k_63_, v_cleanupAnnotations_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___boxed(lean_object* v_00_u03b1_72_, lean_object* v_type_73_, lean_object* v_k_74_, lean_object* v_cleanupAnnotations_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_81_; lean_object* v_res_82_; 
v_cleanupAnnotations_boxed_81_ = lean_unbox(v_cleanupAnnotations_75_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1(v_00_u03b1_72_, v_type_73_, v_k_74_, v_cleanupAnnotations_boxed_81_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0(lean_object* v_xs_83_, lean_object* v_x_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v___x_90_; uint8_t v_tag_91_; 
v___x_90_ = lean_array_get_size(v_xs_83_);
v_tag_91_ = 0;
struct lean_results_1 _res = {v___x_90_, v_tag_91_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0___boxed(lean_object* v_xs_92_, lean_object* v_x_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0(v_xs_92_, v_x_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec_ref(v_x_93_);
lean_dec_ref(v_xs_92_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1(lean_object* v_typeName_100_, lean_object* v_idx_101_, lean_object* v_xs_102_, lean_object* v_k_103_, lean_object* v_brecOnApp_104_, lean_object* v_x_105_, lean_object* v_c_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_112_ = l_Lean_mkProj(v_typeName_100_, v_idx_101_, v_c_106_);
v___x_113_ = l_Lean_mkAppN(v___x_112_, v_xs_102_);
lean_inc(v___y_110_);
lean_inc_ref(v___y_109_);
lean_inc(v___y_108_);
lean_inc_ref(v___y_107_);
v___x_114_ = lean_apply_8(v_k_103_, v_brecOnApp_104_, v_x_105_, v___x_113_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_114_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_114_);
lean_dec_ref(v___x_114_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1___boxed(lean_object* v_typeName_115_, lean_object* v_idx_116_, lean_object* v_xs_117_, lean_object* v_k_118_, lean_object* v_brecOnApp_119_, lean_object* v_x_120_, lean_object* v_c_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1(v_typeName_115_, v_idx_116_, v_xs_117_, v_k_118_, v_brecOnApp_119_, v_x_120_, v_c_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
lean_dec_ref(v_xs_117_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2(lean_object* v___x_128_, lean_object* v_k_129_, lean_object* v___x_130_, lean_object* v_x_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_137_ = l_Subarray_copy___redArg(v___x_128_);
lean_inc_ref(v_x_131_);
v___x_138_ = l_Lean_mkAppN(v_x_131_, v___x_137_);
lean_dec_ref(v___x_137_);
lean_inc(v___y_135_);
lean_inc_ref(v___y_134_);
lean_inc(v___y_133_);
lean_inc_ref(v___y_132_);
v___x_139_ = lean_apply_8(v_k_129_, v___x_130_, v_x_131_, v___x_138_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_139_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_139_);
lean_dec_ref(v___x_139_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2___boxed(lean_object* v___x_140_, lean_object* v_k_141_, lean_object* v___x_142_, lean_object* v_x_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
lean_object* v_res_149_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2(v___x_140_, v_k_141_, v___x_142_, v_x_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
return v_res_149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0(lean_object* v_k_150_, lean_object* v_b_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
lean_object* v___x_157_; 
lean_inc(v___y_155_);
lean_inc_ref(v___y_154_);
lean_inc(v___y_153_);
lean_inc_ref(v___y_152_);
v___x_157_ = lean_apply_6(v_k_150_, v_b_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_157_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_157_);
lean_dec_ref(v___x_157_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_k_158_, lean_object* v_b_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
lean_object* v_res_165_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0(v_k_158_, v_b_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_);
v_res_165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_165_, 0, _res.v0);
}
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
return v_res_165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(lean_object* v_name_166_, uint8_t v_bi_167_, lean_object* v_type_168_, lean_object* v_k_169_, uint8_t v_kind_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
lean_object* v___f_176_; lean_object* v___y_177_; uint8_t v___y_178_; 
v___f_176_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_176_, 0, v_k_169_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_166_, v_bi_167_, v_type_168_, v___f_176_, v_kind_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
v___y_177_ = _res.v0;
v___y_178_ = _res.v1;
}
if (v___y_178_ == 0)
{
uint8_t v_tag_179_; 
v_tag_179_ = 0;
struct lean_results_1 _res = {v___y_177_, v_tag_179_};
return _res;
}
else
{
uint8_t v_tag_180_; 
v_tag_180_ = 1;
struct lean_results_1 _res = {v___y_177_, v_tag_180_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___boxed(lean_object* v_name_181_, lean_object* v_bi_182_, lean_object* v_type_183_, lean_object* v_k_184_, lean_object* v_kind_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_){
_start:
{
uint8_t v_bi_boxed_191_; uint8_t v_kind_boxed_192_; lean_object* v_res_193_; 
v_bi_boxed_191_ = lean_unbox(v_bi_182_);
v_kind_boxed_192_ = lean_unbox(v_kind_185_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(v_name_181_, v_bi_boxed_191_, v_type_183_, v_k_184_, v_kind_boxed_192_, v___y_186_, v___y_187_, v___y_188_, v___y_189_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(lean_object* v_name_194_, lean_object* v_type_195_, lean_object* v_k_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_){
_start:
{
uint8_t v___x_202_; uint8_t v___x_203_; 
v___x_202_ = 0;
v___x_203_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(v_name_194_, v___x_202_, v_type_195_, v_k_196_, v___x_203_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg___boxed(lean_object* v_name_206_, lean_object* v_type_207_, lean_object* v_k_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_res_214_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(v_name_206_, v_type_207_, v_k_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(lean_object* v_msgData_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v___x_221_; lean_object* v_env_222_; uint8_t v___x_223_; lean_object* v_env_224_; lean_object* v___x_225_; lean_object* v_toCold_226_; lean_object* v_mctx_227_; lean_object* v_lctx_228_; lean_object* v_options_229_; lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v_tag_232_; 
v___x_221_ = lean_st_ref_get(v___y_219_);
v_env_222_ = lean_ctor_get(v___x_221_, 0);
lean_inc_ref(v_env_222_);
lean_dec(v___x_221_);
v___x_223_ = 0;
v_env_224_ = l_Lean_Environment_setRecordingDeps(v_env_222_, v___x_223_);
v___x_225_ = lean_st_ref_get(v___y_217_);
v_toCold_226_ = lean_ctor_get(v___y_218_, 0);
v_mctx_227_ = lean_ctor_get(v___x_225_, 0);
lean_inc_ref(v_mctx_227_);
lean_dec(v___x_225_);
v_lctx_228_ = lean_ctor_get(v___y_216_, 2);
v_options_229_ = lean_ctor_get(v_toCold_226_, 2);
lean_inc_ref(v_options_229_);
lean_inc_ref(v_lctx_228_);
v___x_230_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_230_, 0, v_env_224_);
lean_ctor_set(v___x_230_, 1, v_mctx_227_);
lean_ctor_set(v___x_230_, 2, v_lctx_228_);
lean_ctor_set(v___x_230_, 3, v_options_229_);
v___x_231_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
lean_ctor_set(v___x_231_, 1, v_msgData_215_);
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0___boxed(lean_object* v_msgData_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_){
_start:
{
lean_object* v_res_239_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(v_msgData_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(lean_object* v_msg_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_){
_start:
{
lean_object* v_ref_246_; lean_object* v___y_247_; uint8_t v___y_248_; lean_object* v___x_249_; uint8_t v_tag_250_; 
v_ref_246_ = lean_ctor_get(v___y_243_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(v_msg_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
v___y_247_ = _res.v0;
v___y_248_ = _res.v1;
}
lean_inc(v_ref_246_);
v___x_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_249_, 0, v_ref_246_);
lean_ctor_set(v___x_249_, 1, v___y_247_);
v_tag_250_ = 1;
struct lean_results_1 _res = {v___x_249_, v_tag_250_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg___boxed(lean_object* v_msg_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_res_257_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v_msg_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_);
v_res_257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_257_, 0, _res.v0);
}
lean_dec(v___y_255_);
lean_dec_ref(v___y_254_);
lean_dec(v___y_253_);
lean_dec_ref(v___y_252_);
return v_res_257_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1(void){
_start:
{
lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_259_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__0));
v___x_260_ = l_Lean_stringToMessageData(v___x_259_);
return v___x_260_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(lean_object* v_e_267_, lean_object* v_k_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_){
_start:
{
lean_object* v___y_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___f_284_; lean_object* v_f_286_; lean_object* v_xs_287_; lean_object* v___y_288_; lean_object* v___y_289_; lean_object* v___y_290_; lean_object* v___y_291_; lean_object* v___x_325_; uint8_t v___x_326_; 
v___f_284_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__2));
v___x_325_ = l_Lean_Expr_getAppFn(v_e_267_);
v___x_326_ = l_Lean_Expr_isApp(v_e_267_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; 
v___x_327_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5));
v_f_286_ = v___x_325_;
v_xs_287_ = v___x_327_;
v___y_288_ = v_a_269_;
v___y_289_ = v_a_270_;
v___y_290_ = v_a_271_;
v___y_291_ = v_a_272_;
goto v___jp_285_;
}
else
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = l_Lean_Expr_getAppNumArgs(v_e_267_);
v___x_329_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_328_, v_e_267_);
lean_dec(v___x_328_);
v_f_286_ = v___x_325_;
v_xs_287_ = v___x_329_;
v___y_288_ = v_a_269_;
v___y_289_ = v_a_270_;
v___y_290_ = v_a_271_;
v___y_291_ = v_a_272_;
goto v___jp_285_;
}
v___jp_274_:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_279_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1);
v___x_280_ = l_Lean_indentExpr(v_e_267_);
v___x_281_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_279_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_281_, v___y_275_, v___y_276_, v___y_277_, v___y_278_);
}
v___jp_285_:
{
if (lean_ptr_tag(v_f_286_) == 11)
{
lean_object* v_typeName_292_; lean_object* v_idx_293_; lean_object* v_struct_294_; lean_object* v___f_295_; 
lean_dec_ref(v_e_267_);
v_typeName_292_ = lean_ctor_get(v_f_286_, 0);
lean_inc(v_typeName_292_);
v_idx_293_ = lean_ctor_get(v_f_286_, 1);
lean_inc(v_idx_293_);
v_struct_294_ = lean_ctor_get(v_f_286_, 2);
lean_inc_ref(v_struct_294_);
lean_dec_ref_known(v_f_286_, 3);
v___f_295_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1___boxed), 12, 4);
lean_closure_set(v___f_295_, 0, v_typeName_292_);
lean_closure_set(v___f_295_, 1, v_idx_293_);
lean_closure_set(v___f_295_, 2, v_xs_287_);
lean_closure_set(v___f_295_, 3, v_k_268_);
v_e_267_ = v_struct_294_;
v_k_268_ = v___f_295_;
v_a_269_ = v___y_288_;
v_a_270_ = v___y_289_;
v_a_271_ = v___y_290_;
v_a_272_ = v___y_291_;
goto _start;
}
else
{
if (lean_ptr_tag(v_f_286_) == 4)
{
lean_object* v_declName_298_; lean_object* v___x_299_; lean_object* v_env_300_; uint8_t v___x_301_; 
v_declName_298_ = lean_ctor_get(v_f_286_, 0);
v___x_299_ = lean_st_ref_get(v___y_291_);
v_env_300_ = lean_ctor_get(v___x_299_, 0);
lean_inc_ref(v_env_300_);
lean_dec(v___x_299_);
lean_inc(v_declName_298_);
v___x_301_ = l_Lean_isBRecOnRecursor(v_env_300_, v_declName_298_);
lean_dec_ref(v_env_300_);
if (v___x_301_ == 0)
{
lean_dec_ref_known(v_f_286_, 2);
lean_dec_ref(v_xs_287_);
lean_dec_ref(v_k_268_);
v___y_275_ = v___y_288_;
v___y_276_ = v___y_289_;
v___y_277_ = v___y_290_;
v___y_278_ = v___y_291_;
goto v___jp_274_;
}
else
{
lean_object* v___x_302_; 
lean_inc_ref(v_f_286_);
v___x_302_ = lean_infer_type(v_f_286_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
if (lean_ptr_tag(v___x_302_) == 0)
{
lean_object* v_a_303_; uint8_t v___x_304_; lean_object* v___y_305_; uint8_t v___y_306_; 
v_a_303_ = lean_ctor_get(v___x_302_, 0);
lean_inc(v_a_303_);
lean_dec_ref_known(v___x_302_, 1);
v___x_304_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(v_a_303_, v___f_284_, v___x_304_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v___y_305_ = _res.v0;
v___y_306_ = _res.v1;
}
if (v___y_306_ == 0)
{
lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_307_ = lean_array_get_size(v_xs_287_);
v___x_308_ = lean_nat_dec_le(v___y_305_, v___x_307_);
if (v___x_308_ == 0)
{
lean_dec(v___y_305_);
lean_dec_ref_known(v_f_286_, 2);
lean_dec_ref(v_xs_287_);
lean_dec_ref(v_k_268_);
v___y_275_ = v___y_288_;
v___y_276_ = v___y_289_;
v___y_277_ = v___y_290_;
v___y_278_ = v___y_291_;
goto v___jp_274_;
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___f_314_; lean_object* v___x_315_; 
lean_dec_ref(v_e_267_);
v___x_309_ = lean_unsigned_to_nat(0u);
lean_inc(v___y_305_);
lean_inc_ref(v_xs_287_);
v___x_310_ = l_Array_toSubarray___redArg(v_xs_287_, v___x_309_, v___y_305_);
v___x_311_ = l_Subarray_copy___redArg(v___x_310_);
v___x_312_ = l_Lean_mkAppN(v_f_286_, v___x_311_);
lean_dec_ref(v___x_311_);
v___x_313_ = l_Array_toSubarray___redArg(v_xs_287_, v___y_305_, v___x_307_);
lean_inc_ref(v___x_312_);
v___f_314_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2___boxed), 9, 3);
lean_closure_set(v___f_314_, 0, v___x_313_);
lean_closure_set(v___f_314_, 1, v_k_268_);
lean_closure_set(v___f_314_, 2, v___x_312_);
v___x_315_ = lean_infer_type(v___x_312_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
if (lean_ptr_tag(v___x_315_) == 0)
{
lean_object* v_a_316_; lean_object* v___x_317_; 
v_a_316_ = lean_ctor_get(v___x_315_, 0);
lean_inc(v_a_316_);
lean_dec_ref_known(v___x_315_, 1);
v___x_317_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__4));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(v___x_317_, v_a_316_, v___f_314_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
}
else
{
lean_object* v_a_320_; uint8_t v_tag_321_; 
lean_dec_ref(v___f_314_);
v_a_320_ = lean_ctor_get(v___x_315_, 0);
lean_inc(v_a_320_);
lean_dec_ref_known(v___x_315_, 1);
v_tag_321_ = 1;
struct lean_results_1 _res = {v_a_320_, v_tag_321_};
return _res;
}
}
}
else
{
uint8_t v_tag_322_; 
lean_dec_ref_known(v_f_286_, 2);
lean_dec_ref(v_xs_287_);
lean_dec_ref(v_k_268_);
lean_dec_ref(v_e_267_);
v_tag_322_ = 1;
struct lean_results_1 _res = {v___y_305_, v_tag_322_};
return _res;
}
}
else
{
lean_object* v_a_323_; uint8_t v_tag_324_; 
lean_dec_ref_known(v_f_286_, 2);
lean_dec_ref(v_xs_287_);
lean_dec_ref(v_k_268_);
lean_dec_ref(v_e_267_);
v_a_323_ = lean_ctor_get(v___x_302_, 0);
lean_inc(v_a_323_);
lean_dec_ref_known(v___x_302_, 1);
v_tag_324_ = 1;
struct lean_results_1 _res = {v_a_323_, v_tag_324_};
return _res;
}
}
}
else
{
lean_dec_ref(v_xs_287_);
lean_dec_ref(v_f_286_);
lean_dec_ref(v_k_268_);
v___y_275_ = v___y_288_;
v___y_276_ = v___y_289_;
v___y_277_ = v___y_290_;
v___y_278_ = v___y_291_;
goto v___jp_274_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___boxed(lean_object* v_e_330_, lean_object* v_k_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(v_e_330_, v_k_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_);
v_res_337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_337_, 0, _res.v0);
}
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
return v_res_337_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go(lean_object* v_00_u03b1_338_, lean_object* v_e_339_, lean_object* v_k_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_){
_start:
{
return l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(v_e_339_, v_k_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___boxed(lean_object* v_00_u03b1_348_, lean_object* v_e_349_, lean_object* v_k_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v_res_356_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go(v_00_u03b1_348_, v_e_349_, v_k_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec(v_a_354_);
lean_dec_ref(v_a_353_);
lean_dec(v_a_352_);
lean_dec_ref(v_a_351_);
return v_res_356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0(lean_object* v_00_u03b1_357_, lean_object* v_msg_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v_msg_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___boxed(lean_object* v_00_u03b1_366_, lean_object* v_msg_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_){
_start:
{
lean_object* v_res_373_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0(v_00_u03b1_366_, v_msg_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
v_res_373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_373_, 0, _res.v0);
}
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
return v_res_373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3(lean_object* v_00_u03b1_374_, lean_object* v_name_375_, uint8_t v_bi_376_, lean_object* v_type_377_, lean_object* v_k_378_, uint8_t v_kind_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(v_name_375_, v_bi_376_, v_type_377_, v_k_378_, v_kind_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___boxed(lean_object* v_00_u03b1_387_, lean_object* v_name_388_, lean_object* v_bi_389_, lean_object* v_type_390_, lean_object* v_k_391_, lean_object* v_kind_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
uint8_t v_bi_boxed_398_; uint8_t v_kind_boxed_399_; lean_object* v_res_400_; 
v_bi_boxed_398_ = lean_unbox(v_bi_389_);
v_kind_boxed_399_ = lean_unbox(v_kind_392_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3(v_00_u03b1_387_, v_name_388_, v_bi_boxed_398_, v_type_390_, v_k_391_, v_kind_boxed_399_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
return v_res_400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2(lean_object* v_00_u03b1_401_, lean_object* v_name_402_, lean_object* v_type_403_, lean_object* v_k_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(v_name_402_, v_type_403_, v_k_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___boxed(lean_object* v_00_u03b1_412_, lean_object* v_name_413_, lean_object* v_type_414_, lean_object* v_k_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_){
_start:
{
lean_object* v_res_421_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2(v_00_u03b1_412_, v_name_413_, v_type_414_, v_k_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_);
v_res_421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_421_, 0, _res.v0);
}
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
return v_res_421_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0(lean_object* v___x_422_, uint8_t v___x_423_, lean_object* v_brecOnApp_424_, lean_object* v_x_425_, lean_object* v_c_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
lean_object* v___y_432_; uint8_t v___y_433_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_c_426_, v___x_422_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_432_ = _res.v0;
v___y_433_ = _res.v1;
}
if (v___y_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v___x_437_; uint8_t v___x_438_; lean_object* v___y_439_; uint8_t v___y_440_; 
v___x_434_ = lean_unsigned_to_nat(1u);
v___x_435_ = lean_mk_empty_array_with_capacity(v___x_434_);
v___x_436_ = lean_array_push(v___x_435_, v_x_425_);
v___x_437_ = 0;
v___x_438_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_436_, v___y_432_, v___x_437_, v___x_423_, v___x_437_, v___x_423_, v___x_438_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_439_ = _res.v0;
v___y_440_ = _res.v1;
}
lean_dec_ref(v___x_436_);
if (v___y_440_ == 0)
{
lean_object* v___x_441_; uint8_t v_tag_442_; 
v___x_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_441_, 0, v_brecOnApp_424_);
lean_ctor_set(v___x_441_, 1, v___y_439_);
v_tag_442_ = 0;
struct lean_results_1 _res = {v___x_441_, v_tag_442_};
return _res;
}
else
{
uint8_t v_tag_443_; 
lean_dec_ref(v_brecOnApp_424_);
v_tag_443_ = 1;
struct lean_results_1 _res = {v___y_439_, v_tag_443_};
return _res;
}
}
else
{
uint8_t v_tag_444_; 
lean_dec_ref(v_x_425_);
lean_dec_ref(v_brecOnApp_424_);
v_tag_444_ = 1;
struct lean_results_1 _res = {v___y_432_, v_tag_444_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0___boxed(lean_object* v___x_445_, lean_object* v___x_446_, lean_object* v_brecOnApp_447_, lean_object* v_x_448_, lean_object* v_c_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
uint8_t v___x_470__boxed_455_; lean_object* v_res_456_; 
v___x_470__boxed_455_ = lean_unbox(v___x_446_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0(v___x_445_, v___x_470__boxed_455_, v_brecOnApp_447_, v_x_448_, v_c_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v_res_456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_456_, 0, _res.v0);
}
lean_dec(v___y_453_);
lean_dec_ref(v___y_452_);
lean_dec(v___y_451_);
lean_dec_ref(v___y_450_);
return v_res_456_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3(void){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_461_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__2));
v___x_462_ = l_Lean_stringToMessageData(v___x_461_);
return v___x_462_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS(lean_object* v_goal_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v___x_469_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1));
v___x_470_ = lean_unsigned_to_nat(3u);
v___x_471_ = l_Lean_Expr_isAppOfArity(v_goal_463_, v___x_469_, v___x_470_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_472_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3);
v___x_473_ = l_Lean_indentExpr(v_goal_463_);
v___x_474_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_472_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_474_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
}
else
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___f_481_; 
v___x_477_ = l_Lean_Expr_appFn_x21(v_goal_463_);
v___x_478_ = l_Lean_Expr_appArg_x21(v___x_477_);
lean_dec_ref(v___x_477_);
v___x_479_ = l_Lean_Expr_appArg_x21(v_goal_463_);
lean_dec_ref(v_goal_463_);
v___x_480_ = lean_box(v___x_471_);
v___f_481_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0___boxed), 10, 2);
lean_closure_set(v___f_481_, 0, v___x_479_);
lean_closure_set(v___f_481_, 1, v___x_480_);
return l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(v___x_478_, v___f_481_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___boxed(lean_object* v_goal_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_res_490_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS(v_goal_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_);
v_res_490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_490_, 0, _res.v0);
}
lean_dec(v_a_488_);
lean_dec_ref(v_a_487_);
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
return v_res_490_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(lean_object* v_mvarId_491_, lean_object* v_x_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
lean_object* v___y_498_; uint8_t v___y_499_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_491_, v_x_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
uint8_t v_tag_500_; 
v_tag_500_ = 0;
struct lean_results_1 _res = {v___y_498_, v_tag_500_};
return _res;
}
else
{
uint8_t v_tag_501_; 
v_tag_501_ = 1;
struct lean_results_1 _res = {v___y_498_, v_tag_501_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_502_, lean_object* v_x_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
lean_object* v_res_509_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_502_, v_x_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_);
v_res_509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_509_, 0, _res.v0);
}
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
return v_res_509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0(lean_object* v_00_u03b1_510_, lean_object* v_mvarId_511_, lean_object* v_x_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_511_, v_x_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___boxed(lean_object* v_00_u03b1_520_, lean_object* v_mvarId_521_, lean_object* v_x_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
lean_object* v_res_528_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0(v_00_u03b1_520_, v_mvarId_521_, v_x_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_);
v_res_528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_528_, 0, _res.v0);
}
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
return v_res_528_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0(lean_object* v_declName_529_, lean_object* v_x_530_){
_start:
{
uint8_t v___x_531_; 
v___x_531_ = lean_name_eq(v_x_530_, v_declName_529_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0___boxed(lean_object* v_declName_532_, lean_object* v_x_533_){
_start:
{
uint8_t v_res_534_; lean_object* v_r_535_; 
v_res_534_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0(v_declName_532_, v_x_533_);
lean_dec(v_x_533_);
lean_dec(v_declName_532_);
v_r_535_ = lean_box(v_res_534_);
return v_r_535_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1(lean_object* v_mvarId_536_, lean_object* v___f_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_){
_start:
{
lean_object* v___y_543_; uint8_t v___y_544_; 
lean_inc(v_mvarId_536_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_536_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
if (v___y_544_ == 0)
{
lean_object* v___x_545_; lean_object* v___x_546_; uint8_t v___x_547_; 
v___x_545_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1));
v___x_546_ = lean_unsigned_to_nat(3u);
v___x_547_ = l_Lean_Expr_isAppOfArity(v___y_543_, v___x_545_, v___x_546_);
if (v___x_547_ == 0)
{
lean_object* v___x_548_; uint8_t v_tag_549_; 
lean_dec(v___y_543_);
lean_dec_ref(v___f_537_);
lean_dec(v_mvarId_536_);
v___x_548_ = lean_box(0);
v_tag_549_ = 0;
struct lean_results_1 _res = {v___x_548_, v_tag_549_};
return _res;
}
else
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; uint8_t v___x_554_; lean_object* v___y_555_; uint8_t v___y_556_; 
v___x_550_ = l_Lean_Expr_appFn_x21(v___y_543_);
v___x_551_ = l_Lean_Expr_appArg_x21(v___x_550_);
lean_dec_ref(v___x_550_);
v___x_552_ = l_Lean_Expr_appArg_x21(v___y_543_);
lean_dec(v___y_543_);
v___x_553_ = l_Lean_Expr_consumeMData(v___x_552_);
lean_dec_ref(v___x_552_);
v___x_554_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_delta_x3f(v___x_553_, v___f_537_, v___x_554_, v___y_540_, v___y_541_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
lean_dec_ref(v___x_553_);
if (v___y_556_ == 0)
{
if (lean_obj_tag(v___y_555_) == 1)
{
lean_object* v_val_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_571_; 
v_val_557_ = lean_ctor_get(v___y_555_, 0);
v_isSharedCheck_571_ = !lean_is_exclusive(v___y_555_);
if (v_isSharedCheck_571_ == 0)
{
v___x_559_ = v___y_555_;
v_isShared_560_ = v_isSharedCheck_571_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_val_557_);
lean_dec(v___y_555_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_571_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___y_561_; uint8_t v___y_562_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_551_, v_val_557_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (v___y_562_ == 0)
{
lean_object* v___y_563_; uint8_t v___y_564_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_536_, v___y_561_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
if (v___y_564_ == 0)
{
lean_object* v___x_566_; 
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 0, v___y_563_);
v___x_566_ = v___x_559_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___y_563_);
v___x_566_ = v_reuseFailAlloc_568_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
uint8_t v_tag_567_; 
v_tag_567_ = 0;
struct lean_results_1 _res = {v___x_566_, v_tag_567_};
return _res;
}
}
else
{
uint8_t v_tag_569_; 
lean_del_object(v___x_559_);
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_563_, v_tag_569_};
return _res;
}
}
else
{
uint8_t v_tag_570_; 
lean_del_object(v___x_559_);
lean_dec(v_mvarId_536_);
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_561_, v_tag_570_};
return _res;
}
}
}
else
{
lean_object* v___x_572_; uint8_t v_tag_573_; 
lean_dec(v___y_555_);
lean_dec_ref(v___x_551_);
lean_dec(v_mvarId_536_);
v___x_572_ = lean_box(0);
v_tag_573_ = 0;
struct lean_results_1 _res = {v___x_572_, v_tag_573_};
return _res;
}
}
else
{
uint8_t v_tag_574_; 
lean_dec_ref(v___x_551_);
lean_dec(v_mvarId_536_);
v_tag_574_ = 1;
struct lean_results_1 _res = {v___y_555_, v_tag_574_};
return _res;
}
}
}
else
{
uint8_t v_tag_575_; 
lean_dec_ref(v___f_537_);
lean_dec(v_mvarId_536_);
v_tag_575_ = 1;
struct lean_results_1 _res = {v___y_543_, v_tag_575_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1___boxed(lean_object* v_mvarId_576_, lean_object* v___f_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1(v_mvarId_576_, v___f_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
return v_res_583_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(lean_object* v_mvarId_584_, lean_object* v_declName_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
lean_object* v___f_591_; lean_object* v___f_592_; 
v___f_591_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0___boxed), 2, 1);
lean_closure_set(v___f_591_, 0, v_declName_585_);
lean_inc(v_mvarId_584_);
v___f_592_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1___boxed), 7, 2);
lean_closure_set(v___f_592_, 0, v_mvarId_584_);
lean_closure_set(v___f_592_, 1, v___f_591_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_584_, v___f_592_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___boxed(lean_object* v_mvarId_595_, lean_object* v_declName_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_){
_start:
{
lean_object* v_res_602_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_595_, v_declName_596_, v_a_597_, v_a_598_, v_a_599_, v_a_600_);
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
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_603_ = lean_unsigned_to_nat(32u);
v___x_604_ = lean_mk_empty_array_with_capacity(v___x_603_);
v___x_605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
return v___x_605_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1(void){
_start:
{
size_t v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_606_ = ((size_t)5ULL);
v___x_607_ = lean_unsigned_to_nat(0u);
v___x_608_ = lean_unsigned_to_nat(32u);
v___x_609_ = lean_mk_empty_array_with_capacity(v___x_608_);
v___x_610_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0);
v___x_611_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_611_, 0, v___x_610_);
lean_ctor_set(v___x_611_, 1, v___x_609_);
lean_ctor_set(v___x_611_, 2, v___x_607_);
lean_ctor_set(v___x_611_, 3, v___x_607_);
lean_ctor_set_usize(v___x_611_, 4, v___x_606_);
return v___x_611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(lean_object* v___y_612_){
_start:
{
lean_object* v___x_614_; lean_object* v_traceState_615_; lean_object* v_traces_616_; lean_object* v___x_617_; lean_object* v_traceState_618_; lean_object* v_env_619_; lean_object* v_nextMacroScope_620_; lean_object* v_ngen_621_; lean_object* v_auxDeclNGen_622_; lean_object* v_cache_623_; lean_object* v_recordedDeps_624_; lean_object* v_messages_625_; lean_object* v_infoState_626_; lean_object* v_snapshotTasks_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_646_; 
v___x_614_ = lean_st_ref_get(v___y_612_);
v_traceState_615_ = lean_ctor_get(v___x_614_, 4);
lean_inc_ref(v_traceState_615_);
lean_dec(v___x_614_);
v_traces_616_ = lean_ctor_get(v_traceState_615_, 0);
lean_inc_ref(v_traces_616_);
lean_dec_ref(v_traceState_615_);
v___x_617_ = lean_st_ref_take(v___y_612_);
v_traceState_618_ = lean_ctor_get(v___x_617_, 4);
v_env_619_ = lean_ctor_get(v___x_617_, 0);
v_nextMacroScope_620_ = lean_ctor_get(v___x_617_, 1);
v_ngen_621_ = lean_ctor_get(v___x_617_, 2);
v_auxDeclNGen_622_ = lean_ctor_get(v___x_617_, 3);
v_cache_623_ = lean_ctor_get(v___x_617_, 5);
v_recordedDeps_624_ = lean_ctor_get(v___x_617_, 6);
v_messages_625_ = lean_ctor_get(v___x_617_, 7);
v_infoState_626_ = lean_ctor_get(v___x_617_, 8);
v_snapshotTasks_627_ = lean_ctor_get(v___x_617_, 9);
v_isSharedCheck_646_ = !lean_is_exclusive(v___x_617_);
if (v_isSharedCheck_646_ == 0)
{
v___x_629_ = v___x_617_;
v_isShared_630_ = v_isSharedCheck_646_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_snapshotTasks_627_);
lean_inc(v_infoState_626_);
lean_inc(v_messages_625_);
lean_inc(v_recordedDeps_624_);
lean_inc(v_cache_623_);
lean_inc(v_traceState_618_);
lean_inc(v_auxDeclNGen_622_);
lean_inc(v_ngen_621_);
lean_inc(v_nextMacroScope_620_);
lean_inc(v_env_619_);
lean_dec(v___x_617_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_646_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
uint64_t v_tid_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_644_; 
v_tid_631_ = lean_ctor_get_uint64(v_traceState_618_, sizeof(void*)*1);
v_isSharedCheck_644_ = !lean_is_exclusive(v_traceState_618_);
if (v_isSharedCheck_644_ == 0)
{
lean_object* v_unused_645_; 
v_unused_645_ = lean_ctor_get(v_traceState_618_, 0);
lean_dec(v_unused_645_);
v___x_633_ = v_traceState_618_;
v_isShared_634_ = v_isSharedCheck_644_;
goto v_resetjp_632_;
}
else
{
lean_dec(v_traceState_618_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_644_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_635_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1);
if (v_isShared_634_ == 0)
{
lean_ctor_set(v___x_633_, 0, v___x_635_);
v___x_637_ = v___x_633_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v___x_635_);
lean_ctor_set_uint64(v_reuseFailAlloc_643_, sizeof(void*)*1, v_tid_631_);
v___x_637_ = v_reuseFailAlloc_643_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
lean_object* v___x_639_; 
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 4, v___x_637_);
v___x_639_ = v___x_629_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_env_619_);
lean_ctor_set(v_reuseFailAlloc_642_, 1, v_nextMacroScope_620_);
lean_ctor_set(v_reuseFailAlloc_642_, 2, v_ngen_621_);
lean_ctor_set(v_reuseFailAlloc_642_, 3, v_auxDeclNGen_622_);
lean_ctor_set(v_reuseFailAlloc_642_, 4, v___x_637_);
lean_ctor_set(v_reuseFailAlloc_642_, 5, v_cache_623_);
lean_ctor_set(v_reuseFailAlloc_642_, 6, v_recordedDeps_624_);
lean_ctor_set(v_reuseFailAlloc_642_, 7, v_messages_625_);
lean_ctor_set(v_reuseFailAlloc_642_, 8, v_infoState_626_);
lean_ctor_set(v_reuseFailAlloc_642_, 9, v_snapshotTasks_627_);
v___x_639_ = v_reuseFailAlloc_642_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
lean_object* v___x_640_; uint8_t v_tag_641_; 
v___x_640_ = lean_st_ref_put(v___y_612_, v___x_639_);
v_tag_641_ = 0;
struct lean_results_1 _res = {v_traces_616_, v_tag_641_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___boxed(lean_object* v___y_647_, lean_object* v___y_648_){
_start:
{
lean_object* v_res_649_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v___y_647_);
v_res_649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_649_, 0, _res.v0);
}
lean_dec(v___y_647_);
return v_res_649_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3(lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v___y_653_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___boxed(lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_){
_start:
{
lean_object* v_res_662_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3(v___y_657_, v___y_658_, v___y_659_, v___y_660_);
v_res_662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_662_, 0, _res.v0);
}
lean_dec(v___y_660_);
lean_dec_ref(v___y_659_);
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
return v_res_662_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(lean_object* v_opts_663_, lean_object* v_opt_664_){
_start:
{
lean_object* v_name_665_; lean_object* v_defValue_666_; lean_object* v_map_667_; lean_object* v___x_668_; 
v_name_665_ = lean_ctor_get(v_opt_664_, 0);
v_defValue_666_ = lean_ctor_get(v_opt_664_, 1);
v_map_667_ = lean_ctor_get(v_opts_663_, 0);
v___x_668_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_667_, v_name_665_);
if (!lean_is_scalar(v___x_668_))
{
lean_object* v_val_670_; 
v_val_670_ = lean_ctor_get(v___x_668_, 0);
lean_inc(v_val_670_);
lean_dec_ref_known(v___x_668_, 1);
if (lean_obj_tag(v_val_670_) == 1)
{
uint8_t v_v_671_; 
v_v_671_ = lean_ctor_get_uint8(v_val_670_, 0);
lean_dec_ref_known(v_val_670_, 0);
return v_v_671_;
}
else
{
uint8_t v___x_672_; 
lean_dec(v_val_670_);
v___x_672_ = lean_unbox(v_defValue_666_);
return v___x_672_;
}
}
else
{
uint8_t v___x_669_; 
v___x_669_ = lean_unbox(v_defValue_666_);
return v___x_669_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4___boxed(lean_object* v_opts_673_, lean_object* v_opt_674_){
_start:
{
uint8_t v_res_675_; lean_object* v_r_676_; 
v_res_675_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_673_, v_opt_674_);
lean_dec_ref(v_opt_674_);
lean_dec_ref(v_opts_673_);
v_r_676_ = lean_box(v_res_675_);
return v_r_676_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1(void){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_678_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__0));
v___x_679_ = l_Lean_stringToMessageData(v___x_678_);
return v___x_679_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0(lean_object* v_mvarId_680_, lean_object* v_x_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v_tag_690_; 
v___x_687_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1);
v___x_688_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_688_, 0, v_mvarId_680_);
v___x_689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_689_, 0, v___x_687_);
lean_ctor_set(v___x_689_, 1, v___x_688_);
v_tag_690_ = 0;
struct lean_results_1 _res = {v___x_689_, v_tag_690_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___boxed(lean_object* v_mvarId_691_, lean_object* v_x_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
lean_object* v_res_698_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0(v_mvarId_691_, v_x_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v_res_698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_698_, 0, _res.v0);
}
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec_ref(v_x_692_);
return v_res_698_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(lean_object* v_____r_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_){
_start:
{
lean_object* v___x_705_; uint8_t v_tag_706_; 
v___x_705_ = lean_box(0);
v_tag_706_ = 0;
struct lean_results_1 _res = {v___x_705_, v_tag_706_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1___boxed(lean_object* v_____r_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v_res_713_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v_____r_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_);
v_res_713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_713_, 0, _res.v0);
}
lean_dec(v___y_711_);
lean_dec_ref(v___y_710_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
return v_res_713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(lean_object* v_cls_717_, lean_object* v_msg_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_){
_start:
{
lean_object* v_ref_724_; lean_object* v___y_725_; uint8_t v___y_726_; lean_object* v___x_727_; lean_object* v_traceState_728_; lean_object* v_env_729_; lean_object* v_nextMacroScope_730_; lean_object* v_ngen_731_; lean_object* v_auxDeclNGen_732_; lean_object* v_cache_733_; lean_object* v_recordedDeps_734_; lean_object* v_messages_735_; lean_object* v_infoState_736_; lean_object* v_snapshotTasks_737_; lean_object* v___x_739_; uint8_t v_isShared_740_; uint8_t v_isSharedCheck_765_; 
v_ref_724_ = lean_ctor_get(v___y_721_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(v_msg_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_);
v___y_725_ = _res.v0;
v___y_726_ = _res.v1;
}
v___x_727_ = lean_st_ref_take(v___y_722_);
v_traceState_728_ = lean_ctor_get(v___x_727_, 4);
v_env_729_ = lean_ctor_get(v___x_727_, 0);
v_nextMacroScope_730_ = lean_ctor_get(v___x_727_, 1);
v_ngen_731_ = lean_ctor_get(v___x_727_, 2);
v_auxDeclNGen_732_ = lean_ctor_get(v___x_727_, 3);
v_cache_733_ = lean_ctor_get(v___x_727_, 5);
v_recordedDeps_734_ = lean_ctor_get(v___x_727_, 6);
v_messages_735_ = lean_ctor_get(v___x_727_, 7);
v_infoState_736_ = lean_ctor_get(v___x_727_, 8);
v_snapshotTasks_737_ = lean_ctor_get(v___x_727_, 9);
v_isSharedCheck_765_ = !lean_is_exclusive(v___x_727_);
if (v_isSharedCheck_765_ == 0)
{
v___x_739_ = v___x_727_;
v_isShared_740_ = v_isSharedCheck_765_;
goto v_resetjp_738_;
}
else
{
lean_inc(v_snapshotTasks_737_);
lean_inc(v_infoState_736_);
lean_inc(v_messages_735_);
lean_inc(v_recordedDeps_734_);
lean_inc(v_cache_733_);
lean_inc(v_traceState_728_);
lean_inc(v_auxDeclNGen_732_);
lean_inc(v_ngen_731_);
lean_inc(v_nextMacroScope_730_);
lean_inc(v_env_729_);
lean_dec(v___x_727_);
v___x_739_ = lean_box(0);
v_isShared_740_ = v_isSharedCheck_765_;
goto v_resetjp_738_;
}
v_resetjp_738_:
{
uint64_t v_tid_741_; lean_object* v_traces_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_764_; 
v_tid_741_ = lean_ctor_get_uint64(v_traceState_728_, sizeof(void*)*1);
v_traces_742_ = lean_ctor_get(v_traceState_728_, 0);
v_isSharedCheck_764_ = !lean_is_exclusive(v_traceState_728_);
if (v_isSharedCheck_764_ == 0)
{
v___x_744_ = v_traceState_728_;
v_isShared_745_ = v_isSharedCheck_764_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_traces_742_);
lean_dec(v_traceState_728_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_764_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_746_; lean_object* v___x_747_; double v___x_748_; uint8_t v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_757_; 
v___x_746_ = lean_box(0);
v___x_747_ = lean_box(0);
v___x_748_ = lean_float_of_bits(0ULL);
v___x_749_ = 0;
v___x_750_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0));
v___x_751_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_751_, 0, v_cls_717_);
lean_ctor_set(v___x_751_, 1, v___x_747_);
lean_ctor_set(v___x_751_, 2, v___x_750_);
lean_ctor_set_float(v___x_751_, sizeof(void*)*3, v___x_748_);
lean_ctor_set_float(v___x_751_, sizeof(void*)*3 + 8, v___x_748_);
lean_ctor_set_uint8(v___x_751_, sizeof(void*)*3 + 16, v___x_749_);
v___x_752_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__1));
v___x_753_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_753_, 0, v___x_751_);
lean_ctor_set(v___x_753_, 1, v___y_725_);
lean_ctor_set(v___x_753_, 2, v___x_752_);
lean_inc(v_ref_724_);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v_ref_724_);
lean_ctor_set(v___x_754_, 1, v___x_753_);
v___x_755_ = l_Lean_PersistentArray_push___redArg(v_traces_742_, v___x_754_);
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v___x_755_);
v___x_757_ = v___x_744_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v___x_755_);
lean_ctor_set_uint64(v_reuseFailAlloc_763_, sizeof(void*)*1, v_tid_741_);
v___x_757_ = v_reuseFailAlloc_763_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
lean_object* v___x_759_; 
if (v_isShared_740_ == 0)
{
lean_ctor_set(v___x_739_, 4, v___x_757_);
v___x_759_ = v___x_739_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_env_729_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_nextMacroScope_730_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v_ngen_731_);
lean_ctor_set(v_reuseFailAlloc_762_, 3, v_auxDeclNGen_732_);
lean_ctor_set(v_reuseFailAlloc_762_, 4, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_762_, 5, v_cache_733_);
lean_ctor_set(v_reuseFailAlloc_762_, 6, v_recordedDeps_734_);
lean_ctor_set(v_reuseFailAlloc_762_, 7, v_messages_735_);
lean_ctor_set(v_reuseFailAlloc_762_, 8, v_infoState_736_);
lean_ctor_set(v_reuseFailAlloc_762_, 9, v_snapshotTasks_737_);
v___x_759_ = v_reuseFailAlloc_762_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; uint8_t v_tag_761_; 
v___x_760_ = lean_st_ref_put(v___y_722_, v___x_759_);
v_tag_761_ = 0;
struct lean_results_1 _res = {v___x_746_, v_tag_761_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___boxed(lean_object* v_cls_766_, lean_object* v_msg_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v_res_773_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_766_, v_msg_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
v_res_773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_773_, 0, _res.v0);
}
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(lean_object* v_opts_774_, lean_object* v_opt_775_){
_start:
{
lean_object* v_name_776_; lean_object* v_defValue_777_; lean_object* v_map_778_; lean_object* v___x_779_; 
v_name_776_ = lean_ctor_get(v_opt_775_, 0);
v_defValue_777_ = lean_ctor_get(v_opt_775_, 1);
v_map_778_ = lean_ctor_get(v_opts_774_, 0);
v___x_779_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_778_, v_name_776_);
if (!lean_is_scalar(v___x_779_))
{
lean_object* v_val_780_; 
v_val_780_ = lean_ctor_get(v___x_779_, 0);
lean_inc(v_val_780_);
lean_dec_ref_known(v___x_779_, 1);
if (lean_obj_tag(v_val_780_) == 3)
{
lean_object* v_v_781_; 
v_v_781_ = lean_ctor_get(v_val_780_, 0);
lean_inc(v_v_781_);
lean_dec_ref_known(v_val_780_, 1);
return v_v_781_;
}
else
{
lean_dec(v_val_780_);
lean_inc(v_defValue_777_);
return v_defValue_777_;
}
}
else
{
lean_inc(v_defValue_777_);
return v_defValue_777_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8___boxed(lean_object* v_opts_782_, lean_object* v_opt_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_782_, v_opt_783_);
lean_dec_ref(v_opt_783_);
lean_dec_ref(v_opts_782_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6(size_t v_sz_785_, size_t v_i_786_, lean_object* v_bs_787_){
_start:
{
uint8_t v___x_788_; 
v___x_788_ = lean_usize_dec_lt(v_i_786_, v_sz_785_);
if (v___x_788_ == 0)
{
return v_bs_787_;
}
else
{
lean_object* v_v_789_; lean_object* v_msg_790_; lean_object* v___x_791_; lean_object* v_bs_x27_792_; size_t v___x_793_; size_t v___x_794_; lean_object* v___x_795_; 
v_v_789_ = lean_array_uget_borrowed(v_bs_787_, v_i_786_);
v_msg_790_ = lean_ctor_get(v_v_789_, 1);
lean_inc_ref(v_msg_790_);
v___x_791_ = lean_unsigned_to_nat(0u);
v_bs_x27_792_ = lean_array_uset(v_bs_787_, v_i_786_, v___x_791_);
v___x_793_ = ((size_t)1ULL);
v___x_794_ = lean_usize_add(v_i_786_, v___x_793_);
v___x_795_ = lean_array_uset(v_bs_x27_792_, v_i_786_, v_msg_790_);
v_i_786_ = v___x_794_;
v_bs_787_ = v___x_795_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6___boxed(lean_object* v_sz_797_, lean_object* v_i_798_, lean_object* v_bs_799_){
_start:
{
size_t v_sz_boxed_800_; size_t v_i_boxed_801_; lean_object* v_res_802_; 
v_sz_boxed_800_ = lean_unbox_usize(v_sz_797_);
lean_dec(v_sz_797_);
v_i_boxed_801_ = lean_unbox_usize(v_i_798_);
lean_dec(v_i_798_);
v_res_802_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6(v_sz_boxed_800_, v_i_boxed_801_, v_bs_799_);
return v_res_802_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(lean_object* v_oldTraces_803_, lean_object* v_data_804_, lean_object* v_ref_805_, lean_object* v_msg_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_){
_start:
{
lean_object* v_toCold_812_; lean_object* v_currRecDepth_813_; lean_object* v_ref_814_; uint16_t v_optionFlags_815_; uint8_t v_suppressElabErrors_816_; uint8_t v_checkDeprecated_817_; uint8_t v_isRecordingDeps_818_; lean_object* v_ref_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v_traceState_822_; lean_object* v_traces_823_; lean_object* v___x_824_; size_t v_sz_825_; size_t v___x_826_; lean_object* v___x_827_; lean_object* v_msg_828_; lean_object* v___y_829_; uint8_t v___y_830_; lean_object* v___x_831_; lean_object* v_traceState_832_; lean_object* v_env_833_; lean_object* v_nextMacroScope_834_; lean_object* v_ngen_835_; lean_object* v_auxDeclNGen_836_; lean_object* v_cache_837_; lean_object* v_recordedDeps_838_; lean_object* v_messages_839_; lean_object* v_infoState_840_; lean_object* v_snapshotTasks_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_862_; 
v_toCold_812_ = lean_ctor_get(v___y_809_, 0);
v_currRecDepth_813_ = lean_ctor_get(v___y_809_, 1);
v_ref_814_ = lean_ctor_get(v___y_809_, 2);
v_optionFlags_815_ = lean_ctor_get_uint16(v___y_809_, sizeof(void*)*3);
v_suppressElabErrors_816_ = lean_ctor_get_uint8(v___y_809_, sizeof(void*)*3 + 2);
v_checkDeprecated_817_ = lean_ctor_get_uint8(v___y_809_, sizeof(void*)*3 + 3);
v_isRecordingDeps_818_ = lean_ctor_get_uint8(v___y_809_, sizeof(void*)*3 + 4);
v_ref_819_ = l_Lean_replaceRef(v_ref_805_, v_ref_814_);
lean_inc(v_currRecDepth_813_);
lean_inc_ref(v_toCold_812_);
v___x_820_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_820_, 0, v_toCold_812_);
lean_ctor_set(v___x_820_, 1, v_currRecDepth_813_);
lean_ctor_set(v___x_820_, 2, v_ref_819_);
lean_ctor_set_uint16(v___x_820_, sizeof(void*)*3, v_optionFlags_815_);
lean_ctor_set_uint8(v___x_820_, sizeof(void*)*3 + 2, v_suppressElabErrors_816_);
lean_ctor_set_uint8(v___x_820_, sizeof(void*)*3 + 3, v_checkDeprecated_817_);
lean_ctor_set_uint8(v___x_820_, sizeof(void*)*3 + 4, v_isRecordingDeps_818_);
v___x_821_ = lean_st_ref_get(v___y_810_);
v_traceState_822_ = lean_ctor_get(v___x_821_, 4);
lean_inc_ref(v_traceState_822_);
lean_dec(v___x_821_);
v_traces_823_ = lean_ctor_get(v_traceState_822_, 0);
lean_inc_ref(v_traces_823_);
lean_dec_ref(v_traceState_822_);
v___x_824_ = l_Lean_PersistentArray_toArray___redArg(v_traces_823_);
lean_dec_ref(v_traces_823_);
v_sz_825_ = lean_array_size(v___x_824_);
v___x_826_ = ((size_t)0ULL);
v___x_827_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6(v_sz_825_, v___x_826_, v___x_824_);
v_msg_828_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_828_, 0, v_data_804_);
lean_ctor_set(v_msg_828_, 1, v_msg_806_);
lean_ctor_set(v_msg_828_, 2, v___x_827_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(v_msg_828_, v___y_807_, v___y_808_, v___x_820_, v___y_810_);
v___y_829_ = _res.v0;
v___y_830_ = _res.v1;
}
lean_dec_ref_known(v___x_820_, 3);
v___x_831_ = lean_st_ref_take(v___y_810_);
v_traceState_832_ = lean_ctor_get(v___x_831_, 4);
v_env_833_ = lean_ctor_get(v___x_831_, 0);
v_nextMacroScope_834_ = lean_ctor_get(v___x_831_, 1);
v_ngen_835_ = lean_ctor_get(v___x_831_, 2);
v_auxDeclNGen_836_ = lean_ctor_get(v___x_831_, 3);
v_cache_837_ = lean_ctor_get(v___x_831_, 5);
v_recordedDeps_838_ = lean_ctor_get(v___x_831_, 6);
v_messages_839_ = lean_ctor_get(v___x_831_, 7);
v_infoState_840_ = lean_ctor_get(v___x_831_, 8);
v_snapshotTasks_841_ = lean_ctor_get(v___x_831_, 9);
v_isSharedCheck_862_ = !lean_is_exclusive(v___x_831_);
if (v_isSharedCheck_862_ == 0)
{
v___x_843_ = v___x_831_;
v_isShared_844_ = v_isSharedCheck_862_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_snapshotTasks_841_);
lean_inc(v_infoState_840_);
lean_inc(v_messages_839_);
lean_inc(v_recordedDeps_838_);
lean_inc(v_cache_837_);
lean_inc(v_traceState_832_);
lean_inc(v_auxDeclNGen_836_);
lean_inc(v_ngen_835_);
lean_inc(v_nextMacroScope_834_);
lean_inc(v_env_833_);
lean_dec(v___x_831_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_862_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
uint64_t v_tid_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_860_; 
v_tid_845_ = lean_ctor_get_uint64(v_traceState_832_, sizeof(void*)*1);
v_isSharedCheck_860_ = !lean_is_exclusive(v_traceState_832_);
if (v_isSharedCheck_860_ == 0)
{
lean_object* v_unused_861_; 
v_unused_861_ = lean_ctor_get(v_traceState_832_, 0);
lean_dec(v_unused_861_);
v___x_847_ = v_traceState_832_;
v_isShared_848_ = v_isSharedCheck_860_;
goto v_resetjp_846_;
}
else
{
lean_dec(v_traceState_832_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_860_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_853_; 
v___x_849_ = lean_box(0);
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v_ref_805_);
lean_ctor_set(v___x_850_, 1, v___y_829_);
v___x_851_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_803_, v___x_850_);
if (v_isShared_848_ == 0)
{
lean_ctor_set(v___x_847_, 0, v___x_851_);
v___x_853_ = v___x_847_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v___x_851_);
lean_ctor_set_uint64(v_reuseFailAlloc_859_, sizeof(void*)*1, v_tid_845_);
v___x_853_ = v_reuseFailAlloc_859_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
lean_object* v___x_855_; 
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 4, v___x_853_);
v___x_855_ = v___x_843_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v_env_833_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v_nextMacroScope_834_);
lean_ctor_set(v_reuseFailAlloc_858_, 2, v_ngen_835_);
lean_ctor_set(v_reuseFailAlloc_858_, 3, v_auxDeclNGen_836_);
lean_ctor_set(v_reuseFailAlloc_858_, 4, v___x_853_);
lean_ctor_set(v_reuseFailAlloc_858_, 5, v_cache_837_);
lean_ctor_set(v_reuseFailAlloc_858_, 6, v_recordedDeps_838_);
lean_ctor_set(v_reuseFailAlloc_858_, 7, v_messages_839_);
lean_ctor_set(v_reuseFailAlloc_858_, 8, v_infoState_840_);
lean_ctor_set(v_reuseFailAlloc_858_, 9, v_snapshotTasks_841_);
v___x_855_ = v_reuseFailAlloc_858_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_856_; uint8_t v_tag_857_; 
v___x_856_ = lean_st_ref_put(v___y_810_, v___x_855_);
v_tag_857_ = 0;
struct lean_results_1 _res = {v___x_849_, v_tag_857_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5___boxed(lean_object* v_oldTraces_863_, lean_object* v_data_864_, lean_object* v_ref_865_, lean_object* v_msg_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v_res_872_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(v_oldTraces_863_, v_data_864_, v_ref_865_, v_msg_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
v_res_872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_872_, 0, _res.v0);
}
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
return v_res_872_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(lean_object* v_x_873_){
_start:
{
if (lean_ptr_tag(v_x_873_) == 0)
{
lean_object* v_a_875_; uint8_t v_tag_876_; 
v_a_875_ = lean_ctor_get(v_x_873_, 0);
v_tag_876_ = 1;
lean_inc(v_a_875_);
struct lean_results_1 _res = {v_a_875_, v_tag_876_};
return _res;
}
else
{
lean_object* v_a_877_; uint8_t v_tag_878_; 
v_a_877_ = lean_ctor_get(v_x_873_, 0);
v_tag_878_ = 0;
lean_inc(v_a_877_);
struct lean_results_1 _res = {v_a_877_, v_tag_878_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg___boxed(lean_object* v_x_879_, lean_object* v___y_880_){
_start:
{
lean_object* v_res_881_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_x_879_);
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
lean_dec_ref(v_x_879_);
return v_res_881_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7(lean_object* v_e_882_){
_start:
{
if (lean_ptr_tag(v_e_882_) == 0)
{
uint8_t v___x_883_; 
v___x_883_ = 2;
return v___x_883_;
}
else
{
uint8_t v___x_884_; 
v___x_884_ = 0;
return v___x_884_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7___boxed(lean_object* v_e_885_){
_start:
{
uint8_t v_res_886_; lean_object* v_r_887_; 
v_res_886_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7(v_e_885_);
lean_dec_ref(v_e_885_);
v_r_887_ = lean_box(v_res_886_);
return v_r_887_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_889_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__0));
v___x_890_ = l_Lean_stringToMessageData(v___x_889_);
return v___x_890_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(lean_object* v_cls_891_, uint8_t v_collapsed_892_, lean_object* v_tag_893_, lean_object* v_opts_894_, uint8_t v_clsEnabled_895_, lean_object* v_oldTraces_896_, lean_object* v_msg_897_, lean_object* v_resStartStop_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_){
_start:
{
lean_object* v_fst_904_; lean_object* v_snd_905_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v_data_909_; lean_object* v_fst_914_; lean_object* v_snd_915_; lean_object* v___x_916_; uint8_t v___x_917_; lean_object* v___y_919_; lean_object* v_a_920_; uint8_t v___y_935_; double v___y_968_; 
v_fst_904_ = lean_ctor_get(v_resStartStop_898_, 0);
lean_inc(v_fst_904_);
v_snd_905_ = lean_ctor_get(v_resStartStop_898_, 1);
lean_inc(v_snd_905_);
lean_dec_ref(v_resStartStop_898_);
v_fst_914_ = lean_ctor_get(v_snd_905_, 0);
lean_inc(v_fst_914_);
v_snd_915_ = lean_ctor_get(v_snd_905_, 1);
lean_inc(v_snd_915_);
lean_dec(v_snd_905_);
v___x_916_ = l_Lean_trace_profiler;
v___x_917_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_894_, v___x_916_);
if (v___x_917_ == 0)
{
v___y_935_ = v___x_917_;
goto v___jp_934_;
}
else
{
lean_object* v___x_973_; uint8_t v___x_974_; 
v___x_973_ = l_Lean_trace_profiler_useHeartbeats;
v___x_974_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_894_, v___x_973_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; lean_object* v___x_976_; double v___x_977_; double v___x_978_; double v___x_979_; 
v___x_975_ = l_Lean_trace_profiler_threshold;
v___x_976_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_894_, v___x_975_);
v___x_977_ = lean_float_of_nat(v___x_976_);
lean_dec(v___x_976_);
v___x_978_ = lean_float_of_bits(4652007308841189376ULL);
v___x_979_ = lean_float_div(v___x_977_, v___x_978_);
v___y_968_ = v___x_979_;
goto v___jp_967_;
}
else
{
lean_object* v___x_980_; lean_object* v___x_981_; double v___x_982_; 
v___x_980_ = l_Lean_trace_profiler_threshold;
v___x_981_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_894_, v___x_980_);
v___x_982_ = lean_float_of_nat(v___x_981_);
lean_dec(v___x_981_);
v___y_968_ = v___x_982_;
goto v___jp_967_;
}
}
v___jp_906_:
{
lean_object* v___y_910_; uint8_t v___y_911_; 
lean_inc(v___y_907_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(v_oldTraces_896_, v_data_909_, v___y_907_, v___y_908_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
if (v___y_911_ == 0)
{
lean_object* v___y_912_; uint8_t v___y_913_; 
lean_dec(v___y_910_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_fst_904_);
v___y_912_ = _res.v0;
v___y_913_ = _res.v1;
}
lean_dec(v_fst_904_);
struct lean_results_1 _res = {v___y_912_, v___y_913_};
return _res;
}
else
{
lean_dec(v_fst_904_);
struct lean_results_1 _res = {v___y_910_, v___y_911_};
return _res;
}
}
v___jp_918_:
{
uint8_t v_result_921_; lean_object* v___x_922_; lean_object* v___x_923_; double v___x_924_; lean_object* v_data_925_; 
v_result_921_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7(v_fst_904_);
v___x_922_ = lean_box(v_result_921_);
v___x_923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_923_, 0, v___x_922_);
v___x_924_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_893_);
lean_inc_ref(v___x_923_);
lean_inc(v_cls_891_);
v_data_925_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_925_, 0, v_cls_891_);
lean_ctor_set(v_data_925_, 1, v___x_923_);
lean_ctor_set(v_data_925_, 2, v_tag_893_);
lean_ctor_set_float(v_data_925_, sizeof(void*)*3, v___x_924_);
lean_ctor_set_float(v_data_925_, sizeof(void*)*3 + 8, v___x_924_);
lean_ctor_set_uint8(v_data_925_, sizeof(void*)*3 + 16, v_collapsed_892_);
if (v___x_917_ == 0)
{
lean_dec_ref_known(v___x_923_, 1);
lean_dec(v_snd_915_);
lean_dec(v_fst_914_);
lean_dec_ref(v_tag_893_);
lean_dec(v_cls_891_);
v___y_907_ = v___y_919_;
v___y_908_ = v_a_920_;
v_data_909_ = v_data_925_;
goto v___jp_906_;
}
else
{
lean_object* v_data_926_; double v___x_927_; double v___x_928_; 
lean_dec_ref_known(v_data_925_, 3);
v_data_926_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_926_, 0, v_cls_891_);
lean_ctor_set(v_data_926_, 1, v___x_923_);
lean_ctor_set(v_data_926_, 2, v_tag_893_);
v___x_927_ = lean_unbox_float(v_fst_914_);
lean_dec(v_fst_914_);
lean_ctor_set_float(v_data_926_, sizeof(void*)*3, v___x_927_);
v___x_928_ = lean_unbox_float(v_snd_915_);
lean_dec(v_snd_915_);
lean_ctor_set_float(v_data_926_, sizeof(void*)*3 + 8, v___x_928_);
lean_ctor_set_uint8(v_data_926_, sizeof(void*)*3 + 16, v_collapsed_892_);
v___y_907_ = v___y_919_;
v___y_908_ = v_a_920_;
v_data_909_ = v_data_926_;
goto v___jp_906_;
}
}
v___jp_929_:
{
lean_object* v_ref_930_; lean_object* v___x_931_; 
v_ref_930_ = lean_ctor_get(v___y_901_, 2);
lean_inc(v___y_902_);
lean_inc_ref(v___y_901_);
lean_inc(v___y_900_);
lean_inc_ref(v___y_899_);
lean_inc(v_fst_904_);
v___x_931_ = lean_apply_6(v_msg_897_, v_fst_904_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, lean_box(0));
if (lean_ptr_tag(v___x_931_) == 0)
{
lean_object* v_a_932_; 
v_a_932_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_a_932_);
lean_dec_ref_known(v___x_931_, 1);
v___y_919_ = v_ref_930_;
v_a_920_ = v_a_932_;
goto v___jp_918_;
}
else
{
lean_object* v___x_933_; 
lean_dec_ref_known(v___x_931_, 1);
v___x_933_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1);
v___y_919_ = v_ref_930_;
v_a_920_ = v___x_933_;
goto v___jp_918_;
}
}
v___jp_934_:
{
if (v_clsEnabled_895_ == 0)
{
if (v___y_935_ == 0)
{
lean_object* v___x_936_; lean_object* v_traceState_937_; lean_object* v_env_938_; lean_object* v_nextMacroScope_939_; lean_object* v_ngen_940_; lean_object* v_auxDeclNGen_941_; lean_object* v_cache_942_; lean_object* v_recordedDeps_943_; lean_object* v_messages_944_; lean_object* v_infoState_945_; lean_object* v_snapshotTasks_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_966_; 
lean_dec(v_snd_915_);
lean_dec(v_fst_914_);
lean_dec_ref(v_msg_897_);
lean_dec_ref(v_tag_893_);
lean_dec(v_cls_891_);
v___x_936_ = lean_st_ref_take(v___y_902_);
v_traceState_937_ = lean_ctor_get(v___x_936_, 4);
v_env_938_ = lean_ctor_get(v___x_936_, 0);
v_nextMacroScope_939_ = lean_ctor_get(v___x_936_, 1);
v_ngen_940_ = lean_ctor_get(v___x_936_, 2);
v_auxDeclNGen_941_ = lean_ctor_get(v___x_936_, 3);
v_cache_942_ = lean_ctor_get(v___x_936_, 5);
v_recordedDeps_943_ = lean_ctor_get(v___x_936_, 6);
v_messages_944_ = lean_ctor_get(v___x_936_, 7);
v_infoState_945_ = lean_ctor_get(v___x_936_, 8);
v_snapshotTasks_946_ = lean_ctor_get(v___x_936_, 9);
v_isSharedCheck_966_ = !lean_is_exclusive(v___x_936_);
if (v_isSharedCheck_966_ == 0)
{
v___x_948_ = v___x_936_;
v_isShared_949_ = v_isSharedCheck_966_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_snapshotTasks_946_);
lean_inc(v_infoState_945_);
lean_inc(v_messages_944_);
lean_inc(v_recordedDeps_943_);
lean_inc(v_cache_942_);
lean_inc(v_traceState_937_);
lean_inc(v_auxDeclNGen_941_);
lean_inc(v_ngen_940_);
lean_inc(v_nextMacroScope_939_);
lean_inc(v_env_938_);
lean_dec(v___x_936_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_966_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
uint64_t v_tid_950_; lean_object* v_traces_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_965_; 
v_tid_950_ = lean_ctor_get_uint64(v_traceState_937_, sizeof(void*)*1);
v_traces_951_ = lean_ctor_get(v_traceState_937_, 0);
v_isSharedCheck_965_ = !lean_is_exclusive(v_traceState_937_);
if (v_isSharedCheck_965_ == 0)
{
v___x_953_ = v_traceState_937_;
v_isShared_954_ = v_isSharedCheck_965_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_traces_951_);
lean_dec(v_traceState_937_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_965_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_955_; lean_object* v___x_957_; 
v___x_955_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_896_, v_traces_951_);
lean_dec_ref(v_traces_951_);
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 0, v___x_955_);
v___x_957_ = v___x_953_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v___x_955_);
lean_ctor_set_uint64(v_reuseFailAlloc_964_, sizeof(void*)*1, v_tid_950_);
v___x_957_ = v_reuseFailAlloc_964_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
lean_object* v___x_959_; 
if (v_isShared_949_ == 0)
{
lean_ctor_set(v___x_948_, 4, v___x_957_);
v___x_959_ = v___x_948_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_env_938_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v_nextMacroScope_939_);
lean_ctor_set(v_reuseFailAlloc_963_, 2, v_ngen_940_);
lean_ctor_set(v_reuseFailAlloc_963_, 3, v_auxDeclNGen_941_);
lean_ctor_set(v_reuseFailAlloc_963_, 4, v___x_957_);
lean_ctor_set(v_reuseFailAlloc_963_, 5, v_cache_942_);
lean_ctor_set(v_reuseFailAlloc_963_, 6, v_recordedDeps_943_);
lean_ctor_set(v_reuseFailAlloc_963_, 7, v_messages_944_);
lean_ctor_set(v_reuseFailAlloc_963_, 8, v_infoState_945_);
lean_ctor_set(v_reuseFailAlloc_963_, 9, v_snapshotTasks_946_);
v___x_959_ = v_reuseFailAlloc_963_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
lean_object* v___x_960_; lean_object* v___y_961_; uint8_t v___y_962_; 
v___x_960_ = lean_st_ref_put(v___y_902_, v___x_959_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_fst_904_);
v___y_961_ = _res.v0;
v___y_962_ = _res.v1;
}
lean_dec(v_fst_904_);
struct lean_results_1 _res = {v___y_961_, v___y_962_};
return _res;
}
}
}
}
}
else
{
goto v___jp_929_;
}
}
else
{
goto v___jp_929_;
}
}
v___jp_967_:
{
double v___x_969_; double v___x_970_; double v___x_971_; uint8_t v___x_972_; 
v___x_969_ = lean_unbox_float(v_snd_915_);
v___x_970_ = lean_unbox_float(v_fst_914_);
v___x_971_ = lean_float_sub(v___x_969_, v___x_970_);
v___x_972_ = lean_float_decLt(v___y_968_, v___x_971_);
v___y_935_ = v___x_972_;
goto v___jp_934_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___boxed(lean_object* v_cls_983_, lean_object* v_collapsed_984_, lean_object* v_tag_985_, lean_object* v_opts_986_, lean_object* v_clsEnabled_987_, lean_object* v_oldTraces_988_, lean_object* v_msg_989_, lean_object* v_resStartStop_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_){
_start:
{
uint8_t v_collapsed_boxed_996_; uint8_t v_clsEnabled_boxed_997_; lean_object* v_res_998_; 
v_collapsed_boxed_996_ = lean_unbox(v_collapsed_984_);
v_clsEnabled_boxed_997_ = lean_unbox(v_clsEnabled_987_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_983_, v_collapsed_boxed_996_, v_tag_985_, v_opts_986_, v_clsEnabled_boxed_997_, v_oldTraces_988_, v_msg_989_, v_resStartStop_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v_res_998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_998_, 0, _res.v0);
}
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v___y_992_);
lean_dec_ref(v___y_991_);
lean_dec_ref(v_opts_986_);
return v_res_998_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4(void){
_start:
{
lean_object* v___x_1003_; 
v___x_1003_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1003_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5(void){
_start:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1004_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4);
v___x_1005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1004_);
return v___x_1005_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2(void){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1006_ = lean_box(0);
v___x_1007_ = lean_unsigned_to_nat(16u);
v___x_1008_ = lean_mk_array(v___x_1007_, v___x_1006_);
return v___x_1008_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3(void){
_start:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1009_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2);
v___x_1010_ = lean_unsigned_to_nat(0u);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1010_);
lean_ctor_set(v___x_1011_, 1, v___x_1009_);
return v___x_1011_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6(void){
_start:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; lean_object* v___x_1015_; 
v___x_1012_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1013_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3);
v___x_1014_ = 1;
v___x_1015_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1015_, 0, v___x_1013_);
lean_ctor_set(v___x_1015_, 1, v___x_1012_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*2, v___x_1014_);
return v___x_1015_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8(void){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1016_ = lean_unsigned_to_nat(32u);
v___x_1017_ = lean_mk_empty_array_with_capacity(v___x_1016_);
v___x_1018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1017_);
return v___x_1018_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9(void){
_start:
{
size_t v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1019_ = ((size_t)5ULL);
v___x_1020_ = lean_unsigned_to_nat(0u);
v___x_1021_ = lean_unsigned_to_nat(32u);
v___x_1022_ = lean_mk_empty_array_with_capacity(v___x_1021_);
v___x_1023_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8);
v___x_1024_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v___x_1022_);
lean_ctor_set(v___x_1024_, 2, v___x_1020_);
lean_ctor_set(v___x_1024_, 3, v___x_1020_);
lean_ctor_set_usize(v___x_1024_, 4, v___x_1019_);
return v___x_1024_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10(void){
_start:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1025_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9);
v___x_1026_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1027_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
lean_ctor_set(v___x_1027_, 2, v___x_1026_);
lean_ctor_set(v___x_1027_, 3, v___x_1025_);
return v___x_1027_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7(void){
_start:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1028_ = lean_unsigned_to_nat(0u);
v___x_1029_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
lean_ctor_set(v___x_1030_, 1, v___x_1028_);
return v___x_1030_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11(void){
_start:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1031_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10);
v___x_1032_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7);
v___x_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1032_);
lean_ctor_set(v___x_1033_, 1, v___x_1031_);
return v___x_1033_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(lean_object* v_declName_1034_, lean_object* v_as_1035_, size_t v_i_1036_, size_t v_stop_1037_, lean_object* v_b_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
uint8_t v___x_1044_; 
v___x_1044_ = lean_usize_dec_eq(v_i_1036_, v_stop_1037_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; lean_object* v___y_1046_; uint8_t v___y_1047_; 
v___x_1045_ = lean_array_uget_borrowed(v_as_1035_, v_i_1036_);
lean_inc(v___x_1045_);
lean_inc(v_declName_1034_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1034_, v___x_1045_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
if (v___y_1047_ == 0)
{
size_t v___x_1048_; size_t v___x_1049_; 
v___x_1048_ = ((size_t)1ULL);
v___x_1049_ = lean_usize_add(v_i_1036_, v___x_1048_);
v_i_1036_ = v___x_1049_;
v_b_1038_ = v___y_1046_;
goto _start;
}
else
{
lean_dec(v_declName_1034_);
struct lean_results_1 _res = {v___y_1046_, v___y_1047_};
return _res;
}
}
else
{
uint8_t v_tag_1052_; 
lean_dec(v_declName_1034_);
v_tag_1052_ = 0;
struct lean_results_1 _res = {v_b_1038_, v_tag_1052_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13(void){
_start:
{
lean_object* v___x_1054_; lean_object* v___x_1055_; 
v___x_1054_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__12));
v___x_1055_ = l_Lean_stringToMessageData(v___x_1054_);
return v___x_1055_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21(void){
_start:
{
lean_object* v_cls_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; 
v_cls_1068_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
v___x_1069_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20));
v___x_1070_ = l_Lean_Name_append(v___x_1069_, v_cls_1068_);
return v___x_1070_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23(void){
_start:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___x_1072_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__22));
v___x_1073_ = l_Lean_stringToMessageData(v___x_1072_);
return v___x_1073_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1075_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__24));
v___x_1076_ = l_Lean_stringToMessageData(v___x_1075_);
return v___x_1076_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27(void){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1078_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__26));
v___x_1079_ = l_Lean_stringToMessageData(v___x_1078_);
return v___x_1079_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1081_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__28));
v___x_1082_ = l_Lean_stringToMessageData(v___x_1081_);
return v___x_1082_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__30));
v___x_1085_ = l_Lean_stringToMessageData(v___x_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(lean_object* v_val_1086_, lean_object* v___x_1087_, lean_object* v_declName_1088_, lean_object* v_____r_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1095_ = lean_array_get_size(v_val_1086_);
v___x_1096_ = lean_box(0);
v___x_1097_ = lean_nat_dec_lt(v___x_1087_, v___x_1095_);
if (v___x_1097_ == 0)
{
uint8_t v_tag_1098_; 
lean_dec(v_declName_1088_);
v_tag_1098_ = 0;
struct lean_results_1 _res = {v___x_1096_, v_tag_1098_};
return _res;
}
else
{
size_t v___x_1099_; size_t v___x_1100_; 
v___x_1099_ = ((size_t)0ULL);
v___x_1100_ = lean_usize_of_nat(v___x_1095_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(v_declName_1088_, v_val_1086_, v___x_1099_, v___x_1100_, v___x_1096_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
}
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33(void){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1104_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__32));
v___x_1105_ = l_Lean_stringToMessageData(v___x_1104_);
return v___x_1105_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35(void){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1107_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__34));
v___x_1108_ = l_Lean_stringToMessageData(v___x_1107_);
return v___x_1108_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37(void){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1110_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__36));
v___x_1111_ = l_Lean_stringToMessageData(v___x_1110_);
return v___x_1111_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39(void){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__38));
v___x_1114_ = l_Lean_stringToMessageData(v___x_1113_);
return v___x_1114_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41(void){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__40));
v___x_1117_ = l_Lean_stringToMessageData(v___x_1116_);
return v___x_1117_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(lean_object* v_declName_1118_, lean_object* v_mvarId_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_){
_start:
{
lean_object* v_toCold_1131_; lean_object* v_options_1132_; lean_object* v_inheritedTraceOptions_1133_; uint8_t v_hasTrace_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v_toCold_1131_ = lean_ctor_get(v_a_1122_, 0);
v_options_1132_ = lean_ctor_get(v_toCold_1131_, 2);
v_inheritedTraceOptions_1133_ = lean_ctor_get(v_toCold_1131_, 11);
v_hasTrace_1134_ = lean_ctor_get_uint8(v_options_1132_, sizeof(void*)*1);
v___x_1135_ = lean_unsigned_to_nat(0u);
v___x_1136_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__0));
if (v_hasTrace_1134_ == 0)
{
lean_object* v___y_1137_; uint8_t v___y_1138_; 
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryURefl(v_mvarId_1119_, v___x_1136_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
uint8_t v___x_1139_; 
v___x_1139_ = lean_unbox(v___y_1137_);
lean_dec(v___y_1137_);
if (v___x_1139_ == 0)
{
uint8_t v___x_1140_; lean_object* v___y_1141_; uint8_t v___y_1142_; 
v___x_1140_ = 1;
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1141_ = _res.v0;
v___y_1142_ = _res.v1;
}
if (v___y_1142_ == 0)
{
uint8_t v___x_1143_; 
v___x_1143_ = lean_unbox(v___y_1141_);
if (v___x_1143_ == 0)
{
lean_object* v___y_1144_; uint8_t v___y_1145_; 
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
if (v___y_1145_ == 0)
{
if (lean_obj_tag(v___y_1144_) == 1)
{
lean_object* v_val_1146_; 
lean_dec(v___y_1141_);
lean_dec(v_mvarId_1119_);
v_val_1146_ = lean_ctor_get(v___y_1144_, 0);
lean_inc(v_val_1146_);
lean_dec_ref_known(v___y_1144_, 1);
v_mvarId_1119_ = v_val_1146_;
goto _start;
}
else
{
lean_object* v___y_1149_; uint8_t v___y_1150_; 
lean_dec(v___y_1144_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1149_ = _res.v0;
v___y_1150_ = _res.v1;
}
if (v___y_1150_ == 0)
{
if (lean_obj_tag(v___y_1149_) == 1)
{
lean_object* v_val_1151_; 
lean_dec(v___y_1141_);
lean_dec(v_mvarId_1119_);
v_val_1151_ = lean_ctor_get(v___y_1149_, 0);
lean_inc(v_val_1151_);
lean_dec_ref_known(v___y_1149_, 1);
v_mvarId_1119_ = v_val_1151_;
goto _start;
}
else
{
lean_object* v___y_1154_; uint8_t v___y_1155_; 
lean_dec(v___y_1149_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_1119_, v___x_1140_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
if (v___y_1155_ == 0)
{
if (lean_obj_tag(v___y_1154_) == 1)
{
lean_object* v_val_1156_; 
lean_dec(v___y_1141_);
lean_dec(v_mvarId_1119_);
v_val_1156_ = lean_ctor_get(v___y_1154_, 0);
lean_inc(v_val_1156_);
lean_dec_ref_known(v___y_1154_, 1);
v_mvarId_1119_ = v_val_1156_;
goto _start;
}
else
{
lean_object* v___x_1159_; lean_object* v___x_1160_; uint8_t v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; uint8_t v___x_1164_; uint8_t v___x_1165_; uint8_t v___x_1166_; uint8_t v___x_1167_; uint8_t v___x_1168_; uint8_t v___x_1169_; uint8_t v___x_1170_; uint8_t v___x_1171_; uint8_t v___x_1172_; uint8_t v___x_1173_; uint8_t v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
lean_dec(v___y_1154_);
v___x_1159_ = lean_unsigned_to_nat(100000u);
v___x_1160_ = lean_unsigned_to_nat(2u);
v___x_1161_ = 0;
v___x_1162_ = lean_box(0);
v___x_1163_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1163_, 0, v___x_1159_);
lean_ctor_set(v___x_1163_, 1, v___x_1160_);
lean_ctor_set(v___x_1163_, 2, v___x_1162_);
v___x_1164_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3, v___x_1164_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 1, v___x_1140_);
v___x_1165_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 2, v___x_1165_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 3, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 4, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 5, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 6, v___x_1161_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 7, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 8, v___x_1140_);
v___x_1166_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 9, v___x_1166_);
v___x_1167_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 10, v___x_1167_);
v___x_1168_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 11, v___x_1168_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 12, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 13, v___x_1140_);
v___x_1169_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 14, v___x_1169_);
v___x_1170_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 15, v___x_1170_);
v___x_1171_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 16, v___x_1171_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 17, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 18, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 19, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 20, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 21, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 22, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 23, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 24, v___x_1140_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 25, v___x_1140_);
v___x_1172_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 26, v___x_1172_);
v___x_1173_ = lean_unbox(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 27, v___x_1173_);
v___x_1174_ = lean_unbox(v___y_1141_);
lean_dec(v___y_1141_);
lean_ctor_set_uint8(v___x_1163_, sizeof(void*)*3 + 28, v___x_1174_);
v___x_1175_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1));
v___x_1176_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6);
v___x_1177_ = l_Lean_Options_empty;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkContext___redArg(v___x_1163_, v___x_1175_, v___x_1176_, v___x_1177_, v_a_1120_, v_a_1122_, v_a_1123_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
if (v___y_1179_ == 0)
{
lean_object* v___x_1180_; lean_object* v___y_1181_; uint8_t v___y_1182_; 
v___x_1180_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_simpTargetStar(v_mvarId_1119_, v___y_1178_, v___x_1175_, v___x_1162_, v___x_1180_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1181_ = _res.v0;
v___y_1182_ = _res.v1;
}
if (v___y_1182_ == 0)
{
lean_object* v_fst_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1223_; 
v_fst_1183_ = lean_ctor_get(v___y_1181_, 0);
v_isSharedCheck_1223_ = !lean_is_exclusive(v___y_1181_);
if (v_isSharedCheck_1223_ == 0)
{
lean_object* v_unused_1224_; 
v_unused_1224_ = lean_ctor_get(v___y_1181_, 1);
lean_dec(v_unused_1224_);
v___x_1185_ = v___y_1181_;
v_isShared_1186_ = v_isSharedCheck_1223_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_fst_1183_);
lean_dec(v___y_1181_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1223_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
if (!lean_is_scalar(v_fst_1183_))
{
lean_object* v_mvarId_1220_; 
lean_del_object(v___x_1185_);
lean_dec(v_mvarId_1119_);
v_mvarId_1220_ = lean_ctor_get(v_fst_1183_, 0);
lean_inc(v_mvarId_1220_);
lean_dec_ref_known(v_fst_1183_, 1);
v_mvarId_1119_ = v_mvarId_1220_;
goto _start;
}
else
switch(lean_unbox(v_fst_1183_))
{
case 0:
{
lean_object* v___x_1187_; uint8_t v_tag_1188_; 
lean_del_object(v___x_1185_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___x_1187_ = lean_box(0);
v_tag_1188_ = 0;
struct lean_results_1 _res = {v___x_1187_, v_tag_1188_};
return _res;
}
case 1:
{
lean_object* v___y_1189_; uint8_t v___y_1190_; 
lean_inc(v_declName_1118_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_1119_, v_declName_1118_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
if (v___y_1190_ == 0)
{
if (lean_obj_tag(v___y_1189_) == 1)
{
lean_object* v_val_1191_; 
lean_del_object(v___x_1185_);
lean_dec(v_mvarId_1119_);
v_val_1191_ = lean_ctor_get(v___y_1189_, 0);
lean_inc(v_val_1191_);
lean_dec_ref_known(v___y_1189_, 1);
v_mvarId_1119_ = v_val_1191_;
goto _start;
}
else
{
lean_object* v___y_1194_; uint8_t v___y_1195_; 
lean_dec(v___y_1189_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1194_ = _res.v0;
v___y_1195_ = _res.v1;
}
if (v___y_1195_ == 0)
{
if (lean_obj_tag(v___y_1194_) == 1)
{
lean_object* v_val_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; 
lean_del_object(v___x_1185_);
lean_dec(v_mvarId_1119_);
v_val_1196_ = lean_ctor_get(v___y_1194_, 0);
lean_inc(v_val_1196_);
lean_dec_ref_known(v___y_1194_, 1);
v___x_1197_ = lean_array_get_size(v_val_1196_);
v___x_1198_ = lean_box(0);
v___x_1199_ = lean_nat_dec_lt(v___x_1135_, v___x_1197_);
if (v___x_1199_ == 0)
{
uint8_t v_tag_1200_; 
lean_dec(v_val_1196_);
lean_dec(v_declName_1118_);
v_tag_1200_ = 0;
struct lean_results_1 _res = {v___x_1198_, v_tag_1200_};
return _res;
}
else
{
size_t v___x_1201_; size_t v___x_1202_; lean_object* v___y_1203_; uint8_t v___y_1204_; 
v___x_1201_ = ((size_t)0ULL);
v___x_1202_ = lean_usize_of_nat(v___x_1197_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(v_declName_1118_, v_val_1196_, v___x_1201_, v___x_1202_, v___x_1198_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1203_ = _res.v0;
v___y_1204_ = _res.v1;
}
lean_dec(v_val_1196_);
struct lean_results_1 _res = {v___y_1203_, v___y_1204_};
return _res;
}
}
else
{
lean_object* v___y_1205_; uint8_t v___y_1206_; 
lean_dec(v___y_1194_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_splitTarget_x3f(v_mvarId_1119_, v___x_1140_, v___x_1140_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1205_ = _res.v0;
v___y_1206_ = _res.v1;
}
if (v___y_1206_ == 0)
{
if (lean_obj_tag(v___y_1205_) == 1)
{
lean_object* v_val_1207_; 
lean_del_object(v___x_1185_);
lean_dec(v_mvarId_1119_);
v_val_1207_ = lean_ctor_get(v___y_1205_, 0);
lean_inc(v_val_1207_);
lean_dec_ref_known(v___y_1205_, 1);
return l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1118_, v_val_1207_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
}
else
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1213_; 
lean_dec(v___y_1205_);
lean_dec(v_declName_1118_);
v___x_1210_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13);
v___x_1211_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1211_, 0, v_mvarId_1119_);
if (v_isShared_1186_ == 0)
{
lean_ctor_set_tag(v___x_1185_, 8);
lean_ctor_set(v___x_1185_, 1, v___x_1211_);
lean_ctor_set(v___x_1185_, 0, v___x_1210_);
v___x_1213_ = v___x_1185_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1216_; 
v_reuseFailAlloc_1216_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1216_, 0, v___x_1210_);
lean_ctor_set(v_reuseFailAlloc_1216_, 1, v___x_1211_);
v___x_1213_ = v_reuseFailAlloc_1216_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1213_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
}
}
}
else
{
uint8_t v_tag_1217_; 
lean_del_object(v___x_1185_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1217_ = 1;
struct lean_results_1 _res = {v___y_1205_, v_tag_1217_};
return _res;
}
}
}
else
{
uint8_t v_tag_1218_; 
lean_del_object(v___x_1185_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1218_ = 1;
struct lean_results_1 _res = {v___y_1194_, v_tag_1218_};
return _res;
}
}
}
else
{
uint8_t v_tag_1219_; 
lean_del_object(v___x_1185_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1219_ = 1;
struct lean_results_1 _res = {v___y_1189_, v_tag_1219_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
uint8_t v_tag_1225_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1225_ = 1;
struct lean_results_1 _res = {v___y_1181_, v_tag_1225_};
return _res;
}
}
else
{
uint8_t v_tag_1226_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1226_ = 1;
struct lean_results_1 _res = {v___y_1178_, v_tag_1226_};
return _res;
}
}
}
else
{
uint8_t v_tag_1227_; 
lean_dec(v___y_1141_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1227_ = 1;
struct lean_results_1 _res = {v___y_1154_, v_tag_1227_};
return _res;
}
}
}
else
{
uint8_t v_tag_1228_; 
lean_dec(v___y_1141_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1228_ = 1;
struct lean_results_1 _res = {v___y_1149_, v_tag_1228_};
return _res;
}
}
}
else
{
uint8_t v_tag_1229_; 
lean_dec(v___y_1141_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1229_ = 1;
struct lean_results_1 _res = {v___y_1144_, v_tag_1229_};
return _res;
}
}
else
{
lean_object* v___x_1230_; uint8_t v_tag_1231_; 
lean_dec(v___y_1141_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___x_1230_ = lean_box(0);
v_tag_1231_ = 0;
struct lean_results_1 _res = {v___x_1230_, v_tag_1231_};
return _res;
}
}
else
{
uint8_t v_tag_1232_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1232_ = 1;
struct lean_results_1 _res = {v___y_1141_, v_tag_1232_};
return _res;
}
}
else
{
lean_object* v___x_1233_; uint8_t v_tag_1234_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___x_1233_ = lean_box(0);
v_tag_1234_ = 0;
struct lean_results_1 _res = {v___x_1233_, v_tag_1234_};
return _res;
}
}
else
{
uint8_t v_tag_1235_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1235_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1235_};
return _res;
}
}
else
{
lean_object* v___f_1236_; lean_object* v_cls_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; uint8_t v___x_1240_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v_a_1244_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v_a_1257_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v_a_1262_; lean_object* v___y_1265_; lean_object* v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v_a_1273_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v_a_1289_; lean_object* v___y_1292_; lean_object* v___y_1293_; lean_object* v_a_1294_; lean_object* v___y_1297_; lean_object* v___y_1298_; lean_object* v___y_1299_; 
lean_inc(v_mvarId_1119_);
v___f_1236_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1236_, 0, v_mvarId_1119_);
v_cls_1237_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
v___x_1238_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0));
v___x_1239_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21);
v___x_1240_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1133_, v_options_1132_, v___x_1239_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1552_; uint8_t v___x_1553_; 
v___x_1552_ = l_Lean_trace_profiler;
v___x_1553_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_1132_, v___x_1552_);
if (v___x_1553_ == 0)
{
lean_object* v___y_1554_; uint8_t v___y_1555_; 
lean_dec_ref(v___f_1236_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryURefl(v_mvarId_1119_, v___x_1136_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1554_ = _res.v0;
v___y_1555_ = _res.v1;
}
if (v___y_1555_ == 0)
{
uint8_t v___x_1556_; 
v___x_1556_ = lean_unbox(v___y_1554_);
lean_dec(v___y_1554_);
if (v___x_1556_ == 0)
{
lean_object* v___y_1557_; uint8_t v___y_1558_; 
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1557_ = _res.v0;
v___y_1558_ = _res.v1;
}
if (v___y_1558_ == 0)
{
uint8_t v___x_1559_; 
v___x_1559_ = lean_unbox(v___y_1557_);
if (v___x_1559_ == 0)
{
lean_object* v___y_1560_; uint8_t v___y_1561_; 
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1560_ = _res.v0;
v___y_1561_ = _res.v1;
}
if (v___y_1561_ == 0)
{
if (lean_obj_tag(v___y_1560_) == 1)
{
lean_dec(v___y_1557_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1562_; 
v_val_1562_ = lean_ctor_get(v___y_1560_, 0);
lean_inc(v_val_1562_);
lean_dec_ref_known(v___y_1560_, 1);
v_mvarId_1119_ = v_val_1562_;
goto _start;
}
else
{
lean_object* v_val_1565_; lean_object* v___x_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; 
v_val_1565_ = lean_ctor_get(v___y_1560_, 0);
lean_inc(v_val_1565_);
lean_dec_ref_known(v___y_1560_, 1);
v___x_1566_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1566_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1567_ = _res.v0;
v___y_1568_ = _res.v1;
}
if (v___y_1568_ == 0)
{
lean_dec(v___y_1567_);
v_mvarId_1119_ = v_val_1565_;
goto _start;
}
else
{
lean_dec(v_val_1565_);
lean_dec(v_declName_1118_);
struct lean_results_1 _res = {v___y_1567_, v___y_1568_};
return _res;
}
}
}
else
{
lean_object* v___y_1571_; uint8_t v___y_1572_; 
lean_dec(v___y_1560_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1571_ = _res.v0;
v___y_1572_ = _res.v1;
}
if (v___y_1572_ == 0)
{
if (lean_obj_tag(v___y_1571_) == 1)
{
lean_dec(v___y_1557_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1573_; 
v_val_1573_ = lean_ctor_get(v___y_1571_, 0);
lean_inc(v_val_1573_);
lean_dec_ref_known(v___y_1571_, 1);
v_mvarId_1119_ = v_val_1573_;
goto _start;
}
else
{
lean_object* v_val_1576_; lean_object* v___x_1577_; lean_object* v___y_1578_; uint8_t v___y_1579_; 
v_val_1576_ = lean_ctor_get(v___y_1571_, 0);
lean_inc(v_val_1576_);
lean_dec_ref_known(v___y_1571_, 1);
v___x_1577_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1577_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1578_ = _res.v0;
v___y_1579_ = _res.v1;
}
if (v___y_1579_ == 0)
{
lean_dec(v___y_1578_);
v_mvarId_1119_ = v_val_1576_;
goto _start;
}
else
{
lean_dec(v_val_1576_);
lean_dec(v_declName_1118_);
struct lean_results_1 _res = {v___y_1578_, v___y_1579_};
return _res;
}
}
}
else
{
lean_object* v___y_1582_; uint8_t v___y_1583_; 
lean_dec(v___y_1571_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_1119_, v_hasTrace_1134_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
if (lean_obj_tag(v___y_1582_) == 1)
{
lean_dec(v___y_1557_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1584_; 
v_val_1584_ = lean_ctor_get(v___y_1582_, 0);
lean_inc(v_val_1584_);
lean_dec_ref_known(v___y_1582_, 1);
v_mvarId_1119_ = v_val_1584_;
goto _start;
}
else
{
lean_object* v_val_1587_; lean_object* v___x_1588_; lean_object* v___y_1589_; uint8_t v___y_1590_; 
v_val_1587_ = lean_ctor_get(v___y_1582_, 0);
lean_inc(v_val_1587_);
lean_dec_ref_known(v___y_1582_, 1);
v___x_1588_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1588_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1589_ = _res.v0;
v___y_1590_ = _res.v1;
}
if (v___y_1590_ == 0)
{
lean_dec(v___y_1589_);
v_mvarId_1119_ = v_val_1587_;
goto _start;
}
else
{
lean_dec(v_val_1587_);
lean_dec(v_declName_1118_);
struct lean_results_1 _res = {v___y_1589_, v___y_1590_};
return _res;
}
}
}
else
{
lean_object* v___x_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; uint8_t v___x_1598_; uint8_t v___x_1599_; uint8_t v___x_1600_; uint8_t v___x_1601_; uint8_t v___x_1602_; uint8_t v___x_1603_; uint8_t v___x_1604_; uint8_t v___x_1605_; uint8_t v___x_1606_; uint8_t v___x_1607_; uint8_t v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___y_1614_; uint8_t v___y_1615_; 
lean_dec(v___y_1582_);
v___x_1593_ = lean_unsigned_to_nat(100000u);
v___x_1594_ = lean_unsigned_to_nat(2u);
v___x_1595_ = 0;
v___x_1596_ = lean_box(0);
v___x_1597_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1597_, 0, v___x_1593_);
lean_ctor_set(v___x_1597_, 1, v___x_1594_);
lean_ctor_set(v___x_1597_, 2, v___x_1596_);
v___x_1598_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3, v___x_1598_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 1, v_hasTrace_1134_);
v___x_1599_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 2, v___x_1599_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 3, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 4, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 5, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 6, v___x_1595_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 7, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 8, v_hasTrace_1134_);
v___x_1600_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 9, v___x_1600_);
v___x_1601_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 10, v___x_1601_);
v___x_1602_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 11, v___x_1602_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 12, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 13, v_hasTrace_1134_);
v___x_1603_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 14, v___x_1603_);
v___x_1604_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 15, v___x_1604_);
v___x_1605_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 16, v___x_1605_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 17, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 18, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 19, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 20, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 21, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 22, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 23, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 24, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 25, v_hasTrace_1134_);
v___x_1606_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 26, v___x_1606_);
v___x_1607_ = lean_unbox(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 27, v___x_1607_);
v___x_1608_ = lean_unbox(v___y_1557_);
lean_dec(v___y_1557_);
lean_ctor_set_uint8(v___x_1597_, sizeof(void*)*3 + 28, v___x_1608_);
v___x_1609_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1));
v___x_1610_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3);
v___x_1611_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1612_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1612_, 0, v___x_1610_);
lean_ctor_set(v___x_1612_, 1, v___x_1611_);
lean_ctor_set_uint8(v___x_1612_, sizeof(void*)*2, v_hasTrace_1134_);
v___x_1613_ = l_Lean_Options_empty;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkContext___redArg(v___x_1597_, v___x_1609_, v___x_1612_, v___x_1613_, v_a_1120_, v_a_1122_, v_a_1123_);
v___y_1614_ = _res.v0;
v___y_1615_ = _res.v1;
}
if (v___y_1615_ == 0)
{
lean_object* v___x_1616_; lean_object* v___y_1617_; uint8_t v___y_1618_; 
v___x_1616_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_simpTargetStar(v_mvarId_1119_, v___y_1614_, v___x_1609_, v___x_1596_, v___x_1616_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1617_ = _res.v0;
v___y_1618_ = _res.v1;
}
if (v___y_1618_ == 0)
{
lean_object* v_fst_1619_; lean_object* v___x_1621_; uint8_t v_isShared_1622_; uint8_t v_isSharedCheck_1688_; 
v_fst_1619_ = lean_ctor_get(v___y_1617_, 0);
v_isSharedCheck_1688_ = !lean_is_exclusive(v___y_1617_);
if (v_isSharedCheck_1688_ == 0)
{
lean_object* v_unused_1689_; 
v_unused_1689_ = lean_ctor_get(v___y_1617_, 1);
lean_dec(v_unused_1689_);
v___x_1621_ = v___y_1617_;
v_isShared_1622_ = v_isSharedCheck_1688_;
goto v_resetjp_1620_;
}
else
{
lean_inc(v_fst_1619_);
lean_dec(v___y_1617_);
v___x_1621_ = lean_box(0);
v_isShared_1622_ = v_isSharedCheck_1688_;
goto v_resetjp_1620_;
}
v_resetjp_1620_:
{
if (!lean_is_scalar(v_fst_1619_))
{
lean_del_object(v___x_1621_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_mvarId_1679_; 
v_mvarId_1679_ = lean_ctor_get(v_fst_1619_, 0);
lean_inc(v_mvarId_1679_);
lean_dec_ref_known(v_fst_1619_, 1);
v_mvarId_1119_ = v_mvarId_1679_;
goto _start;
}
else
{
lean_object* v_mvarId_1682_; lean_object* v___x_1683_; lean_object* v___y_1684_; uint8_t v___y_1685_; 
v_mvarId_1682_ = lean_ctor_get(v_fst_1619_, 0);
lean_inc(v_mvarId_1682_);
lean_dec_ref_known(v_fst_1619_, 1);
v___x_1683_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1683_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
if (v___y_1685_ == 0)
{
lean_dec(v___y_1684_);
v_mvarId_1119_ = v_mvarId_1682_;
goto _start;
}
else
{
lean_dec(v_mvarId_1682_);
lean_dec(v_declName_1118_);
struct lean_results_1 _res = {v___y_1684_, v___y_1685_};
return _res;
}
}
}
else
switch(lean_unbox(v_fst_1619_))
{
case 0:
{
lean_del_object(v___x_1621_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1623_; uint8_t v_tag_1624_; 
v___x_1623_ = lean_box(0);
v_tag_1624_ = 0;
struct lean_results_1 _res = {v___x_1623_, v_tag_1624_};
return _res;
}
else
{
lean_object* v___x_1625_; 
v___x_1625_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29);
return l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1625_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
}
}
case 1:
{
lean_object* v___y_1628_; uint8_t v___y_1629_; 
lean_inc(v_declName_1118_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_1119_, v_declName_1118_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1628_ = _res.v0;
v___y_1629_ = _res.v1;
}
if (v___y_1629_ == 0)
{
if (lean_obj_tag(v___y_1628_) == 1)
{
lean_del_object(v___x_1621_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1630_; 
v_val_1630_ = lean_ctor_get(v___y_1628_, 0);
lean_inc(v_val_1630_);
lean_dec_ref_known(v___y_1628_, 1);
v_mvarId_1119_ = v_val_1630_;
goto _start;
}
else
{
lean_object* v_val_1633_; lean_object* v___x_1634_; lean_object* v___y_1635_; uint8_t v___y_1636_; 
v_val_1633_ = lean_ctor_get(v___y_1628_, 0);
lean_inc(v_val_1633_);
lean_dec_ref_known(v___y_1628_, 1);
v___x_1634_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1634_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1635_ = _res.v0;
v___y_1636_ = _res.v1;
}
if (v___y_1636_ == 0)
{
lean_dec(v___y_1635_);
v_mvarId_1119_ = v_val_1633_;
goto _start;
}
else
{
lean_dec(v_val_1633_);
lean_dec(v_declName_1118_);
struct lean_results_1 _res = {v___y_1635_, v___y_1636_};
return _res;
}
}
}
else
{
lean_object* v___y_1639_; uint8_t v___y_1640_; 
lean_dec(v___y_1628_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1639_ = _res.v0;
v___y_1640_ = _res.v1;
}
if (v___y_1640_ == 0)
{
if (lean_obj_tag(v___y_1639_) == 1)
{
lean_object* v_val_1641_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; 
lean_del_object(v___x_1621_);
lean_dec(v_mvarId_1119_);
v_val_1641_ = lean_ctor_get(v___y_1639_, 0);
lean_inc(v_val_1641_);
lean_dec_ref_known(v___y_1639_, 1);
if (v___x_1240_ == 0)
{
v___y_1643_ = v_a_1120_;
v___y_1644_ = v_a_1121_;
v___y_1645_ = v_a_1122_;
v___y_1646_ = v_a_1123_;
goto v___jp_1642_;
}
else
{
lean_object* v___x_1655_; lean_object* v___y_1656_; uint8_t v___y_1657_; 
v___x_1655_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1655_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1656_ = _res.v0;
v___y_1657_ = _res.v1;
}
if (v___y_1657_ == 0)
{
lean_dec(v___y_1656_);
v___y_1643_ = v_a_1120_;
v___y_1644_ = v_a_1121_;
v___y_1645_ = v_a_1122_;
v___y_1646_ = v_a_1123_;
goto v___jp_1642_;
}
else
{
lean_dec(v_val_1641_);
lean_dec(v_declName_1118_);
struct lean_results_1 _res = {v___y_1656_, v___y_1657_};
return _res;
}
}
v___jp_1642_:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; uint8_t v___x_1649_; 
v___x_1647_ = lean_array_get_size(v_val_1641_);
v___x_1648_ = lean_box(0);
v___x_1649_ = lean_nat_dec_lt(v___x_1135_, v___x_1647_);
if (v___x_1649_ == 0)
{
uint8_t v_tag_1650_; 
lean_dec(v_val_1641_);
lean_dec(v_declName_1118_);
v_tag_1650_ = 0;
struct lean_results_1 _res = {v___x_1648_, v_tag_1650_};
return _res;
}
else
{
size_t v___x_1651_; size_t v___x_1652_; lean_object* v___y_1653_; uint8_t v___y_1654_; 
v___x_1651_ = ((size_t)0ULL);
v___x_1652_ = lean_usize_of_nat(v___x_1647_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(v_declName_1118_, v_val_1641_, v___x_1651_, v___x_1652_, v___x_1648_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_);
v___y_1653_ = _res.v0;
v___y_1654_ = _res.v1;
}
lean_dec(v_val_1641_);
struct lean_results_1 _res = {v___y_1653_, v___y_1654_};
return _res;
}
}
}
else
{
lean_object* v___y_1658_; uint8_t v___y_1659_; 
lean_dec(v___y_1639_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_splitTarget_x3f(v_mvarId_1119_, v_hasTrace_1134_, v_hasTrace_1134_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1658_ = _res.v0;
v___y_1659_ = _res.v1;
}
if (v___y_1659_ == 0)
{
if (lean_obj_tag(v___y_1658_) == 1)
{
lean_del_object(v___x_1621_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1660_; 
v_val_1660_ = lean_ctor_get(v___y_1658_, 0);
lean_inc(v_val_1660_);
lean_dec_ref_known(v___y_1658_, 1);
return l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1118_, v_val_1660_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
}
else
{
lean_object* v_val_1663_; lean_object* v___x_1664_; lean_object* v___y_1665_; uint8_t v___y_1666_; 
v_val_1663_ = lean_ctor_get(v___y_1658_, 0);
lean_inc(v_val_1663_);
lean_dec_ref_known(v___y_1658_, 1);
v___x_1664_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1664_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
if (v___y_1666_ == 0)
{
lean_dec(v___y_1665_);
return l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1118_, v_val_1663_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
}
else
{
lean_dec(v_val_1663_);
lean_dec(v_declName_1118_);
struct lean_results_1 _res = {v___y_1665_, v___y_1666_};
return _res;
}
}
}
else
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1672_; 
lean_dec(v___y_1658_);
lean_dec(v_declName_1118_);
v___x_1669_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13);
v___x_1670_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1670_, 0, v_mvarId_1119_);
if (v_isShared_1622_ == 0)
{
lean_ctor_set_tag(v___x_1621_, 8);
lean_ctor_set(v___x_1621_, 1, v___x_1670_);
lean_ctor_set(v___x_1621_, 0, v___x_1669_);
v___x_1672_ = v___x_1621_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___x_1669_);
lean_ctor_set(v_reuseFailAlloc_1675_, 1, v___x_1670_);
v___x_1672_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1672_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
}
}
}
else
{
uint8_t v_tag_1676_; 
lean_del_object(v___x_1621_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1676_ = 1;
struct lean_results_1 _res = {v___y_1658_, v_tag_1676_};
return _res;
}
}
}
else
{
uint8_t v_tag_1677_; 
lean_del_object(v___x_1621_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1677_ = 1;
struct lean_results_1 _res = {v___y_1639_, v_tag_1677_};
return _res;
}
}
}
else
{
uint8_t v_tag_1678_; 
lean_del_object(v___x_1621_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1678_ = 1;
struct lean_results_1 _res = {v___y_1628_, v_tag_1678_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
uint8_t v_tag_1690_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1690_ = 1;
struct lean_results_1 _res = {v___y_1617_, v_tag_1690_};
return _res;
}
}
else
{
uint8_t v_tag_1691_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1691_ = 1;
struct lean_results_1 _res = {v___y_1614_, v_tag_1691_};
return _res;
}
}
}
else
{
uint8_t v_tag_1692_; 
lean_dec(v___y_1557_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1692_ = 1;
struct lean_results_1 _res = {v___y_1582_, v_tag_1692_};
return _res;
}
}
}
else
{
uint8_t v_tag_1693_; 
lean_dec(v___y_1557_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1693_ = 1;
struct lean_results_1 _res = {v___y_1571_, v_tag_1693_};
return _res;
}
}
}
else
{
uint8_t v_tag_1694_; 
lean_dec(v___y_1557_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1694_ = 1;
struct lean_results_1 _res = {v___y_1560_, v_tag_1694_};
return _res;
}
}
else
{
lean_dec(v___y_1557_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
goto v___jp_1128_;
}
else
{
lean_object* v___x_1695_; lean_object* v___y_1696_; uint8_t v___y_1697_; 
v___x_1695_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1695_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1696_ = _res.v0;
v___y_1697_ = _res.v1;
}
if (v___y_1697_ == 0)
{
lean_dec(v___y_1696_);
goto v___jp_1128_;
}
else
{
struct lean_results_1 _res = {v___y_1696_, v___y_1697_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1698_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1698_ = 1;
struct lean_results_1 _res = {v___y_1557_, v_tag_1698_};
return _res;
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
goto v___jp_1125_;
}
else
{
lean_object* v___x_1699_; lean_object* v___y_1700_; uint8_t v___y_1701_; 
v___x_1699_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1699_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1700_ = _res.v0;
v___y_1701_ = _res.v1;
}
if (v___y_1701_ == 0)
{
lean_dec(v___y_1700_);
goto v___jp_1125_;
}
else
{
struct lean_results_1 _res = {v___y_1700_, v___y_1701_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1702_; 
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1702_ = 1;
struct lean_results_1 _res = {v___y_1554_, v_tag_1702_};
return _res;
}
}
else
{
goto v___jp_1302_;
}
}
else
{
goto v___jp_1302_;
}
v___jp_1241_:
{
lean_object* v___x_1245_; double v___x_1246_; double v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; 
v___x_1245_ = lean_io_get_num_heartbeats();
v___x_1246_ = lean_float_of_nat(v___y_1243_);
lean_dec(v___y_1243_);
v___x_1247_ = lean_float_of_nat(v___x_1245_);
lean_dec(v___x_1245_);
v___x_1248_ = lean_box_float(v___x_1246_);
v___x_1249_ = lean_box_float(v___x_1247_);
v___x_1250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1248_);
lean_ctor_set(v___x_1250_, 1, v___x_1249_);
v___x_1251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1251_, 0, v_a_1244_);
lean_ctor_set(v___x_1251_, 1, v___x_1250_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_1237_, v_hasTrace_1134_, v___x_1238_, v_options_1132_, v___x_1240_, v___y_1242_, v___f_1236_, v___x_1251_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
}
v___jp_1254_:
{
lean_object* v___x_1258_; 
v___x_1258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1258_, 0, v_a_1257_);
v___y_1242_ = v___y_1255_;
v___y_1243_ = v___y_1256_;
v_a_1244_ = v___x_1258_;
goto v___jp_1241_;
}
v___jp_1259_:
{
lean_object* v___x_1263_; 
v___x_1263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1263_, 0, v_a_1262_);
v___y_1242_ = v___y_1260_;
v___y_1243_ = v___y_1261_;
v_a_1244_ = v___x_1263_;
goto v___jp_1241_;
}
v___jp_1264_:
{
if (lean_ptr_tag(v___y_1267_) == 0)
{
lean_object* v_a_1268_; 
v_a_1268_ = lean_ctor_get(v___y_1267_, 0);
lean_inc(v_a_1268_);
lean_dec_ref_known(v___y_1267_, 1);
v___y_1260_ = v___y_1265_;
v___y_1261_ = v___y_1266_;
v_a_1262_ = v_a_1268_;
goto v___jp_1259_;
}
else
{
lean_object* v_a_1269_; 
v_a_1269_ = lean_ctor_get(v___y_1267_, 0);
lean_inc(v_a_1269_);
lean_dec_ref_known(v___y_1267_, 1);
v___y_1255_ = v___y_1265_;
v___y_1256_ = v___y_1266_;
v_a_1257_ = v_a_1269_;
goto v___jp_1254_;
}
}
v___jp_1270_:
{
lean_object* v___x_1274_; double v___x_1275_; double v___x_1276_; double v___x_1277_; double v___x_1278_; double v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1274_ = lean_io_mono_nanos_now();
v___x_1275_ = lean_float_of_nat(v___y_1272_);
lean_dec(v___y_1272_);
v___x_1276_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1277_ = lean_float_div(v___x_1275_, v___x_1276_);
v___x_1278_ = lean_float_of_nat(v___x_1274_);
lean_dec(v___x_1274_);
v___x_1279_ = lean_float_div(v___x_1278_, v___x_1276_);
v___x_1280_ = lean_box_float(v___x_1277_);
v___x_1281_ = lean_box_float(v___x_1279_);
v___x_1282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1280_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
v___x_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1283_, 0, v_a_1273_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_1237_, v_hasTrace_1134_, v___x_1238_, v_options_1132_, v___x_1240_, v___y_1271_, v___f_1236_, v___x_1283_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
}
v___jp_1286_:
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1290_, 0, v_a_1289_);
v___y_1271_ = v___y_1287_;
v___y_1272_ = v___y_1288_;
v_a_1273_ = v___x_1290_;
goto v___jp_1270_;
}
v___jp_1291_:
{
lean_object* v___x_1295_; 
v___x_1295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1295_, 0, v_a_1294_);
v___y_1271_ = v___y_1292_;
v___y_1272_ = v___y_1293_;
v_a_1273_ = v___x_1295_;
goto v___jp_1270_;
}
v___jp_1296_:
{
if (lean_ptr_tag(v___y_1299_) == 0)
{
lean_object* v_a_1300_; 
v_a_1300_ = lean_ctor_get(v___y_1299_, 0);
lean_inc(v_a_1300_);
lean_dec_ref_known(v___y_1299_, 1);
v___y_1287_ = v___y_1297_;
v___y_1288_ = v___y_1298_;
v_a_1289_ = v_a_1300_;
goto v___jp_1286_;
}
else
{
lean_object* v_a_1301_; 
v_a_1301_ = lean_ctor_get(v___y_1299_, 0);
lean_inc(v_a_1301_);
lean_dec_ref_known(v___y_1299_, 1);
v___y_1292_ = v___y_1297_;
v___y_1293_ = v___y_1298_;
v_a_1294_ = v_a_1301_;
goto v___jp_1291_;
}
}
v___jp_1302_:
{
lean_object* v___y_1303_; uint8_t v___y_1304_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v_a_1123_);
v___y_1303_ = _res.v0;
v___y_1304_ = _res.v1;
}
if (v___y_1304_ == 0)
{
lean_object* v___x_1305_; uint8_t v___x_1306_; 
v___x_1305_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1306_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_1132_, v___x_1305_);
if (v___x_1306_ == 0)
{
lean_object* v___x_1307_; lean_object* v___y_1308_; uint8_t v___y_1309_; 
v___x_1307_ = lean_io_mono_nanos_now();
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryURefl(v_mvarId_1119_, v___x_1136_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1308_ = _res.v0;
v___y_1309_ = _res.v1;
}
if (v___y_1309_ == 0)
{
uint8_t v___x_1310_; 
v___x_1310_ = lean_unbox(v___y_1308_);
lean_dec(v___y_1308_);
if (v___x_1310_ == 0)
{
lean_object* v___y_1311_; uint8_t v___y_1312_; 
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1311_ = _res.v0;
v___y_1312_ = _res.v1;
}
if (v___y_1312_ == 0)
{
uint8_t v___x_1313_; 
v___x_1313_ = lean_unbox(v___y_1311_);
if (v___x_1313_ == 0)
{
lean_object* v___y_1314_; uint8_t v___y_1315_; 
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1314_ = _res.v0;
v___y_1315_ = _res.v1;
}
if (v___y_1315_ == 0)
{
if (lean_obj_tag(v___y_1314_) == 1)
{
lean_dec(v___y_1311_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1316_; lean_object* v___x_1317_; 
v_val_1316_ = lean_ctor_get(v___y_1314_, 0);
lean_inc(v_val_1316_);
lean_dec_ref_known(v___y_1314_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1316_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1317_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1317_;
goto v___jp_1296_;
}
else
{
lean_object* v_val_1318_; lean_object* v___x_1319_; lean_object* v___y_1320_; uint8_t v___y_1321_; 
v_val_1318_ = lean_ctor_get(v___y_1314_, 0);
lean_inc(v_val_1318_);
lean_dec_ref_known(v___y_1314_, 1);
v___x_1319_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1319_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1320_ = _res.v0;
v___y_1321_ = _res.v1;
}
if (v___y_1321_ == 0)
{
lean_object* v___x_1322_; 
lean_dec(v___y_1320_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1318_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1322_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1322_;
goto v___jp_1296_;
}
else
{
lean_dec(v_val_1318_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1320_;
goto v___jp_1291_;
}
}
}
else
{
lean_object* v___y_1323_; uint8_t v___y_1324_; 
lean_dec(v___y_1314_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1323_ = _res.v0;
v___y_1324_ = _res.v1;
}
if (v___y_1324_ == 0)
{
if (lean_obj_tag(v___y_1323_) == 1)
{
lean_dec(v___y_1311_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1325_; lean_object* v___x_1326_; 
v_val_1325_ = lean_ctor_get(v___y_1323_, 0);
lean_inc(v_val_1325_);
lean_dec_ref_known(v___y_1323_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1325_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1326_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1326_;
goto v___jp_1296_;
}
else
{
lean_object* v_val_1327_; lean_object* v___x_1328_; lean_object* v___y_1329_; uint8_t v___y_1330_; 
v_val_1327_ = lean_ctor_get(v___y_1323_, 0);
lean_inc(v_val_1327_);
lean_dec_ref_known(v___y_1323_, 1);
v___x_1328_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1328_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1329_ = _res.v0;
v___y_1330_ = _res.v1;
}
if (v___y_1330_ == 0)
{
lean_object* v___x_1331_; 
lean_dec(v___y_1329_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1327_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1331_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1331_;
goto v___jp_1296_;
}
else
{
lean_dec(v_val_1327_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1329_;
goto v___jp_1291_;
}
}
}
else
{
lean_object* v___y_1332_; uint8_t v___y_1333_; 
lean_dec(v___y_1323_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_1119_, v_hasTrace_1134_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1332_ = _res.v0;
v___y_1333_ = _res.v1;
}
if (v___y_1333_ == 0)
{
if (lean_obj_tag(v___y_1332_) == 1)
{
lean_dec(v___y_1311_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1334_; lean_object* v___x_1335_; 
v_val_1334_ = lean_ctor_get(v___y_1332_, 0);
lean_inc(v_val_1334_);
lean_dec_ref_known(v___y_1332_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1334_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1335_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1335_;
goto v___jp_1296_;
}
else
{
lean_object* v_val_1336_; lean_object* v___x_1337_; lean_object* v___y_1338_; uint8_t v___y_1339_; 
v_val_1336_ = lean_ctor_get(v___y_1332_, 0);
lean_inc(v_val_1336_);
lean_dec_ref_known(v___y_1332_, 1);
v___x_1337_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1337_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1338_ = _res.v0;
v___y_1339_ = _res.v1;
}
if (v___y_1339_ == 0)
{
lean_object* v___x_1340_; 
lean_dec(v___y_1338_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1336_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1340_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1340_;
goto v___jp_1296_;
}
else
{
lean_dec(v_val_1336_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1338_;
goto v___jp_1291_;
}
}
}
else
{
lean_object* v___x_1341_; lean_object* v___x_1342_; uint8_t v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; uint8_t v___x_1346_; uint8_t v___x_1347_; uint8_t v___x_1348_; uint8_t v___x_1349_; uint8_t v___x_1350_; uint8_t v___x_1351_; uint8_t v___x_1352_; uint8_t v___x_1353_; uint8_t v___x_1354_; uint8_t v___x_1355_; uint8_t v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___y_1362_; uint8_t v___y_1363_; 
lean_dec(v___y_1332_);
v___x_1341_ = lean_unsigned_to_nat(100000u);
v___x_1342_ = lean_unsigned_to_nat(2u);
v___x_1343_ = 0;
v___x_1344_ = lean_box(0);
v___x_1345_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1345_, 0, v___x_1341_);
lean_ctor_set(v___x_1345_, 1, v___x_1342_);
lean_ctor_set(v___x_1345_, 2, v___x_1344_);
v___x_1346_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3, v___x_1346_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 1, v_hasTrace_1134_);
v___x_1347_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 2, v___x_1347_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 3, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 4, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 5, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 6, v___x_1343_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 7, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 8, v_hasTrace_1134_);
v___x_1348_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 9, v___x_1348_);
v___x_1349_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 10, v___x_1349_);
v___x_1350_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 11, v___x_1350_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 12, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 13, v_hasTrace_1134_);
v___x_1351_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 14, v___x_1351_);
v___x_1352_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 15, v___x_1352_);
v___x_1353_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 16, v___x_1353_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 17, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 18, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 19, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 20, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 21, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 22, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 23, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 24, v_hasTrace_1134_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 25, v_hasTrace_1134_);
v___x_1354_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 26, v___x_1354_);
v___x_1355_ = lean_unbox(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 27, v___x_1355_);
v___x_1356_ = lean_unbox(v___y_1311_);
lean_dec(v___y_1311_);
lean_ctor_set_uint8(v___x_1345_, sizeof(void*)*3 + 28, v___x_1356_);
v___x_1357_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1));
v___x_1358_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3);
v___x_1359_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1360_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1360_, 0, v___x_1358_);
lean_ctor_set(v___x_1360_, 1, v___x_1359_);
lean_ctor_set_uint8(v___x_1360_, sizeof(void*)*2, v_hasTrace_1134_);
v___x_1361_ = l_Lean_Options_empty;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkContext___redArg(v___x_1345_, v___x_1357_, v___x_1360_, v___x_1361_, v_a_1120_, v_a_1122_, v_a_1123_);
v___y_1362_ = _res.v0;
v___y_1363_ = _res.v1;
}
if (v___y_1363_ == 0)
{
lean_object* v___x_1364_; lean_object* v___y_1365_; uint8_t v___y_1366_; 
v___x_1364_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_simpTargetStar(v_mvarId_1119_, v___y_1362_, v___x_1357_, v___x_1344_, v___x_1364_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
lean_object* v_fst_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1415_; 
v_fst_1367_ = lean_ctor_get(v___y_1365_, 0);
v_isSharedCheck_1415_ = !lean_is_exclusive(v___y_1365_);
if (v_isSharedCheck_1415_ == 0)
{
lean_object* v_unused_1416_; 
v_unused_1416_ = lean_ctor_get(v___y_1365_, 1);
lean_dec(v_unused_1416_);
v___x_1369_ = v___y_1365_;
v_isShared_1370_ = v_isSharedCheck_1415_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_fst_1367_);
lean_dec(v___y_1365_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1415_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
if (!lean_is_scalar(v_fst_1367_))
{
lean_del_object(v___x_1369_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_mvarId_1408_; lean_object* v___x_1409_; 
v_mvarId_1408_ = lean_ctor_get(v_fst_1367_, 0);
lean_inc(v_mvarId_1408_);
lean_dec_ref_known(v_fst_1367_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_mvarId_1408_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1409_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1409_;
goto v___jp_1296_;
}
else
{
lean_object* v_mvarId_1410_; lean_object* v___x_1411_; lean_object* v___y_1412_; uint8_t v___y_1413_; 
v_mvarId_1410_ = lean_ctor_get(v_fst_1367_, 0);
lean_inc(v_mvarId_1410_);
lean_dec_ref_known(v_fst_1367_, 1);
v___x_1411_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1411_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
if (v___y_1413_ == 0)
{
lean_object* v___x_1414_; 
lean_dec(v___y_1412_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_mvarId_1410_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1414_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1414_;
goto v___jp_1296_;
}
else
{
lean_dec(v_mvarId_1410_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1412_;
goto v___jp_1291_;
}
}
}
else
switch(lean_unbox(v_fst_1367_))
{
case 0:
{
lean_del_object(v___x_1369_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1371_; 
v___x_1371_ = lean_box(0);
v___y_1287_ = v___y_1303_;
v___y_1288_ = v___x_1307_;
v_a_1289_ = v___x_1371_;
goto v___jp_1286_;
}
else
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1372_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1373_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1373_;
goto v___jp_1296_;
}
}
case 1:
{
lean_object* v___y_1374_; uint8_t v___y_1375_; 
lean_inc(v_declName_1118_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_1119_, v_declName_1118_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
if (v___y_1375_ == 0)
{
if (lean_obj_tag(v___y_1374_) == 1)
{
lean_del_object(v___x_1369_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1376_; lean_object* v___x_1377_; 
v_val_1376_ = lean_ctor_get(v___y_1374_, 0);
lean_inc(v_val_1376_);
lean_dec_ref_known(v___y_1374_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1376_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1377_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1377_;
goto v___jp_1296_;
}
else
{
lean_object* v_val_1378_; lean_object* v___x_1379_; lean_object* v___y_1380_; uint8_t v___y_1381_; 
v_val_1378_ = lean_ctor_get(v___y_1374_, 0);
lean_inc(v_val_1378_);
lean_dec_ref_known(v___y_1374_, 1);
v___x_1379_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1379_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1380_ = _res.v0;
v___y_1381_ = _res.v1;
}
if (v___y_1381_ == 0)
{
lean_object* v___x_1382_; 
lean_dec(v___y_1380_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1378_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1382_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1382_;
goto v___jp_1296_;
}
else
{
lean_dec(v_val_1378_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1380_;
goto v___jp_1291_;
}
}
}
else
{
lean_object* v___y_1383_; uint8_t v___y_1384_; 
lean_dec(v___y_1374_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1383_ = _res.v0;
v___y_1384_ = _res.v1;
}
if (v___y_1384_ == 0)
{
if (lean_obj_tag(v___y_1383_) == 1)
{
lean_del_object(v___x_1369_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v_val_1385_ = lean_ctor_get(v___y_1383_, 0);
lean_inc(v_val_1385_);
lean_dec_ref_known(v___y_1383_, 1);
v___x_1386_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1385_, v___x_1135_, v_declName_1118_, v___x_1386_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1387_, 0, _res.v0);
}
lean_dec(v_val_1385_);
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1387_;
goto v___jp_1296_;
}
else
{
lean_object* v_val_1388_; lean_object* v___x_1389_; lean_object* v___y_1390_; uint8_t v___y_1391_; 
v_val_1388_ = lean_ctor_get(v___y_1383_, 0);
lean_inc(v_val_1388_);
lean_dec_ref_known(v___y_1383_, 1);
v___x_1389_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1389_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
if (v___y_1391_ == 0)
{
lean_object* v___x_1392_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1388_, v___x_1135_, v_declName_1118_, v___y_1390_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1392_, 0, _res.v0);
}
lean_dec(v_val_1388_);
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1392_;
goto v___jp_1296_;
}
else
{
lean_dec(v_val_1388_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1390_;
goto v___jp_1291_;
}
}
}
else
{
lean_object* v___y_1393_; uint8_t v___y_1394_; 
lean_dec(v___y_1383_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_splitTarget_x3f(v_mvarId_1119_, v_hasTrace_1134_, v_hasTrace_1134_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1393_ = _res.v0;
v___y_1394_ = _res.v1;
}
if (v___y_1394_ == 0)
{
if (lean_obj_tag(v___y_1393_) == 1)
{
lean_del_object(v___x_1369_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1395_; lean_object* v___x_1396_; 
v_val_1395_ = lean_ctor_get(v___y_1393_, 0);
lean_inc(v_val_1395_);
lean_dec_ref_known(v___y_1393_, 1);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1118_, v_val_1395_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1396_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1396_;
goto v___jp_1296_;
}
else
{
lean_object* v_val_1397_; lean_object* v___x_1398_; lean_object* v___y_1399_; uint8_t v___y_1400_; 
v_val_1397_ = lean_ctor_get(v___y_1393_, 0);
lean_inc(v_val_1397_);
lean_dec_ref_known(v___y_1393_, 1);
v___x_1398_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1398_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1399_ = _res.v0;
v___y_1400_ = _res.v1;
}
if (v___y_1400_ == 0)
{
lean_object* v___x_1401_; 
lean_dec(v___y_1399_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1118_, v_val_1397_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1401_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1401_;
goto v___jp_1296_;
}
else
{
lean_dec(v_val_1397_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1399_;
goto v___jp_1291_;
}
}
}
else
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1405_; 
lean_dec(v___y_1393_);
lean_dec(v_declName_1118_);
v___x_1402_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13);
v___x_1403_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1403_, 0, v_mvarId_1119_);
if (v_isShared_1370_ == 0)
{
lean_ctor_set_tag(v___x_1369_, 8);
lean_ctor_set(v___x_1369_, 1, v___x_1403_);
lean_ctor_set(v___x_1369_, 0, v___x_1402_);
v___x_1405_ = v___x_1369_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v___x_1402_);
lean_ctor_set(v_reuseFailAlloc_1407_, 1, v___x_1403_);
v___x_1405_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
lean_object* v___x_1406_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1405_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1406_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1406_;
goto v___jp_1296_;
}
}
}
else
{
lean_del_object(v___x_1369_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1393_;
goto v___jp_1291_;
}
}
}
else
{
lean_del_object(v___x_1369_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1383_;
goto v___jp_1291_;
}
}
}
else
{
lean_del_object(v___x_1369_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1374_;
goto v___jp_1291_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1365_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1362_;
goto v___jp_1291_;
}
}
}
else
{
lean_dec(v___y_1311_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1332_;
goto v___jp_1291_;
}
}
}
else
{
lean_dec(v___y_1311_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1323_;
goto v___jp_1291_;
}
}
}
else
{
lean_dec(v___y_1311_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1314_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1311_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1417_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___x_1417_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1418_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1418_;
goto v___jp_1296_;
}
else
{
lean_object* v___x_1419_; lean_object* v___y_1420_; uint8_t v___y_1421_; 
v___x_1419_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1419_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
if (v___y_1421_ == 0)
{
lean_object* v___x_1422_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___y_1420_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1422_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1422_;
goto v___jp_1296_;
}
else
{
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1420_;
goto v___jp_1291_;
}
}
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1311_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1423_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___x_1423_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1424_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1424_;
goto v___jp_1296_;
}
else
{
lean_object* v___x_1425_; lean_object* v___y_1426_; uint8_t v___y_1427_; 
v___x_1425_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1425_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1426_ = _res.v0;
v___y_1427_ = _res.v1;
}
if (v___y_1427_ == 0)
{
lean_object* v___x_1428_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___y_1426_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1428_, 0, _res.v0);
}
v___y_1297_ = v___y_1303_;
v___y_1298_ = v___x_1307_;
v___y_1299_ = v___x_1428_;
goto v___jp_1296_;
}
else
{
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1426_;
goto v___jp_1291_;
}
}
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1292_ = v___y_1303_;
v___y_1293_ = v___x_1307_;
v_a_1294_ = v___y_1308_;
goto v___jp_1291_;
}
}
else
{
lean_object* v___x_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; 
v___x_1429_ = lean_io_get_num_heartbeats();
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryURefl(v_mvarId_1119_, v___x_1136_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
uint8_t v___x_1432_; 
v___x_1432_ = lean_unbox(v___y_1430_);
lean_dec(v___y_1430_);
if (v___x_1432_ == 0)
{
lean_object* v___y_1433_; uint8_t v___y_1434_; 
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1433_ = _res.v0;
v___y_1434_ = _res.v1;
}
if (v___y_1434_ == 0)
{
uint8_t v___x_1435_; 
v___x_1435_ = lean_unbox(v___y_1433_);
if (v___x_1435_ == 0)
{
lean_object* v___y_1436_; uint8_t v___y_1437_; 
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1436_ = _res.v0;
v___y_1437_ = _res.v1;
}
if (v___y_1437_ == 0)
{
if (lean_obj_tag(v___y_1436_) == 1)
{
lean_dec(v___y_1433_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1438_; lean_object* v___x_1439_; 
v_val_1438_ = lean_ctor_get(v___y_1436_, 0);
lean_inc(v_val_1438_);
lean_dec_ref_known(v___y_1436_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1438_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1439_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1439_;
goto v___jp_1264_;
}
else
{
lean_object* v_val_1440_; lean_object* v___x_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; 
v_val_1440_ = lean_ctor_get(v___y_1436_, 0);
lean_inc(v_val_1440_);
lean_dec_ref_known(v___y_1436_, 1);
v___x_1441_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1441_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_object* v___x_1444_; 
lean_dec(v___y_1442_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1440_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1444_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1444_;
goto v___jp_1264_;
}
else
{
lean_dec(v_val_1440_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1442_;
goto v___jp_1254_;
}
}
}
else
{
lean_object* v___y_1445_; uint8_t v___y_1446_; 
lean_dec(v___y_1436_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1445_ = _res.v0;
v___y_1446_ = _res.v1;
}
if (v___y_1446_ == 0)
{
if (lean_obj_tag(v___y_1445_) == 1)
{
lean_dec(v___y_1433_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1447_; lean_object* v___x_1448_; 
v_val_1447_ = lean_ctor_get(v___y_1445_, 0);
lean_inc(v_val_1447_);
lean_dec_ref_known(v___y_1445_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1447_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1448_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1448_;
goto v___jp_1264_;
}
else
{
lean_object* v_val_1449_; lean_object* v___x_1450_; lean_object* v___y_1451_; uint8_t v___y_1452_; 
v_val_1449_ = lean_ctor_get(v___y_1445_, 0);
lean_inc(v_val_1449_);
lean_dec_ref_known(v___y_1445_, 1);
v___x_1450_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1450_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1451_ = _res.v0;
v___y_1452_ = _res.v1;
}
if (v___y_1452_ == 0)
{
lean_object* v___x_1453_; 
lean_dec(v___y_1451_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1449_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1453_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1453_;
goto v___jp_1264_;
}
else
{
lean_dec(v_val_1449_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1451_;
goto v___jp_1254_;
}
}
}
else
{
lean_object* v___y_1454_; uint8_t v___y_1455_; 
lean_dec(v___y_1445_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_1119_, v___x_1306_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
if (lean_obj_tag(v___y_1454_) == 1)
{
lean_dec(v___y_1433_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1456_; lean_object* v___x_1457_; 
v_val_1456_ = lean_ctor_get(v___y_1454_, 0);
lean_inc(v_val_1456_);
lean_dec_ref_known(v___y_1454_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1456_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1457_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1457_;
goto v___jp_1264_;
}
else
{
lean_object* v_val_1458_; lean_object* v___x_1459_; lean_object* v___y_1460_; uint8_t v___y_1461_; 
v_val_1458_ = lean_ctor_get(v___y_1454_, 0);
lean_inc(v_val_1458_);
lean_dec_ref_known(v___y_1454_, 1);
v___x_1459_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1459_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1460_ = _res.v0;
v___y_1461_ = _res.v1;
}
if (v___y_1461_ == 0)
{
lean_object* v___x_1462_; 
lean_dec(v___y_1460_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1458_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1462_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1462_;
goto v___jp_1264_;
}
else
{
lean_dec(v_val_1458_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1460_;
goto v___jp_1254_;
}
}
}
else
{
lean_object* v___x_1463_; lean_object* v___x_1464_; uint8_t v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v___x_1468_; uint8_t v___x_1469_; uint8_t v___x_1470_; uint8_t v___x_1471_; uint8_t v___x_1472_; uint8_t v___x_1473_; uint8_t v___x_1474_; uint8_t v___x_1475_; uint8_t v___x_1476_; uint8_t v___x_1477_; uint8_t v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___y_1484_; uint8_t v___y_1485_; 
lean_dec(v___y_1454_);
v___x_1463_ = lean_unsigned_to_nat(100000u);
v___x_1464_ = lean_unsigned_to_nat(2u);
v___x_1465_ = 0;
v___x_1466_ = lean_box(0);
v___x_1467_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1467_, 0, v___x_1463_);
lean_ctor_set(v___x_1467_, 1, v___x_1464_);
lean_ctor_set(v___x_1467_, 2, v___x_1466_);
v___x_1468_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3, v___x_1468_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 1, v___x_1306_);
v___x_1469_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 2, v___x_1469_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 3, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 4, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 5, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 6, v___x_1465_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 7, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 8, v___x_1306_);
v___x_1470_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 9, v___x_1470_);
v___x_1471_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 10, v___x_1471_);
v___x_1472_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 11, v___x_1472_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 12, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 13, v___x_1306_);
v___x_1473_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 14, v___x_1473_);
v___x_1474_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 15, v___x_1474_);
v___x_1475_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 16, v___x_1475_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 17, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 18, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 19, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 20, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 21, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 22, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 23, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 24, v___x_1306_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 25, v___x_1306_);
v___x_1476_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 26, v___x_1476_);
v___x_1477_ = lean_unbox(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 27, v___x_1477_);
v___x_1478_ = lean_unbox(v___y_1433_);
lean_dec(v___y_1433_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 28, v___x_1478_);
v___x_1479_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1));
v___x_1480_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3);
v___x_1481_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1482_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1482_, 0, v___x_1480_);
lean_ctor_set(v___x_1482_, 1, v___x_1481_);
lean_ctor_set_uint8(v___x_1482_, sizeof(void*)*2, v___x_1306_);
v___x_1483_ = l_Lean_Options_empty;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkContext___redArg(v___x_1467_, v___x_1479_, v___x_1482_, v___x_1483_, v_a_1120_, v_a_1122_, v_a_1123_);
v___y_1484_ = _res.v0;
v___y_1485_ = _res.v1;
}
if (v___y_1485_ == 0)
{
lean_object* v___x_1486_; lean_object* v___y_1487_; uint8_t v___y_1488_; 
v___x_1486_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_simpTargetStar(v_mvarId_1119_, v___y_1484_, v___x_1479_, v___x_1466_, v___x_1486_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1487_ = _res.v0;
v___y_1488_ = _res.v1;
}
if (v___y_1488_ == 0)
{
lean_object* v_fst_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1537_; 
v_fst_1489_ = lean_ctor_get(v___y_1487_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v___y_1487_);
if (v_isSharedCheck_1537_ == 0)
{
lean_object* v_unused_1538_; 
v_unused_1538_ = lean_ctor_get(v___y_1487_, 1);
lean_dec(v_unused_1538_);
v___x_1491_ = v___y_1487_;
v_isShared_1492_ = v_isSharedCheck_1537_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_fst_1489_);
lean_dec(v___y_1487_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1537_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
if (!lean_is_scalar(v_fst_1489_))
{
lean_del_object(v___x_1491_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_mvarId_1530_; lean_object* v___x_1531_; 
v_mvarId_1530_ = lean_ctor_get(v_fst_1489_, 0);
lean_inc(v_mvarId_1530_);
lean_dec_ref_known(v_fst_1489_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_mvarId_1530_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1531_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1531_;
goto v___jp_1264_;
}
else
{
lean_object* v_mvarId_1532_; lean_object* v___x_1533_; lean_object* v___y_1534_; uint8_t v___y_1535_; 
v_mvarId_1532_ = lean_ctor_get(v_fst_1489_, 0);
lean_inc(v_mvarId_1532_);
lean_dec_ref_known(v_fst_1489_, 1);
v___x_1533_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1533_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
lean_object* v___x_1536_; 
lean_dec(v___y_1534_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_mvarId_1532_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1536_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1536_;
goto v___jp_1264_;
}
else
{
lean_dec(v_mvarId_1532_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1534_;
goto v___jp_1254_;
}
}
}
else
switch(lean_unbox(v_fst_1489_))
{
case 0:
{
lean_del_object(v___x_1491_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1493_; 
v___x_1493_ = lean_box(0);
v___y_1260_ = v___y_1303_;
v___y_1261_ = v___x_1429_;
v_a_1262_ = v___x_1493_;
goto v___jp_1259_;
}
else
{
lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1494_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1494_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1495_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1495_;
goto v___jp_1264_;
}
}
case 1:
{
lean_object* v___y_1496_; uint8_t v___y_1497_; 
lean_inc(v_declName_1118_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_1119_, v_declName_1118_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1496_ = _res.v0;
v___y_1497_ = _res.v1;
}
if (v___y_1497_ == 0)
{
if (lean_obj_tag(v___y_1496_) == 1)
{
lean_del_object(v___x_1491_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1498_; lean_object* v___x_1499_; 
v_val_1498_ = lean_ctor_get(v___y_1496_, 0);
lean_inc(v_val_1498_);
lean_dec_ref_known(v___y_1496_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1498_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1499_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1499_;
goto v___jp_1264_;
}
else
{
lean_object* v_val_1500_; lean_object* v___x_1501_; lean_object* v___y_1502_; uint8_t v___y_1503_; 
v_val_1500_ = lean_ctor_get(v___y_1496_, 0);
lean_inc(v_val_1500_);
lean_dec_ref_known(v___y_1496_, 1);
v___x_1501_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1501_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1502_ = _res.v0;
v___y_1503_ = _res.v1;
}
if (v___y_1503_ == 0)
{
lean_object* v___x_1504_; 
lean_dec(v___y_1502_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1118_, v_val_1500_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1504_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1504_;
goto v___jp_1264_;
}
else
{
lean_dec(v_val_1500_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1502_;
goto v___jp_1254_;
}
}
}
else
{
lean_object* v___y_1505_; uint8_t v___y_1506_; 
lean_dec(v___y_1496_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1505_ = _res.v0;
v___y_1506_ = _res.v1;
}
if (v___y_1506_ == 0)
{
if (lean_obj_tag(v___y_1505_) == 1)
{
lean_del_object(v___x_1491_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v_val_1507_ = lean_ctor_get(v___y_1505_, 0);
lean_inc(v_val_1507_);
lean_dec_ref_known(v___y_1505_, 1);
v___x_1508_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1507_, v___x_1135_, v_declName_1118_, v___x_1508_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1509_, 0, _res.v0);
}
lean_dec(v_val_1507_);
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1509_;
goto v___jp_1264_;
}
else
{
lean_object* v_val_1510_; lean_object* v___x_1511_; lean_object* v___y_1512_; uint8_t v___y_1513_; 
v_val_1510_ = lean_ctor_get(v___y_1505_, 0);
lean_inc(v_val_1510_);
lean_dec_ref_known(v___y_1505_, 1);
v___x_1511_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1511_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1512_ = _res.v0;
v___y_1513_ = _res.v1;
}
if (v___y_1513_ == 0)
{
lean_object* v___x_1514_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1510_, v___x_1135_, v_declName_1118_, v___y_1512_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1514_, 0, _res.v0);
}
lean_dec(v_val_1510_);
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1514_;
goto v___jp_1264_;
}
else
{
lean_dec(v_val_1510_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1512_;
goto v___jp_1254_;
}
}
}
else
{
lean_object* v___y_1515_; uint8_t v___y_1516_; 
lean_dec(v___y_1505_);
lean_inc(v_mvarId_1119_);
{
struct lean_results_1 _res = l_Lean_Meta_splitTarget_x3f(v_mvarId_1119_, v___x_1306_, v___x_1306_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1515_ = _res.v0;
v___y_1516_ = _res.v1;
}
if (v___y_1516_ == 0)
{
if (lean_obj_tag(v___y_1515_) == 1)
{
lean_del_object(v___x_1491_);
lean_dec(v_mvarId_1119_);
if (v___x_1240_ == 0)
{
lean_object* v_val_1517_; lean_object* v___x_1518_; 
v_val_1517_ = lean_ctor_get(v___y_1515_, 0);
lean_inc(v_val_1517_);
lean_dec_ref_known(v___y_1515_, 1);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1118_, v_val_1517_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1518_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1518_;
goto v___jp_1264_;
}
else
{
lean_object* v_val_1519_; lean_object* v___x_1520_; lean_object* v___y_1521_; uint8_t v___y_1522_; 
v_val_1519_ = lean_ctor_get(v___y_1515_, 0);
lean_inc(v_val_1519_);
lean_dec_ref_known(v___y_1515_, 1);
v___x_1520_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1520_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1521_ = _res.v0;
v___y_1522_ = _res.v1;
}
if (v___y_1522_ == 0)
{
lean_object* v___x_1523_; 
lean_dec(v___y_1521_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1118_, v_val_1519_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1523_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1523_;
goto v___jp_1264_;
}
else
{
lean_dec(v_val_1519_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1521_;
goto v___jp_1254_;
}
}
}
else
{
lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1527_; 
lean_dec(v___y_1515_);
lean_dec(v_declName_1118_);
v___x_1524_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13);
v___x_1525_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1525_, 0, v_mvarId_1119_);
if (v_isShared_1492_ == 0)
{
lean_ctor_set_tag(v___x_1491_, 8);
lean_ctor_set(v___x_1491_, 1, v___x_1525_);
lean_ctor_set(v___x_1491_, 0, v___x_1524_);
v___x_1527_ = v___x_1491_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v___x_1524_);
lean_ctor_set(v_reuseFailAlloc_1529_, 1, v___x_1525_);
v___x_1527_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
lean_object* v___x_1528_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1527_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1528_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1528_;
goto v___jp_1264_;
}
}
}
else
{
lean_del_object(v___x_1491_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1515_;
goto v___jp_1254_;
}
}
}
else
{
lean_del_object(v___x_1491_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1505_;
goto v___jp_1254_;
}
}
}
else
{
lean_del_object(v___x_1491_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1496_;
goto v___jp_1254_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1487_;
goto v___jp_1254_;
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1484_;
goto v___jp_1254_;
}
}
}
else
{
lean_dec(v___y_1433_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1454_;
goto v___jp_1254_;
}
}
}
else
{
lean_dec(v___y_1433_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1445_;
goto v___jp_1254_;
}
}
}
else
{
lean_dec(v___y_1433_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1436_;
goto v___jp_1254_;
}
}
else
{
lean_dec(v___y_1433_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1539_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___x_1539_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1540_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1540_;
goto v___jp_1264_;
}
else
{
lean_object* v___x_1541_; lean_object* v___y_1542_; uint8_t v___y_1543_; 
v___x_1541_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1541_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1542_ = _res.v0;
v___y_1543_ = _res.v1;
}
if (v___y_1543_ == 0)
{
lean_object* v___x_1544_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___y_1542_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1544_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1544_;
goto v___jp_1264_;
}
else
{
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1542_;
goto v___jp_1254_;
}
}
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1433_;
goto v___jp_1254_;
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
v___x_1545_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___x_1545_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1546_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1546_;
goto v___jp_1264_;
}
else
{
lean_object* v___x_1547_; lean_object* v___y_1548_; uint8_t v___y_1549_; 
v___x_1547_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1237_, v___x_1547_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___y_1548_ = _res.v0;
v___y_1549_ = _res.v1;
}
if (v___y_1549_ == 0)
{
lean_object* v___x_1550_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___y_1548_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v___x_1550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1550_, 0, _res.v0);
}
v___y_1265_ = v___y_1303_;
v___y_1266_ = v___x_1429_;
v___y_1267_ = v___x_1550_;
goto v___jp_1264_;
}
else
{
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1548_;
goto v___jp_1254_;
}
}
}
}
else
{
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v___y_1255_ = v___y_1303_;
v___y_1256_ = v___x_1429_;
v_a_1257_ = v___y_1430_;
goto v___jp_1254_;
}
}
}
else
{
uint8_t v_tag_1551_; 
lean_dec_ref(v___f_1236_);
lean_dec(v_mvarId_1119_);
lean_dec(v_declName_1118_);
v_tag_1551_ = 1;
struct lean_results_1 _res = {v___y_1303_, v_tag_1551_};
return _res;
}
}
}
v___jp_1125_:
{
lean_object* v___x_1126_; uint8_t v_tag_1127_; 
v___x_1126_ = lean_box(0);
v_tag_1127_ = 0;
struct lean_results_1 _res = {v___x_1126_, v_tag_1127_};
return _res;
}
v___jp_1128_:
{
lean_object* v___x_1129_; uint8_t v_tag_1130_; 
v___x_1129_ = lean_box(0);
v_tag_1130_ = 0;
struct lean_results_1 _res = {v___x_1129_, v_tag_1130_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(lean_object* v_declName_1703_, lean_object* v_as_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_){
_start:
{
if (!lean_is_scalar(v_as_1704_))
{
lean_object* v_head_1712_; lean_object* v_tail_1713_; lean_object* v___y_1714_; uint8_t v___y_1715_; 
v_head_1712_ = lean_ctor_get(v_as_1704_, 0);
lean_inc(v_head_1712_);
v_tail_1713_ = lean_ctor_get(v_as_1704_, 1);
lean_inc(v_tail_1713_);
lean_dec_ref_known(v_as_1704_, 2);
lean_inc(v_declName_1703_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1703_, v_head_1712_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
v___y_1714_ = _res.v0;
v___y_1715_ = _res.v1;
}
if (v___y_1715_ == 0)
{
lean_dec(v___y_1714_);
v_as_1704_ = v_tail_1713_;
goto _start;
}
else
{
lean_dec(v_tail_1713_);
lean_dec(v_declName_1703_);
struct lean_results_1 _res = {v___y_1714_, v___y_1715_};
return _res;
}
}
else
{
lean_object* v___x_1710_; uint8_t v_tag_1711_; 
lean_dec(v_declName_1703_);
v___x_1710_ = lean_box(0);
v_tag_1711_ = 0;
struct lean_results_1 _res = {v___x_1710_, v_tag_1711_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2___boxed(lean_object* v_declName_1718_, lean_object* v_as_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_){
_start:
{
lean_object* v_res_1725_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1718_, v_as_1719_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_);
v_res_1725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1725_, 0, _res.v0);
}
lean_dec(v___y_1723_);
lean_dec_ref(v___y_1722_);
lean_dec(v___y_1721_);
lean_dec_ref(v___y_1720_);
return v_res_1725_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5___boxed(lean_object* v_val_1726_, lean_object* v___x_1727_, lean_object* v_declName_1728_, lean_object* v_____r_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_){
_start:
{
lean_object* v_res_1735_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1726_, v___x_1727_, v_declName_1728_, v_____r_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
v_res_1735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1735_, 0, _res.v0);
}
lean_dec(v___y_1733_);
lean_dec_ref(v___y_1732_);
lean_dec(v___y_1731_);
lean_dec_ref(v___y_1730_);
lean_dec(v___x_1727_);
lean_dec_ref(v_val_1726_);
return v_res_1735_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1___boxed(lean_object* v_declName_1736_, lean_object* v_as_1737_, lean_object* v_i_1738_, lean_object* v_stop_1739_, lean_object* v_b_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_){
_start:
{
size_t v_i_boxed_1746_; size_t v_stop_boxed_1747_; lean_object* v_res_1748_; 
v_i_boxed_1746_ = lean_unbox_usize(v_i_1738_);
lean_dec(v_i_1738_);
v_stop_boxed_1747_ = lean_unbox_usize(v_stop_1739_);
lean_dec(v_stop_1739_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(v_declName_1736_, v_as_1737_, v_i_boxed_1746_, v_stop_boxed_1747_, v_b_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
v_res_1748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1748_, 0, _res.v0);
}
lean_dec(v___y_1744_);
lean_dec_ref(v___y_1743_);
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec_ref(v_as_1737_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___boxed(lean_object* v_declName_1749_, lean_object* v_mvarId_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_){
_start:
{
lean_object* v_res_1756_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1749_, v_mvarId_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_);
v_res_1756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1756_, 0, _res.v0);
}
lean_dec(v_a_1754_);
lean_dec_ref(v_a_1753_);
lean_dec(v_a_1752_);
lean_dec_ref(v_a_1751_);
return v_res_1756_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6(lean_object* v_00_u03b1_1757_, lean_object* v_x_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_x_1758_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___boxed(lean_object* v_00_u03b1_1766_, lean_object* v_x_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_){
_start:
{
lean_object* v_res_1773_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6(v_00_u03b1_1766_, v_x_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_);
v_res_1773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1773_, 0, _res.v0);
}
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec_ref(v_x_1767_);
return v_res_1773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(lean_object* v_constName_1774_, uint8_t v_skipRealize_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v___x_1778_; lean_object* v_env_1779_; uint8_t v___x_1780_; uint8_t v_tag_1781_; lean_object* v___x_1782_; 
v___x_1778_ = lean_st_ref_get(v___y_1776_);
v_env_1779_ = lean_ctor_get(v___x_1778_, 0);
lean_inc_ref(v_env_1779_);
lean_dec(v___x_1778_);
v___x_1780_ = l_Lean_Environment_contains(v_env_1779_, v_constName_1774_, v_skipRealize_1775_);
lean_dec_ref(v_env_1779_);
v_tag_1781_ = 0;
v___x_1782_ = lean_box(v___x_1780_);
struct lean_results_1 _res = {v___x_1782_, v_tag_1781_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg___boxed(lean_object* v_constName_1783_, lean_object* v_skipRealize_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_){
_start:
{
uint8_t v_skipRealize_boxed_1787_; lean_object* v_res_1788_; 
v_skipRealize_boxed_1787_ = lean_unbox(v_skipRealize_1784_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(v_constName_1783_, v_skipRealize_boxed_1787_, v___y_1785_);
v_res_1788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1788_, 0, _res.v0);
}
lean_dec(v___y_1785_);
lean_dec(v_constName_1783_);
return v_res_1788_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0(lean_object* v_constName_1789_, uint8_t v_skipRealize_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
return l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(v_constName_1789_, v_skipRealize_1790_, v___y_1794_);
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___boxed(lean_object* v_constName_1798_, lean_object* v_skipRealize_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_){
_start:
{
uint8_t v_skipRealize_boxed_1805_; lean_object* v_res_1806_; 
v_skipRealize_boxed_1805_ = lean_unbox(v_skipRealize_1799_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0(v_constName_1798_, v_skipRealize_boxed_1805_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_);
v_res_1806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1806_, 0, _res.v0);
}
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
lean_dec(v___y_1801_);
lean_dec_ref(v___y_1800_);
lean_dec(v_constName_1798_);
return v_res_1806_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0(lean_object* v_snd_1807_, lean_object* v___x_1808_, lean_object* v___x_1809_, lean_object* v_snd_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_){
_start:
{
lean_object* v___y_1816_; uint8_t v___y_1817_; 
lean_inc_ref(v_snd_1807_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v_snd_1807_, v___x_1808_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_);
v___y_1816_ = _res.v0;
v___y_1817_ = _res.v1;
}
if (v___y_1817_ == 0)
{
lean_object* v___x_1818_; 
v___x_1818_ = l_Lean_Expr_app___override(v_snd_1807_, v___x_1809_);
return l_Lean_MVarId_replaceTargetEq(v_snd_1810_, v___x_1818_, v___y_1816_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_);
}
else
{
uint8_t v_tag_1821_; 
lean_dec(v_snd_1810_);
lean_dec_ref(v___x_1809_);
lean_dec_ref(v_snd_1807_);
v_tag_1821_ = 1;
struct lean_results_1 _res = {v___y_1816_, v_tag_1821_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0___boxed(lean_object* v_snd_1822_, lean_object* v___x_1823_, lean_object* v___x_1824_, lean_object* v_snd_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_){
_start:
{
lean_object* v_res_1831_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0(v_snd_1822_, v___x_1823_, v___x_1824_, v_snd_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_);
v_res_1831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1831_, 0, _res.v0);
}
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
return v_res_1831_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__2));
v___x_1837_ = l_Lean_stringToMessageData(v___x_1836_);
return v___x_1837_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1839_; lean_object* v___x_1840_; 
v___x_1839_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__4));
v___x_1840_ = l_Lean_stringToMessageData(v___x_1839_);
return v___x_1840_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8(void){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1843_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__7));
v___x_1844_ = l_Lean_stringToMessageData(v___x_1843_);
return v___x_1844_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10(void){
_start:
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1846_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__9));
v___x_1847_ = l_Lean_stringToMessageData(v___x_1846_);
return v___x_1847_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12(void){
_start:
{
lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1849_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__11));
v___x_1850_ = l_Lean_stringToMessageData(v___x_1849_);
return v___x_1850_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14(void){
_start:
{
lean_object* v___x_1852_; lean_object* v___x_1853_; 
v___x_1852_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__13));
v___x_1853_ = l_Lean_stringToMessageData(v___x_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1(lean_object* v_mvarId_1854_, lean_object* v___x_1855_, lean_object* v_cls_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_){
_start:
{
lean_object* v___y_1862_; uint8_t v___y_1863_; 
lean_inc(v_mvarId_1854_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1854_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_);
v___y_1862_ = _res.v0;
v___y_1863_ = _res.v1;
}
if (v___y_1863_ == 0)
{
lean_object* v___y_1864_; uint8_t v___y_1865_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS(v___y_1862_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_);
v___y_1864_ = _res.v0;
v___y_1865_ = _res.v1;
}
if (v___y_1865_ == 0)
{
lean_object* v_fst_1866_; lean_object* v_snd_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1996_; 
v_fst_1866_ = lean_ctor_get(v___y_1864_, 0);
v_snd_1867_ = lean_ctor_get(v___y_1864_, 1);
v_isSharedCheck_1996_ = !lean_is_exclusive(v___y_1864_);
if (v_isSharedCheck_1996_ == 0)
{
v___x_1869_ = v___y_1864_;
v_isShared_1870_ = v_isSharedCheck_1996_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_snd_1867_);
lean_inc(v_fst_1866_);
lean_dec(v___y_1864_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1996_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___y_1872_; lean_object* v___y_1873_; lean_object* v___y_1874_; lean_object* v___y_1875_; uint8_t v___y_1876_; lean_object* v___y_1877_; lean_object* v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v___y_1903_; lean_object* v___y_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; lean_object* v___y_1907_; lean_object* v___y_1908_; lean_object* v___y_1909_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___y_1940_; lean_object* v___y_1941_; lean_object* v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1977_; uint8_t v___x_1992_; 
v___x_1934_ = l_Lean_Expr_getAppFn(v_fst_1866_);
v___x_1935_ = l_Lean_Expr_constName_x21(v___x_1934_);
v___x_1936_ = l_Lean_Expr_constLevels_x21(v___x_1934_);
lean_dec_ref(v___x_1934_);
v___x_1937_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__6));
v___x_1938_ = l_Lean_Name_str___override(v___x_1935_, v___x_1937_);
v___x_1992_ = l_Lean_Expr_isApp(v_fst_1866_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; 
lean_dec(v_fst_1866_);
v___x_1993_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5));
v___y_1977_ = v___x_1993_;
goto v___jp_1976_;
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = l_Lean_Expr_getAppNumArgs(v_fst_1866_);
v___x_1995_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1994_, v_fst_1866_);
lean_dec(v_fst_1866_);
lean_dec(v___x_1994_);
v___y_1977_ = v___x_1995_;
goto v___jp_1976_;
}
v___jp_1871_:
{
lean_object* v___x_1881_; 
lean_inc_ref(v___y_1873_);
v___x_1881_ = lean_infer_type(v___y_1873_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
if (lean_ptr_tag(v___x_1881_) == 0)
{
lean_object* v_a_1882_; lean_object* v___x_1883_; lean_object* v___y_1884_; uint8_t v___y_1885_; 
v_a_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_a_1882_);
lean_dec_ref_known(v___x_1881_, 1);
v___x_1883_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__1));
{
struct lean_results_1 _res = l_Lean_MVarId_define(v_mvarId_1854_, v___x_1883_, v_a_1882_, v___y_1873_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1884_ = _res.v0;
v___y_1885_ = _res.v1;
}
if (v___y_1885_ == 0)
{
lean_object* v___y_1886_; uint8_t v___y_1887_; 
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___y_1884_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1886_ = _res.v0;
v___y_1887_ = _res.v1;
}
if (v___y_1887_ == 0)
{
lean_object* v_fst_1888_; lean_object* v_snd_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___f_1894_; 
v_fst_1888_ = lean_ctor_get(v___y_1886_, 0);
lean_inc(v_fst_1888_);
v_snd_1889_ = lean_ctor_get(v___y_1886_, 1);
lean_inc_n(v_snd_1889_, 2);
lean_dec(v___y_1886_);
v___x_1890_ = l_Lean_Expr_appFn_x21(v___y_1875_);
lean_dec_ref(v___y_1875_);
v___x_1891_ = l_Lean_mkFVar(v_fst_1888_);
v___x_1892_ = l_Lean_Expr_app___override(v___x_1890_, v___x_1891_);
v___x_1893_ = l_Lean_mkAppN(v___y_1872_, v___y_1874_);
lean_dec_ref(v___y_1874_);
v___f_1894_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1894_, 0, v_snd_1867_);
lean_closure_set(v___f_1894_, 1, v___x_1893_);
lean_closure_set(v___f_1894_, 2, v___x_1892_);
lean_closure_set(v___f_1894_, 3, v_snd_1889_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_snd_1889_, v___f_1894_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
}
else
{
uint8_t v_tag_1897_; 
lean_dec_ref(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec_ref(v___y_1872_);
lean_dec(v_snd_1867_);
v_tag_1897_ = 1;
struct lean_results_1 _res = {v___y_1886_, v_tag_1897_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec_ref(v___y_1872_);
lean_dec(v_snd_1867_);
struct lean_results_1 _res = {v___y_1884_, v___y_1885_};
return _res;
}
}
else
{
lean_object* v_a_1898_; uint8_t v_tag_1899_; 
lean_dec_ref(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec_ref(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v_snd_1867_);
lean_dec(v_mvarId_1854_);
v_a_1898_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_a_1898_);
lean_dec_ref_known(v___x_1881_, 1);
v_tag_1899_ = 1;
struct lean_results_1 _res = {v_a_1898_, v_tag_1899_};
return _res;
}
}
v___jp_1900_:
{
lean_object* v_toCold_1910_; lean_object* v_options_1911_; lean_object* v_inheritedTraceOptions_1912_; uint8_t v_hasTrace_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v_toCold_1910_ = lean_ctor_get(v___y_1903_, 0);
v_options_1911_ = lean_ctor_get(v_toCold_1910_, 2);
v_inheritedTraceOptions_1912_ = lean_ctor_get(v_toCold_1910_, 11);
v_hasTrace_1913_ = lean_ctor_get_uint8(v_options_1911_, sizeof(void*)*1);
v___x_1914_ = lean_array_get_size(v___y_1909_);
v___x_1915_ = lean_unsigned_to_nat(1u);
v___x_1916_ = lean_nat_sub(v___x_1914_, v___x_1915_);
v___x_1917_ = lean_array_get(v___x_1855_, v___y_1909_, v___x_1916_);
lean_dec(v___x_1916_);
lean_dec_ref(v___y_1909_);
if (v_hasTrace_1913_ == 0)
{
lean_del_object(v___x_1869_);
lean_dec(v_cls_1856_);
v___y_1872_ = v___y_1901_;
v___y_1873_ = v___x_1917_;
v___y_1874_ = v___y_1902_;
v___y_1875_ = v___y_1904_;
v___y_1876_ = v___y_1906_;
v___y_1877_ = v___y_1908_;
v___y_1878_ = v___y_1907_;
v___y_1879_ = v___y_1903_;
v___y_1880_ = v___y_1905_;
goto v___jp_1871_;
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; uint8_t v___x_1920_; 
v___x_1918_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20));
lean_inc(v_cls_1856_);
v___x_1919_ = l_Lean_Name_append(v___x_1918_, v_cls_1856_);
v___x_1920_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1912_, v_options_1911_, v___x_1919_);
lean_dec(v___x_1919_);
if (v___x_1920_ == 0)
{
lean_del_object(v___x_1869_);
lean_dec(v_cls_1856_);
v___y_1872_ = v___y_1901_;
v___y_1873_ = v___x_1917_;
v___y_1874_ = v___y_1902_;
v___y_1875_ = v___y_1904_;
v___y_1876_ = v___y_1906_;
v___y_1877_ = v___y_1908_;
v___y_1878_ = v___y_1907_;
v___y_1879_ = v___y_1903_;
v___y_1880_ = v___y_1905_;
goto v___jp_1871_;
}
else
{
lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1925_; 
v___x_1921_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3);
v___x_1922_ = lean_unsigned_to_nat(30u);
lean_inc(v___x_1917_);
v___x_1923_ = l_Lean_inlineExpr(v___x_1917_, v___x_1922_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set_tag(v___x_1869_, 8);
lean_ctor_set(v___x_1869_, 1, v___x_1923_);
lean_ctor_set(v___x_1869_, 0, v___x_1921_);
v___x_1925_ = v___x_1869_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v___x_1921_);
lean_ctor_set(v_reuseFailAlloc_1933_, 1, v___x_1923_);
v___x_1925_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___y_1930_; uint8_t v___y_1931_; 
v___x_1926_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5);
v___x_1927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1925_);
lean_ctor_set(v___x_1927_, 1, v___x_1926_);
lean_inc_ref(v___y_1904_);
v___x_1928_ = l_Lean_indentExpr(v___y_1904_);
v___x_1929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1927_);
lean_ctor_set(v___x_1929_, 1, v___x_1928_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1856_, v___x_1929_, v___y_1908_, v___y_1907_, v___y_1903_, v___y_1905_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
if (v___y_1931_ == 0)
{
lean_dec(v___y_1930_);
v___y_1872_ = v___y_1901_;
v___y_1873_ = v___x_1917_;
v___y_1874_ = v___y_1902_;
v___y_1875_ = v___y_1904_;
v___y_1876_ = v___y_1906_;
v___y_1877_ = v___y_1908_;
v___y_1878_ = v___y_1907_;
v___y_1879_ = v___y_1903_;
v___y_1880_ = v___y_1905_;
goto v___jp_1871_;
}
else
{
uint8_t v_tag_1932_; 
lean_dec(v___x_1917_);
lean_dec_ref(v___y_1904_);
lean_dec_ref(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec(v_snd_1867_);
lean_dec(v_mvarId_1854_);
v_tag_1932_ = 1;
struct lean_results_1 _res = {v___y_1930_, v_tag_1932_};
return _res;
}
}
}
}
}
v___jp_1939_:
{
lean_object* v___x_1945_; lean_object* v___x_1946_; 
lean_inc(v___x_1938_);
v___x_1945_ = l_Lean_mkConst(v___x_1938_, v___x_1936_);
lean_inc_ref(v___x_1945_);
v___x_1946_ = lean_infer_type(v___x_1945_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_);
if (lean_ptr_tag(v___x_1946_) == 0)
{
lean_object* v_a_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1973_; 
v_a_1947_ = lean_ctor_get(v___x_1946_, 0);
v_isSharedCheck_1973_ = !lean_is_exclusive(v___x_1946_);
if (v_isSharedCheck_1973_ == 0)
{
v___x_1949_ = v___x_1946_;
v_isShared_1950_ = v_isSharedCheck_1973_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_a_1947_);
lean_dec(v___x_1946_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1973_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___y_1951_; uint8_t v___y_1952_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_a_1947_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
if (v___y_1952_ == 0)
{
lean_object* v___x_1953_; lean_object* v___x_1954_; uint8_t v___x_1955_; 
v___x_1953_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1));
v___x_1954_ = lean_unsigned_to_nat(3u);
v___x_1955_ = l_Lean_Expr_isAppOfArity(v___y_1951_, v___x_1953_, v___x_1954_);
if (v___x_1955_ == 0)
{
lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1962_; 
lean_dec(v___y_1951_);
lean_dec_ref(v___x_1945_);
lean_dec_ref(v___y_1940_);
lean_del_object(v___x_1869_);
lean_dec(v_snd_1867_);
lean_dec(v_cls_1856_);
v___x_1956_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8);
v___x_1957_ = l_Lean_MessageData_ofName(v___x_1938_);
v___x_1958_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1956_);
lean_ctor_set(v___x_1958_, 1, v___x_1957_);
v___x_1959_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10);
v___x_1960_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1958_);
lean_ctor_set(v___x_1960_, 1, v___x_1959_);
if (v_isShared_1950_ == 0)
{
lean_ctor_set_tag(v___x_1949_, 2);
lean_ctor_set(v___x_1949_, 0, v_mvarId_1854_);
v___x_1962_ = v___x_1949_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1966_; 
v_reuseFailAlloc_1966_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1966_, 0, v_mvarId_1854_);
v___x_1962_ = v_reuseFailAlloc_1966_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
lean_object* v___x_1963_; 
v___x_1963_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1960_);
lean_ctor_set(v___x_1963_, 1, v___x_1962_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1963_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_);
}
}
else
{
lean_object* v___x_1967_; uint8_t v___x_1968_; 
lean_del_object(v___x_1949_);
lean_dec(v___x_1938_);
v___x_1967_ = l_Lean_Expr_appArg_x21(v___y_1951_);
lean_dec(v___y_1951_);
v___x_1968_ = l_Lean_Expr_isApp(v___x_1967_);
if (v___x_1968_ == 0)
{
lean_object* v___x_1969_; 
v___x_1969_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5));
v___y_1901_ = v___x_1945_;
v___y_1902_ = v___y_1940_;
v___y_1903_ = v___y_1943_;
v___y_1904_ = v___x_1967_;
v___y_1905_ = v___y_1944_;
v___y_1906_ = v___x_1955_;
v___y_1907_ = v___y_1942_;
v___y_1908_ = v___y_1941_;
v___y_1909_ = v___x_1969_;
goto v___jp_1900_;
}
else
{
lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1970_ = l_Lean_Expr_getAppNumArgs(v___x_1967_);
v___x_1971_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1970_, v___x_1967_);
lean_dec(v___x_1970_);
v___y_1901_ = v___x_1945_;
v___y_1902_ = v___y_1940_;
v___y_1903_ = v___y_1943_;
v___y_1904_ = v___x_1967_;
v___y_1905_ = v___y_1944_;
v___y_1906_ = v___x_1955_;
v___y_1907_ = v___y_1942_;
v___y_1908_ = v___y_1941_;
v___y_1909_ = v___x_1971_;
goto v___jp_1900_;
}
}
}
else
{
uint8_t v_tag_1972_; 
lean_del_object(v___x_1949_);
lean_dec_ref(v___x_1945_);
lean_dec_ref(v___y_1940_);
lean_dec(v___x_1938_);
lean_del_object(v___x_1869_);
lean_dec(v_snd_1867_);
lean_dec(v_cls_1856_);
lean_dec(v_mvarId_1854_);
v_tag_1972_ = 1;
struct lean_results_1 _res = {v___y_1951_, v_tag_1972_};
return _res;
}
}
}
else
{
lean_object* v_a_1974_; uint8_t v_tag_1975_; 
lean_dec_ref(v___x_1945_);
lean_dec_ref(v___y_1940_);
lean_dec(v___x_1938_);
lean_del_object(v___x_1869_);
lean_dec(v_snd_1867_);
lean_dec(v_cls_1856_);
lean_dec(v_mvarId_1854_);
v_a_1974_ = lean_ctor_get(v___x_1946_, 0);
lean_inc(v_a_1974_);
lean_dec_ref_known(v___x_1946_, 1);
v_tag_1975_ = 1;
struct lean_results_1 _res = {v_a_1974_, v_tag_1975_};
return _res;
}
}
v___jp_1976_:
{
uint8_t v___x_1978_; lean_object* v___y_1979_; uint8_t v___y_1980_; uint8_t v___x_1981_; 
v___x_1978_ = 1;
{
struct lean_results_1 _res = l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(v___x_1938_, v___x_1978_, v___y_1860_);
v___y_1979_ = _res.v0;
v___y_1980_ = _res.v1;
}
v___x_1981_ = lean_unbox(v___y_1979_);
lean_dec(v___y_1979_);
if (v___x_1981_ == 0)
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___y_1989_; uint8_t v___y_1990_; uint8_t v_tag_1991_; 
lean_dec_ref(v___y_1977_);
lean_dec(v___x_1936_);
lean_del_object(v___x_1869_);
lean_dec(v_snd_1867_);
lean_dec(v_cls_1856_);
v___x_1982_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12);
v___x_1983_ = l_Lean_MessageData_ofName(v___x_1938_);
v___x_1984_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1982_);
lean_ctor_set(v___x_1984_, 1, v___x_1983_);
v___x_1985_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14);
v___x_1986_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1986_, 0, v___x_1984_);
lean_ctor_set(v___x_1986_, 1, v___x_1985_);
v___x_1987_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1987_, 0, v_mvarId_1854_);
v___x_1988_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1986_);
lean_ctor_set(v___x_1988_, 1, v___x_1987_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1988_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_);
v___y_1989_ = _res.v0;
v___y_1990_ = _res.v1;
}
v_tag_1991_ = 1;
struct lean_results_1 _res = {v___y_1989_, v_tag_1991_};
return _res;
}
else
{
v___y_1940_ = v___y_1977_;
v___y_1941_ = v___y_1857_;
v___y_1942_ = v___y_1858_;
v___y_1943_ = v___y_1859_;
v___y_1944_ = v___y_1860_;
goto v___jp_1939_;
}
}
}
}
else
{
uint8_t v_tag_1997_; 
lean_dec(v_cls_1856_);
lean_dec(v_mvarId_1854_);
v_tag_1997_ = 1;
struct lean_results_1 _res = {v___y_1864_, v_tag_1997_};
return _res;
}
}
else
{
uint8_t v_tag_1998_; 
lean_dec(v_cls_1856_);
lean_dec(v_mvarId_1854_);
v_tag_1998_ = 1;
struct lean_results_1 _res = {v___y_1862_, v_tag_1998_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___boxed(lean_object* v_mvarId_1999_, lean_object* v___x_2000_, lean_object* v_cls_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
lean_object* v_res_2007_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1(v_mvarId_1999_, v___x_2000_, v_cls_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_);
v_res_2007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2007_, 0, _res.v0);
}
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
lean_dec(v___y_2003_);
lean_dec_ref(v___y_2002_);
lean_dec_ref(v___x_2000_);
return v_res_2007_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2009_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__0));
v___x_2010_ = l_Lean_stringToMessageData(v___x_2009_);
return v___x_2010_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2(lean_object* v_mvarId_2011_, lean_object* v_x_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; uint8_t v_tag_2021_; 
v___x_2018_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1);
v___x_2019_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2019_, 0, v_mvarId_2011_);
v___x_2020_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2018_);
lean_ctor_set(v___x_2020_, 1, v___x_2019_);
v_tag_2021_ = 0;
struct lean_results_1 _res = {v___x_2020_, v_tag_2021_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___boxed(lean_object* v_mvarId_2022_, lean_object* v_x_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_){
_start:
{
lean_object* v_res_2029_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2(v_mvarId_2022_, v_x_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_);
v_res_2029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2029_, 0, _res.v0);
}
lean_dec(v___y_2027_);
lean_dec_ref(v___y_2026_);
lean_dec(v___y_2025_);
lean_dec_ref(v___y_2024_);
lean_dec_ref(v_x_2023_);
return v_res_2029_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold(lean_object* v_declName_2030_, lean_object* v_mvarId_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v_toCold_2037_; lean_object* v_options_2038_; lean_object* v_inheritedTraceOptions_2039_; uint8_t v_hasTrace_2040_; lean_object* v___x_2041_; lean_object* v_cls_2042_; lean_object* v___f_2043_; 
v_toCold_2037_ = lean_ctor_get(v_a_2034_, 0);
v_options_2038_ = lean_ctor_get(v_toCold_2037_, 2);
v_inheritedTraceOptions_2039_ = lean_ctor_get(v_toCold_2037_, 11);
v_hasTrace_2040_ = lean_ctor_get_uint8(v_options_2038_, sizeof(void*)*1);
v___x_2041_ = l_Lean_instInhabitedExpr;
v_cls_2042_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
lean_inc(v_mvarId_2031_);
v___f_2043_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___boxed), 8, 3);
lean_closure_set(v___f_2043_, 0, v_mvarId_2031_);
lean_closure_set(v___f_2043_, 1, v___x_2041_);
lean_closure_set(v___f_2043_, 2, v_cls_2042_);
if (v_hasTrace_2040_ == 0)
{
lean_object* v___y_2044_; uint8_t v___y_2045_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_2031_, v___f_2043_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2044_ = _res.v0;
v___y_2045_ = _res.v1;
}
if (v___y_2045_ == 0)
{
return l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2030_, v___y_2044_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
}
else
{
uint8_t v_tag_2048_; 
lean_dec(v_declName_2030_);
v_tag_2048_ = 1;
struct lean_results_1 _res = {v___y_2044_, v_tag_2048_};
return _res;
}
}
else
{
lean_object* v___f_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; uint8_t v___x_2052_; lean_object* v___y_2054_; lean_object* v___y_2055_; lean_object* v_a_2056_; lean_object* v___y_2070_; lean_object* v___y_2071_; lean_object* v_a_2072_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v_a_2077_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v_a_2090_; 
lean_inc(v_mvarId_2031_);
v___f_2049_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___boxed), 7, 1);
lean_closure_set(v___f_2049_, 0, v_mvarId_2031_);
v___x_2050_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0));
v___x_2051_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21);
v___x_2052_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2039_, v_options_2038_, v___x_2051_);
if (v___x_2052_ == 0)
{
lean_object* v___x_2109_; uint8_t v___x_2110_; 
v___x_2109_ = l_Lean_trace_profiler;
v___x_2110_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_2038_, v___x_2109_);
if (v___x_2110_ == 0)
{
lean_object* v___y_2111_; uint8_t v___y_2112_; 
lean_dec_ref(v___f_2049_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_2031_, v___f_2043_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2111_ = _res.v0;
v___y_2112_ = _res.v1;
}
if (v___y_2112_ == 0)
{
return l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2030_, v___y_2111_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
}
else
{
uint8_t v_tag_2115_; 
lean_dec(v_declName_2030_);
v_tag_2115_ = 1;
struct lean_results_1 _res = {v___y_2111_, v_tag_2115_};
return _res;
}
}
else
{
goto v___jp_2092_;
}
}
else
{
goto v___jp_2092_;
}
v___jp_2053_:
{
lean_object* v___x_2057_; double v___x_2058_; double v___x_2059_; double v___x_2060_; double v___x_2061_; double v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2057_ = lean_io_mono_nanos_now();
v___x_2058_ = lean_float_of_nat(v___y_2054_);
lean_dec(v___y_2054_);
v___x_2059_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2060_ = lean_float_div(v___x_2058_, v___x_2059_);
v___x_2061_ = lean_float_of_nat(v___x_2057_);
lean_dec(v___x_2057_);
v___x_2062_ = lean_float_div(v___x_2061_, v___x_2059_);
v___x_2063_ = lean_box_float(v___x_2060_);
v___x_2064_ = lean_box_float(v___x_2062_);
v___x_2065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2065_, 0, v___x_2063_);
lean_ctor_set(v___x_2065_, 1, v___x_2064_);
v___x_2066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2066_, 0, v_a_2056_);
lean_ctor_set(v___x_2066_, 1, v___x_2065_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_2042_, v_hasTrace_2040_, v___x_2050_, v_options_2038_, v___x_2052_, v___y_2055_, v___f_2049_, v___x_2066_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
}
v___jp_2069_:
{
lean_object* v___x_2073_; 
v___x_2073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2073_, 0, v_a_2072_);
v___y_2054_ = v___y_2070_;
v___y_2055_ = v___y_2071_;
v_a_2056_ = v___x_2073_;
goto v___jp_2053_;
}
v___jp_2074_:
{
lean_object* v___x_2078_; double v___x_2079_; double v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; 
v___x_2078_ = lean_io_get_num_heartbeats();
v___x_2079_ = lean_float_of_nat(v___y_2076_);
lean_dec(v___y_2076_);
v___x_2080_ = lean_float_of_nat(v___x_2078_);
lean_dec(v___x_2078_);
v___x_2081_ = lean_box_float(v___x_2079_);
v___x_2082_ = lean_box_float(v___x_2080_);
v___x_2083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2081_);
lean_ctor_set(v___x_2083_, 1, v___x_2082_);
v___x_2084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2084_, 0, v_a_2077_);
lean_ctor_set(v___x_2084_, 1, v___x_2083_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_2042_, v_hasTrace_2040_, v___x_2050_, v_options_2038_, v___x_2052_, v___y_2075_, v___f_2049_, v___x_2084_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
}
v___jp_2087_:
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2091_, 0, v_a_2090_);
v___y_2075_ = v___y_2088_;
v___y_2076_ = v___y_2089_;
v_a_2077_ = v___x_2091_;
goto v___jp_2074_;
}
v___jp_2092_:
{
lean_object* v___y_2093_; uint8_t v___y_2094_; lean_object* v___x_2095_; uint8_t v___x_2096_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v_a_2035_);
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
v___x_2095_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2096_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_2038_, v___x_2095_);
if (v___x_2096_ == 0)
{
lean_object* v___x_2097_; lean_object* v___y_2098_; uint8_t v___y_2099_; 
v___x_2097_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_2031_, v___f_2043_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2098_ = _res.v0;
v___y_2099_ = _res.v1;
}
if (v___y_2099_ == 0)
{
lean_object* v___y_2100_; uint8_t v___y_2101_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2030_, v___y_2098_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2100_ = _res.v0;
v___y_2101_ = _res.v1;
}
if (v___y_2101_ == 0)
{
lean_object* v___x_2102_; 
v___x_2102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2102_, 0, v___y_2100_);
v___y_2054_ = v___x_2097_;
v___y_2055_ = v___y_2093_;
v_a_2056_ = v___x_2102_;
goto v___jp_2053_;
}
else
{
v___y_2070_ = v___x_2097_;
v___y_2071_ = v___y_2093_;
v_a_2072_ = v___y_2100_;
goto v___jp_2069_;
}
}
else
{
lean_dec(v_declName_2030_);
v___y_2070_ = v___x_2097_;
v___y_2071_ = v___y_2093_;
v_a_2072_ = v___y_2098_;
goto v___jp_2069_;
}
}
else
{
lean_object* v___x_2103_; lean_object* v___y_2104_; uint8_t v___y_2105_; 
v___x_2103_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_2031_, v___f_2043_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2104_ = _res.v0;
v___y_2105_ = _res.v1;
}
if (v___y_2105_ == 0)
{
lean_object* v___y_2106_; uint8_t v___y_2107_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2030_, v___y_2104_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2106_ = _res.v0;
v___y_2107_ = _res.v1;
}
if (v___y_2107_ == 0)
{
lean_object* v___x_2108_; 
v___x_2108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2108_, 0, v___y_2106_);
v___y_2075_ = v___y_2093_;
v___y_2076_ = v___x_2103_;
v_a_2077_ = v___x_2108_;
goto v___jp_2074_;
}
else
{
v___y_2088_ = v___y_2093_;
v___y_2089_ = v___x_2103_;
v_a_2090_ = v___y_2106_;
goto v___jp_2087_;
}
}
else
{
lean_dec(v_declName_2030_);
v___y_2088_ = v___y_2093_;
v___y_2089_ = v___x_2103_;
v_a_2090_ = v___y_2104_;
goto v___jp_2087_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___boxed(lean_object* v_declName_2116_, lean_object* v_mvarId_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_){
_start:
{
lean_object* v_res_2123_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold(v_declName_2116_, v_mvarId_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_);
v_res_2123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2123_, 0, _res.v0);
}
lean_dec(v_a_2121_);
lean_dec_ref(v_a_2120_);
lean_dec(v_a_2119_);
lean_dec_ref(v_a_2118_);
return v_res_2123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(lean_object* v_e_2124_, lean_object* v___y_2125_){
_start:
{
uint8_t v___x_2127_; 
v___x_2127_ = l_Lean_Expr_hasMVar(v_e_2124_);
if (v___x_2127_ == 0)
{
uint8_t v_tag_2128_; 
v_tag_2128_ = 0;
struct lean_results_1 _res = {v_e_2124_, v_tag_2128_};
return _res;
}
else
{
lean_object* v___x_2129_; lean_object* v_mctx_2130_; lean_object* v___x_2131_; lean_object* v_fst_2132_; lean_object* v_snd_2133_; lean_object* v___x_2134_; lean_object* v_cache_2135_; lean_object* v_zetaDeltaFVarIds_2136_; lean_object* v_postponed_2137_; lean_object* v_diag_2138_; lean_object* v___x_2140_; uint8_t v_isShared_2141_; uint8_t v_isSharedCheck_2147_; 
v___x_2129_ = lean_st_ref_get(v___y_2125_);
v_mctx_2130_ = lean_ctor_get(v___x_2129_, 0);
lean_inc_ref(v_mctx_2130_);
lean_dec(v___x_2129_);
v___x_2131_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2124_, v_mctx_2130_);
v_fst_2132_ = lean_ctor_get(v___x_2131_, 0);
lean_inc(v_fst_2132_);
v_snd_2133_ = lean_ctor_get(v___x_2131_, 1);
lean_inc(v_snd_2133_);
lean_dec_ref(v___x_2131_);
v___x_2134_ = lean_st_ref_take(v___y_2125_);
v_cache_2135_ = lean_ctor_get(v___x_2134_, 1);
v_zetaDeltaFVarIds_2136_ = lean_ctor_get(v___x_2134_, 2);
v_postponed_2137_ = lean_ctor_get(v___x_2134_, 3);
v_diag_2138_ = lean_ctor_get(v___x_2134_, 4);
v_isSharedCheck_2147_ = !lean_is_exclusive(v___x_2134_);
if (v_isSharedCheck_2147_ == 0)
{
lean_object* v_unused_2148_; 
v_unused_2148_ = lean_ctor_get(v___x_2134_, 0);
lean_dec(v_unused_2148_);
v___x_2140_ = v___x_2134_;
v_isShared_2141_ = v_isSharedCheck_2147_;
goto v_resetjp_2139_;
}
else
{
lean_inc(v_diag_2138_);
lean_inc(v_postponed_2137_);
lean_inc(v_zetaDeltaFVarIds_2136_);
lean_inc(v_cache_2135_);
lean_dec(v___x_2134_);
v___x_2140_ = lean_box(0);
v_isShared_2141_ = v_isSharedCheck_2147_;
goto v_resetjp_2139_;
}
v_resetjp_2139_:
{
lean_object* v___x_2143_; 
if (v_isShared_2141_ == 0)
{
lean_ctor_set(v___x_2140_, 0, v_snd_2133_);
v___x_2143_ = v___x_2140_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v_snd_2133_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v_cache_2135_);
lean_ctor_set(v_reuseFailAlloc_2146_, 2, v_zetaDeltaFVarIds_2136_);
lean_ctor_set(v_reuseFailAlloc_2146_, 3, v_postponed_2137_);
lean_ctor_set(v_reuseFailAlloc_2146_, 4, v_diag_2138_);
v___x_2143_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
lean_object* v___x_2144_; uint8_t v_tag_2145_; 
v___x_2144_ = lean_st_ref_put(v___y_2125_, v___x_2143_);
v_tag_2145_ = 0;
struct lean_results_1 _res = {v_fst_2132_, v_tag_2145_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg___boxed(lean_object* v_e_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_){
_start:
{
lean_object* v_res_2152_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(v_e_2149_, v___y_2150_);
v_res_2152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2152_, 0, _res.v0);
}
lean_dec(v___y_2150_);
return v_res_2152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0(lean_object* v_e_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(v_e_2153_, v___y_2155_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___boxed(lean_object* v_e_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
lean_object* v_res_2167_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0(v_e_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v_res_2167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2167_, 0, _res.v0);
}
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
return v_res_2167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg(lean_object* v_k_2168_, uint8_t v_allowLevelAssignments_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
lean_object* v___y_2175_; uint8_t v___y_2176_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_2169_, v_k_2168_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_);
v___y_2175_ = _res.v0;
v___y_2176_ = _res.v1;
}
if (v___y_2176_ == 0)
{
uint8_t v_tag_2177_; 
v_tag_2177_ = 0;
struct lean_results_1 _res = {v___y_2175_, v_tag_2177_};
return _res;
}
else
{
uint8_t v_tag_2178_; 
v_tag_2178_ = 1;
struct lean_results_1 _res = {v___y_2175_, v_tag_2178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg___boxed(lean_object* v_k_2179_, lean_object* v_allowLevelAssignments_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2186_; lean_object* v_res_2187_; 
v_allowLevelAssignments_boxed_2186_ = lean_unbox(v_allowLevelAssignments_2180_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg(v_k_2179_, v_allowLevelAssignments_boxed_2186_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
v_res_2187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2187_, 0, _res.v0);
}
lean_dec(v___y_2184_);
lean_dec_ref(v___y_2183_);
lean_dec(v___y_2182_);
lean_dec_ref(v___y_2181_);
return v_res_2187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1(lean_object* v_00_u03b1_2188_, lean_object* v_k_2189_, uint8_t v_allowLevelAssignments_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg(v_k_2189_, v_allowLevelAssignments_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___boxed(lean_object* v_00_u03b1_2198_, lean_object* v_k_2199_, lean_object* v_allowLevelAssignments_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2206_; lean_object* v_res_2207_; 
v_allowLevelAssignments_boxed_2206_ = lean_unbox(v_allowLevelAssignments_2200_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1(v_00_u03b1_2198_, v_k_2199_, v_allowLevelAssignments_boxed_2206_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_);
v_res_2207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2207_, 0, _res.v0);
}
lean_dec(v___y_2204_);
lean_dec_ref(v___y_2203_);
lean_dec(v___y_2202_);
lean_dec_ref(v___y_2201_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__0(lean_object* v___x_2208_, lean_object* v_e_2209_){
_start:
{
lean_object* v___x_2210_; lean_object* v___x_2211_; 
v___x_2210_ = l_Lean_indentD(v_e_2209_);
v___x_2211_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2208_);
lean_ctor_set(v___x_2211_, 1, v___x_2210_);
return v___x_2211_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1(lean_object* v_type_2212_, lean_object* v___x_2213_, lean_object* v_declName_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_){
_start:
{
lean_object* v___y_2220_; uint8_t v___y_2221_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_type_2212_, v___x_2213_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
v___y_2220_ = _res.v0;
v___y_2221_ = _res.v1;
}
if (v___y_2221_ == 0)
{
lean_object* v___x_2222_; lean_object* v___y_2223_; uint8_t v___y_2224_; 
v___x_2222_ = l_Lean_Expr_mvarId_x21(v___y_2220_);
{
struct lean_results_1 _res = l_Lean_MVarId_intros(v___x_2222_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
v___y_2223_ = _res.v0;
v___y_2224_ = _res.v1;
}
if (v___y_2224_ == 0)
{
lean_object* v_snd_2225_; lean_object* v___x_2226_; lean_object* v___y_2227_; uint8_t v___y_2228_; 
v_snd_2225_ = lean_ctor_get(v___y_2223_, 1);
lean_inc_n(v_snd_2225_, 2);
lean_dec(v___y_2223_);
v___x_2226_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryURefl(v_snd_2225_, v___x_2226_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
v___y_2227_ = _res.v0;
v___y_2228_ = _res.v1;
}
if (v___y_2228_ == 0)
{
uint8_t v___x_2229_; 
v___x_2229_ = lean_unbox(v___y_2227_);
lean_dec(v___y_2227_);
if (v___x_2229_ == 0)
{
lean_object* v___y_2230_; uint8_t v___y_2231_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_deltaLHS(v_snd_2225_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
v___y_2230_ = _res.v0;
v___y_2231_ = _res.v1;
}
if (v___y_2231_ == 0)
{
lean_object* v___y_2232_; uint8_t v___y_2233_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold(v_declName_2214_, v___y_2230_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
v___y_2232_ = _res.v0;
v___y_2233_ = _res.v1;
}
if (v___y_2233_ == 0)
{
lean_dec(v___y_2232_);
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(v___y_2220_, v___y_2216_);
}
else
{
uint8_t v_tag_2236_; 
lean_dec(v___y_2220_);
v_tag_2236_ = 1;
struct lean_results_1 _res = {v___y_2232_, v_tag_2236_};
return _res;
}
}
else
{
uint8_t v_tag_2237_; 
lean_dec(v___y_2220_);
lean_dec(v_declName_2214_);
v_tag_2237_ = 1;
struct lean_results_1 _res = {v___y_2230_, v_tag_2237_};
return _res;
}
}
else
{
lean_dec(v_snd_2225_);
lean_dec(v_declName_2214_);
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(v___y_2220_, v___y_2216_);
}
}
else
{
uint8_t v_tag_2240_; 
lean_dec(v_snd_2225_);
lean_dec(v___y_2220_);
lean_dec(v_declName_2214_);
v_tag_2240_ = 1;
struct lean_results_1 _res = {v___y_2227_, v_tag_2240_};
return _res;
}
}
else
{
uint8_t v_tag_2241_; 
lean_dec(v___y_2220_);
lean_dec(v_declName_2214_);
v_tag_2241_ = 1;
struct lean_results_1 _res = {v___y_2223_, v_tag_2241_};
return _res;
}
}
else
{
lean_dec(v_declName_2214_);
struct lean_results_1 _res = {v___y_2220_, v___y_2221_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1___boxed(lean_object* v_type_2242_, lean_object* v___x_2243_, lean_object* v_declName_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_){
_start:
{
lean_object* v_res_2250_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1(v_type_2242_, v___x_2243_, v_declName_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_);
v_res_2250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2250_, 0, _res.v0);
}
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
lean_dec(v___y_2246_);
lean_dec_ref(v___y_2245_);
return v_res_2250_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; 
v___x_2252_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__0));
v___x_2253_ = l_Lean_stringToMessageData(v___x_2252_);
return v___x_2253_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2(lean_object* v_type_2254_, lean_object* v_x_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; uint8_t v_tag_2264_; 
v___x_2261_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1);
v___x_2262_ = l_Lean_indentExpr(v_type_2254_);
v___x_2263_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2263_, 0, v___x_2261_);
lean_ctor_set(v___x_2263_, 1, v___x_2262_);
v_tag_2264_ = 0;
struct lean_results_1 _res = {v___x_2263_, v_tag_2264_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___boxed(lean_object* v_type_2265_, lean_object* v_x_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_){
_start:
{
lean_object* v_res_2272_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2(v_type_2265_, v_x_2266_, v___y_2267_, v___y_2268_, v___y_2269_, v___y_2270_);
v_res_2272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2272_, 0, _res.v0);
}
lean_dec(v___y_2270_);
lean_dec_ref(v___y_2269_);
lean_dec(v___y_2268_);
lean_dec_ref(v___y_2267_);
lean_dec_ref(v_x_2266_);
return v_res_2272_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2(lean_object* v_e_2273_){
_start:
{
if (lean_ptr_tag(v_e_2273_) == 0)
{
uint8_t v___x_2274_; 
v___x_2274_ = 2;
return v___x_2274_;
}
else
{
lean_object* v_a_2275_; uint8_t v___x_2276_; 
v_a_2275_ = lean_ctor_get(v_e_2273_, 0);
v___x_2276_ = l_Lean_Expr_hasSyntheticSorry(v_a_2275_);
if (v___x_2276_ == 0)
{
uint8_t v___x_2277_; 
v___x_2277_ = 0;
return v___x_2277_;
}
else
{
uint8_t v___x_2278_; 
v___x_2278_ = 1;
return v___x_2278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2___boxed(lean_object* v_e_2279_){
_start:
{
uint8_t v_res_2280_; lean_object* v_r_2281_; 
v_res_2280_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2(v_e_2279_);
lean_dec_ref(v_e_2279_);
v_r_2281_ = lean_box(v_res_2280_);
return v_r_2281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(lean_object* v_cls_2282_, uint8_t v_collapsed_2283_, lean_object* v_tag_2284_, lean_object* v_opts_2285_, uint8_t v_clsEnabled_2286_, lean_object* v_oldTraces_2287_, lean_object* v_msg_2288_, lean_object* v_resStartStop_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v_fst_2295_; lean_object* v_snd_2296_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v_data_2300_; lean_object* v_fst_2306_; lean_object* v_snd_2307_; lean_object* v___x_2308_; uint8_t v___x_2309_; lean_object* v___y_2311_; lean_object* v_a_2312_; uint8_t v___y_2327_; double v___y_2360_; 
v_fst_2295_ = lean_ctor_get(v_resStartStop_2289_, 0);
lean_inc(v_fst_2295_);
v_snd_2296_ = lean_ctor_get(v_resStartStop_2289_, 1);
lean_inc(v_snd_2296_);
lean_dec_ref(v_resStartStop_2289_);
v_fst_2306_ = lean_ctor_get(v_snd_2296_, 0);
lean_inc(v_fst_2306_);
v_snd_2307_ = lean_ctor_get(v_snd_2296_, 1);
lean_inc(v_snd_2307_);
lean_dec(v_snd_2296_);
v___x_2308_ = l_Lean_trace_profiler;
v___x_2309_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_2285_, v___x_2308_);
if (v___x_2309_ == 0)
{
v___y_2327_ = v___x_2309_;
goto v___jp_2326_;
}
else
{
lean_object* v___x_2365_; uint8_t v___x_2366_; 
v___x_2365_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2366_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_2285_, v___x_2365_);
if (v___x_2366_ == 0)
{
lean_object* v___x_2367_; lean_object* v___x_2368_; double v___x_2369_; double v___x_2370_; double v___x_2371_; 
v___x_2367_ = l_Lean_trace_profiler_threshold;
v___x_2368_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_2285_, v___x_2367_);
v___x_2369_ = lean_float_of_nat(v___x_2368_);
lean_dec(v___x_2368_);
v___x_2370_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2371_ = lean_float_div(v___x_2369_, v___x_2370_);
v___y_2360_ = v___x_2371_;
goto v___jp_2359_;
}
else
{
lean_object* v___x_2372_; lean_object* v___x_2373_; double v___x_2374_; 
v___x_2372_ = l_Lean_trace_profiler_threshold;
v___x_2373_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_2285_, v___x_2372_);
v___x_2374_ = lean_float_of_nat(v___x_2373_);
lean_dec(v___x_2373_);
v___y_2360_ = v___x_2374_;
goto v___jp_2359_;
}
}
v___jp_2297_:
{
lean_object* v___y_2301_; uint8_t v___y_2302_; 
lean_inc(v___y_2299_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(v_oldTraces_2287_, v_data_2300_, v___y_2299_, v___y_2298_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_);
v___y_2301_ = _res.v0;
v___y_2302_ = _res.v1;
}
if (v___y_2302_ == 0)
{
lean_object* v___y_2303_; uint8_t v___y_2304_; 
lean_dec(v___y_2301_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_fst_2295_);
v___y_2303_ = _res.v0;
v___y_2304_ = _res.v1;
}
lean_dec(v_fst_2295_);
struct lean_results_1 _res = {v___y_2303_, v___y_2304_};
return _res;
}
else
{
uint8_t v_tag_2305_; 
lean_dec(v_fst_2295_);
v_tag_2305_ = 1;
struct lean_results_1 _res = {v___y_2301_, v_tag_2305_};
return _res;
}
}
v___jp_2310_:
{
uint8_t v_result_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; double v___x_2316_; lean_object* v_data_2317_; 
v_result_2313_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2(v_fst_2295_);
v___x_2314_ = lean_box(v_result_2313_);
v___x_2315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2314_);
v___x_2316_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2284_);
lean_inc_ref(v___x_2315_);
lean_inc(v_cls_2282_);
v_data_2317_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2317_, 0, v_cls_2282_);
lean_ctor_set(v_data_2317_, 1, v___x_2315_);
lean_ctor_set(v_data_2317_, 2, v_tag_2284_);
lean_ctor_set_float(v_data_2317_, sizeof(void*)*3, v___x_2316_);
lean_ctor_set_float(v_data_2317_, sizeof(void*)*3 + 8, v___x_2316_);
lean_ctor_set_uint8(v_data_2317_, sizeof(void*)*3 + 16, v_collapsed_2283_);
if (v___x_2309_ == 0)
{
lean_dec_ref_known(v___x_2315_, 1);
lean_dec(v_snd_2307_);
lean_dec(v_fst_2306_);
lean_dec_ref(v_tag_2284_);
lean_dec(v_cls_2282_);
v___y_2298_ = v_a_2312_;
v___y_2299_ = v___y_2311_;
v_data_2300_ = v_data_2317_;
goto v___jp_2297_;
}
else
{
lean_object* v_data_2318_; double v___x_2319_; double v___x_2320_; 
lean_dec_ref_known(v_data_2317_, 3);
v_data_2318_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2318_, 0, v_cls_2282_);
lean_ctor_set(v_data_2318_, 1, v___x_2315_);
lean_ctor_set(v_data_2318_, 2, v_tag_2284_);
v___x_2319_ = lean_unbox_float(v_fst_2306_);
lean_dec(v_fst_2306_);
lean_ctor_set_float(v_data_2318_, sizeof(void*)*3, v___x_2319_);
v___x_2320_ = lean_unbox_float(v_snd_2307_);
lean_dec(v_snd_2307_);
lean_ctor_set_float(v_data_2318_, sizeof(void*)*3 + 8, v___x_2320_);
lean_ctor_set_uint8(v_data_2318_, sizeof(void*)*3 + 16, v_collapsed_2283_);
v___y_2298_ = v_a_2312_;
v___y_2299_ = v___y_2311_;
v_data_2300_ = v_data_2318_;
goto v___jp_2297_;
}
}
v___jp_2321_:
{
lean_object* v_ref_2322_; lean_object* v___x_2323_; 
v_ref_2322_ = lean_ctor_get(v___y_2292_, 2);
lean_inc(v___y_2293_);
lean_inc_ref(v___y_2292_);
lean_inc(v___y_2291_);
lean_inc_ref(v___y_2290_);
lean_inc(v_fst_2295_);
v___x_2323_ = lean_apply_6(v_msg_2288_, v_fst_2295_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_, lean_box(0));
if (lean_ptr_tag(v___x_2323_) == 0)
{
lean_object* v_a_2324_; 
v_a_2324_ = lean_ctor_get(v___x_2323_, 0);
lean_inc(v_a_2324_);
lean_dec_ref_known(v___x_2323_, 1);
v___y_2311_ = v_ref_2322_;
v_a_2312_ = v_a_2324_;
goto v___jp_2310_;
}
else
{
lean_object* v___x_2325_; 
lean_dec_ref_known(v___x_2323_, 1);
v___x_2325_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1);
v___y_2311_ = v_ref_2322_;
v_a_2312_ = v___x_2325_;
goto v___jp_2310_;
}
}
v___jp_2326_:
{
if (v_clsEnabled_2286_ == 0)
{
if (v___y_2327_ == 0)
{
lean_object* v___x_2328_; lean_object* v_traceState_2329_; lean_object* v_env_2330_; lean_object* v_nextMacroScope_2331_; lean_object* v_ngen_2332_; lean_object* v_auxDeclNGen_2333_; lean_object* v_cache_2334_; lean_object* v_recordedDeps_2335_; lean_object* v_messages_2336_; lean_object* v_infoState_2337_; lean_object* v_snapshotTasks_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2358_; 
lean_dec(v_snd_2307_);
lean_dec(v_fst_2306_);
lean_dec_ref(v_msg_2288_);
lean_dec_ref(v_tag_2284_);
lean_dec(v_cls_2282_);
v___x_2328_ = lean_st_ref_take(v___y_2293_);
v_traceState_2329_ = lean_ctor_get(v___x_2328_, 4);
v_env_2330_ = lean_ctor_get(v___x_2328_, 0);
v_nextMacroScope_2331_ = lean_ctor_get(v___x_2328_, 1);
v_ngen_2332_ = lean_ctor_get(v___x_2328_, 2);
v_auxDeclNGen_2333_ = lean_ctor_get(v___x_2328_, 3);
v_cache_2334_ = lean_ctor_get(v___x_2328_, 5);
v_recordedDeps_2335_ = lean_ctor_get(v___x_2328_, 6);
v_messages_2336_ = lean_ctor_get(v___x_2328_, 7);
v_infoState_2337_ = lean_ctor_get(v___x_2328_, 8);
v_snapshotTasks_2338_ = lean_ctor_get(v___x_2328_, 9);
v_isSharedCheck_2358_ = !lean_is_exclusive(v___x_2328_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2340_ = v___x_2328_;
v_isShared_2341_ = v_isSharedCheck_2358_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_snapshotTasks_2338_);
lean_inc(v_infoState_2337_);
lean_inc(v_messages_2336_);
lean_inc(v_recordedDeps_2335_);
lean_inc(v_cache_2334_);
lean_inc(v_traceState_2329_);
lean_inc(v_auxDeclNGen_2333_);
lean_inc(v_ngen_2332_);
lean_inc(v_nextMacroScope_2331_);
lean_inc(v_env_2330_);
lean_dec(v___x_2328_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2358_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
uint64_t v_tid_2342_; lean_object* v_traces_2343_; lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2357_; 
v_tid_2342_ = lean_ctor_get_uint64(v_traceState_2329_, sizeof(void*)*1);
v_traces_2343_ = lean_ctor_get(v_traceState_2329_, 0);
v_isSharedCheck_2357_ = !lean_is_exclusive(v_traceState_2329_);
if (v_isSharedCheck_2357_ == 0)
{
v___x_2345_ = v_traceState_2329_;
v_isShared_2346_ = v_isSharedCheck_2357_;
goto v_resetjp_2344_;
}
else
{
lean_inc(v_traces_2343_);
lean_dec(v_traceState_2329_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2357_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v___x_2347_; lean_object* v___x_2349_; 
v___x_2347_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2287_, v_traces_2343_);
lean_dec_ref(v_traces_2343_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 0, v___x_2347_);
v___x_2349_ = v___x_2345_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v___x_2347_);
lean_ctor_set_uint64(v_reuseFailAlloc_2356_, sizeof(void*)*1, v_tid_2342_);
v___x_2349_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
lean_object* v___x_2351_; 
if (v_isShared_2341_ == 0)
{
lean_ctor_set(v___x_2340_, 4, v___x_2349_);
v___x_2351_ = v___x_2340_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v_env_2330_);
lean_ctor_set(v_reuseFailAlloc_2355_, 1, v_nextMacroScope_2331_);
lean_ctor_set(v_reuseFailAlloc_2355_, 2, v_ngen_2332_);
lean_ctor_set(v_reuseFailAlloc_2355_, 3, v_auxDeclNGen_2333_);
lean_ctor_set(v_reuseFailAlloc_2355_, 4, v___x_2349_);
lean_ctor_set(v_reuseFailAlloc_2355_, 5, v_cache_2334_);
lean_ctor_set(v_reuseFailAlloc_2355_, 6, v_recordedDeps_2335_);
lean_ctor_set(v_reuseFailAlloc_2355_, 7, v_messages_2336_);
lean_ctor_set(v_reuseFailAlloc_2355_, 8, v_infoState_2337_);
lean_ctor_set(v_reuseFailAlloc_2355_, 9, v_snapshotTasks_2338_);
v___x_2351_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
lean_object* v___x_2352_; lean_object* v___y_2353_; uint8_t v___y_2354_; 
v___x_2352_ = lean_st_ref_put(v___y_2293_, v___x_2351_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_fst_2295_);
v___y_2353_ = _res.v0;
v___y_2354_ = _res.v1;
}
lean_dec(v_fst_2295_);
struct lean_results_1 _res = {v___y_2353_, v___y_2354_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2321_;
}
}
else
{
goto v___jp_2321_;
}
}
v___jp_2359_:
{
double v___x_2361_; double v___x_2362_; double v___x_2363_; uint8_t v___x_2364_; 
v___x_2361_ = lean_unbox_float(v_snd_2307_);
v___x_2362_ = lean_unbox_float(v_fst_2306_);
v___x_2363_ = lean_float_sub(v___x_2361_, v___x_2362_);
v___x_2364_ = lean_float_decLt(v___y_2360_, v___x_2363_);
v___y_2327_ = v___x_2364_;
goto v___jp_2326_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2___boxed(lean_object* v_cls_2375_, lean_object* v_collapsed_2376_, lean_object* v_tag_2377_, lean_object* v_opts_2378_, lean_object* v_clsEnabled_2379_, lean_object* v_oldTraces_2380_, lean_object* v_msg_2381_, lean_object* v_resStartStop_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_){
_start:
{
uint8_t v_collapsed_boxed_2388_; uint8_t v_clsEnabled_boxed_2389_; lean_object* v_res_2390_; 
v_collapsed_boxed_2388_ = lean_unbox(v_collapsed_2376_);
v_clsEnabled_boxed_2389_ = lean_unbox(v_clsEnabled_2379_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(v_cls_2375_, v_collapsed_boxed_2388_, v_tag_2377_, v_opts_2378_, v_clsEnabled_boxed_2389_, v_oldTraces_2380_, v_msg_2381_, v_resStartStop_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_);
v_res_2390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2390_, 0, _res.v0);
}
lean_dec(v___y_2386_);
lean_dec_ref(v___y_2385_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec_ref(v_opts_2378_);
return v_res_2390_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1(void){
_start:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; 
v___x_2392_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__0));
v___x_2393_ = l_Lean_stringToMessageData(v___x_2392_);
return v___x_2393_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3(void){
_start:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; 
v___x_2395_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__2));
v___x_2396_ = l_Lean_stringToMessageData(v___x_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof(lean_object* v_declName_2397_, lean_object* v_type_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_){
_start:
{
lean_object* v_toCold_2404_; lean_object* v_options_2405_; lean_object* v_inheritedTraceOptions_2406_; uint8_t v_hasTrace_2407_; uint8_t v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___f_2414_; lean_object* v___x_2415_; lean_object* v___f_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v_toCold_2404_ = lean_ctor_get(v_a_2401_, 0);
v_options_2405_ = lean_ctor_get(v_toCold_2404_, 2);
v_inheritedTraceOptions_2406_ = lean_ctor_get(v_toCold_2404_, 11);
v_hasTrace_2407_ = lean_ctor_get_uint8(v_options_2405_, sizeof(void*)*1);
v___x_2408_ = 0;
lean_inc(v_declName_2397_);
v___x_2409_ = l_Lean_MessageData_ofConstName(v_declName_2397_, v___x_2408_);
v___x_2410_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1);
v___x_2411_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2410_);
lean_ctor_set(v___x_2411_, 1, v___x_2409_);
v___x_2412_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3);
v___x_2413_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2411_);
lean_ctor_set(v___x_2413_, 1, v___x_2412_);
v___f_2414_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__0), 2, 1);
lean_closure_set(v___f_2414_, 0, v___x_2413_);
v___x_2415_ = lean_box(0);
lean_inc_ref(v_type_2398_);
v___f_2416_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1___boxed), 8, 3);
lean_closure_set(v___f_2416_, 0, v_type_2398_);
lean_closure_set(v___f_2416_, 1, v___x_2415_);
lean_closure_set(v___f_2416_, 2, v_declName_2397_);
v___x_2417_ = lean_box(v___x_2408_);
v___x_2418_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___boxed), 8, 3);
lean_closure_set(v___x_2418_, 0, lean_box(0));
lean_closure_set(v___x_2418_, 1, v___f_2416_);
lean_closure_set(v___x_2418_, 2, v___x_2417_);
if (v_hasTrace_2407_ == 0)
{
lean_object* v___y_2419_; uint8_t v___y_2420_; 
lean_dec_ref(v_type_2398_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_2418_, v___f_2414_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
v___y_2419_ = _res.v0;
v___y_2420_ = _res.v1;
}
if (v___y_2420_ == 0)
{
uint8_t v_tag_2421_; 
v_tag_2421_ = 0;
struct lean_results_1 _res = {v___y_2419_, v_tag_2421_};
return _res;
}
else
{
uint8_t v_tag_2422_; 
v_tag_2422_ = 1;
struct lean_results_1 _res = {v___y_2419_, v_tag_2422_};
return _res;
}
}
else
{
lean_object* v___f_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; uint8_t v___x_2427_; lean_object* v___y_2429_; lean_object* v___y_2430_; lean_object* v_a_2431_; lean_object* v___y_2445_; lean_object* v___y_2446_; lean_object* v_a_2447_; 
v___f_2423_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___boxed), 7, 1);
lean_closure_set(v___f_2423_, 0, v_type_2398_);
v___x_2424_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
v___x_2425_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0));
v___x_2426_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21);
v___x_2427_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2406_, v_options_2405_, v___x_2426_);
if (v___x_2427_ == 0)
{
lean_object* v___x_2472_; uint8_t v___x_2473_; 
v___x_2472_ = l_Lean_trace_profiler;
v___x_2473_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_2405_, v___x_2472_);
if (v___x_2473_ == 0)
{
lean_object* v___y_2474_; uint8_t v___y_2475_; 
lean_dec_ref(v___f_2423_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_2418_, v___f_2414_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
if (v___y_2475_ == 0)
{
uint8_t v_tag_2476_; 
v_tag_2476_ = 0;
struct lean_results_1 _res = {v___y_2474_, v_tag_2476_};
return _res;
}
else
{
uint8_t v_tag_2477_; 
v_tag_2477_ = 1;
struct lean_results_1 _res = {v___y_2474_, v_tag_2477_};
return _res;
}
}
else
{
goto v___jp_2457_;
}
}
else
{
goto v___jp_2457_;
}
v___jp_2428_:
{
lean_object* v___x_2432_; double v___x_2433_; double v___x_2434_; double v___x_2435_; double v___x_2436_; double v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; 
v___x_2432_ = lean_io_mono_nanos_now();
v___x_2433_ = lean_float_of_nat(v___y_2430_);
lean_dec(v___y_2430_);
v___x_2434_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2435_ = lean_float_div(v___x_2433_, v___x_2434_);
v___x_2436_ = lean_float_of_nat(v___x_2432_);
lean_dec(v___x_2432_);
v___x_2437_ = lean_float_div(v___x_2436_, v___x_2434_);
v___x_2438_ = lean_box_float(v___x_2435_);
v___x_2439_ = lean_box_float(v___x_2437_);
v___x_2440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2438_);
lean_ctor_set(v___x_2440_, 1, v___x_2439_);
v___x_2441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2441_, 0, v_a_2431_);
lean_ctor_set(v___x_2441_, 1, v___x_2440_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(v___x_2424_, v_hasTrace_2407_, v___x_2425_, v_options_2405_, v___x_2427_, v___y_2429_, v___f_2423_, v___x_2441_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
}
v___jp_2444_:
{
lean_object* v___x_2448_; double v___x_2449_; double v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; 
v___x_2448_ = lean_io_get_num_heartbeats();
v___x_2449_ = lean_float_of_nat(v___y_2446_);
lean_dec(v___y_2446_);
v___x_2450_ = lean_float_of_nat(v___x_2448_);
lean_dec(v___x_2448_);
v___x_2451_ = lean_box_float(v___x_2449_);
v___x_2452_ = lean_box_float(v___x_2450_);
v___x_2453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2451_);
lean_ctor_set(v___x_2453_, 1, v___x_2452_);
v___x_2454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2454_, 0, v_a_2447_);
lean_ctor_set(v___x_2454_, 1, v___x_2453_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(v___x_2424_, v_hasTrace_2407_, v___x_2425_, v_options_2405_, v___x_2427_, v___y_2445_, v___f_2423_, v___x_2454_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
}
v___jp_2457_:
{
lean_object* v___y_2458_; uint8_t v___y_2459_; lean_object* v___x_2460_; uint8_t v___x_2461_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v_a_2402_);
v___y_2458_ = _res.v0;
v___y_2459_ = _res.v1;
}
v___x_2460_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2461_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_2405_, v___x_2460_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2462_; lean_object* v___y_2463_; uint8_t v___y_2464_; 
v___x_2462_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_2418_, v___f_2414_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
v___y_2463_ = _res.v0;
v___y_2464_ = _res.v1;
}
if (v___y_2464_ == 0)
{
lean_object* v___x_2465_; 
v___x_2465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2465_, 0, v___y_2463_);
v___y_2429_ = v___y_2458_;
v___y_2430_ = v___x_2462_;
v_a_2431_ = v___x_2465_;
goto v___jp_2428_;
}
else
{
lean_object* v___x_2466_; 
v___x_2466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2466_, 0, v___y_2463_);
v___y_2429_ = v___y_2458_;
v___y_2430_ = v___x_2462_;
v_a_2431_ = v___x_2466_;
goto v___jp_2428_;
}
}
else
{
lean_object* v___x_2467_; lean_object* v___y_2468_; uint8_t v___y_2469_; 
v___x_2467_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_2418_, v___f_2414_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
v___y_2468_ = _res.v0;
v___y_2469_ = _res.v1;
}
if (v___y_2469_ == 0)
{
lean_object* v___x_2470_; 
v___x_2470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2470_, 0, v___y_2468_);
v___y_2445_ = v___y_2458_;
v___y_2446_ = v___x_2467_;
v_a_2447_ = v___x_2470_;
goto v___jp_2444_;
}
else
{
lean_object* v___x_2471_; 
v___x_2471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2471_, 0, v___y_2468_);
v___y_2445_ = v___y_2458_;
v___y_2446_ = v___x_2467_;
v_a_2447_ = v___x_2471_;
goto v___jp_2444_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___boxed(lean_object* v_declName_2478_, lean_object* v_type_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_){
_start:
{
lean_object* v_res_2485_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof(v_declName_2478_, v_type_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_);
v_res_2485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2485_, 0, _res.v0);
}
lean_dec(v_a_2483_);
lean_dec_ref(v_a_2482_);
lean_dec(v_a_2481_);
lean_dec_ref(v_a_2480_);
return v_res_2485_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(lean_object* v_env_2486_, lean_object* v_n_2487_, lean_object* v_x_2488_){
_start:
{
uint8_t v___x_2489_; 
v___x_2489_ = l_Lean_Environment_hasExposedBody(v_env_2486_, v_n_2487_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object* v_env_2490_, lean_object* v_n_2491_, lean_object* v_x_2492_){
_start:
{
uint8_t v_res_2493_; lean_object* v_r_2494_; 
v_res_2493_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(v_env_2490_, v_n_2491_, v_x_2492_);
lean_dec_ref(v_x_2492_);
lean_dec(v_n_2491_);
v_r_2494_ = lean_box(v_res_2493_);
return v_r_2494_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_2495_, lean_object* v_x_2496_){
_start:
{
if (!lean_is_scalar(v_x_2496_))
{
lean_object* v_k_2497_; lean_object* v_v_2498_; lean_object* v_l_2499_; lean_object* v_r_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; 
v_k_2497_ = lean_ctor_get(v_x_2496_, 1);
v_v_2498_ = lean_ctor_get(v_x_2496_, 2);
v_l_2499_ = lean_ctor_get(v_x_2496_, 3);
v_r_2500_ = lean_ctor_get(v_x_2496_, 4);
v___x_2501_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_2495_, v_l_2499_);
lean_inc(v_v_2498_);
lean_inc(v_k_2497_);
v___x_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2502_, 0, v_k_2497_);
lean_ctor_set(v___x_2502_, 1, v_v_2498_);
v___x_2503_ = lean_array_push(v___x_2501_, v___x_2502_);
v_init_2495_ = v___x_2503_;
v_x_2496_ = v_r_2500_;
goto _start;
}
else
{
return v_init_2495_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_2505_, lean_object* v_x_2506_){
_start:
{
lean_object* v_res_2507_; 
v_res_2507_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_2505_, v_x_2506_);
lean_dec(v_x_2506_);
return v_res_2507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(lean_object* v_env_2510_, lean_object* v_s_2511_){
_start:
{
lean_object* v___f_2512_; lean_object* v___x_2513_; lean_object* v_all_2514_; lean_object* v___x_2515_; lean_object* v_exported_2516_; lean_object* v___x_2517_; 
v___f_2512_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed), 3, 1);
lean_closure_set(v___f_2512_, 0, v_env_2510_);
v___x_2513_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_));
v_all_2514_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v___x_2513_, v_s_2511_);
v___x_2515_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v___f_2512_, v_s_2511_);
v_exported_2516_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v___x_2513_, v___x_2515_);
lean_dec(v___x_2515_);
lean_inc_ref(v_exported_2516_);
v___x_2517_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2517_, 0, v_exported_2516_);
lean_ctor_set(v___x_2517_, 1, v_exported_2516_);
lean_ctor_set(v___x_2517_, 2, v_all_2514_);
return v___x_2517_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; uint8_t v___x_2533_; 
v___f_2530_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_));
v___x_2531_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_));
v___x_2532_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_));
v___x_2533_ = 1;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_2531_, v___x_2532_, v___x_2533_, v___f_2530_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object* v_a_2536_){
_start:
{
lean_object* v_res_2537_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_();
v_res_2537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2537_, 0, _res.v0);
}
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0(lean_object* v_init_2538_, lean_object* v_t_2539_){
_start:
{
lean_object* v___x_2540_; 
v___x_2540_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_2538_, v_t_2539_);
return v___x_2540_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_2541_, lean_object* v_t_2542_){
_start:
{
lean_object* v_res_2543_; 
v_res_2543_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0(v_init_2541_, v_t_2542_);
lean_dec(v_t_2542_);
return v_res_2543_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0(void){
_start:
{
lean_object* v___x_2544_; lean_object* v___x_2545_; 
v___x_2544_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4);
v___x_2545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2545_, 0, v___x_2544_);
return v___x_2545_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__1(void){
_start:
{
lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2546_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__0, &l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0);
v___x_2547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2547_, 0, v___x_2546_);
lean_ctor_set(v___x_2547_, 1, v___x_2546_);
return v___x_2547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_registerEqnsInfo(lean_object* v_preDef_2548_, lean_object* v_declNames_2549_, lean_object* v_recArgPos_2550_, lean_object* v_fixedParamPerms_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_){
_start:
{
lean_object* v_levelParams_2555_; lean_object* v_declName_2556_; lean_object* v_type_2557_; lean_object* v_value_2558_; lean_object* v___y_2559_; uint8_t v___y_2560_; 
v_levelParams_2555_ = lean_ctor_get(v_preDef_2548_, 1);
lean_inc(v_levelParams_2555_);
v_declName_2556_ = lean_ctor_get(v_preDef_2548_, 3);
lean_inc_n(v_declName_2556_, 2);
v_type_2557_ = lean_ctor_get(v_preDef_2548_, 6);
lean_inc_ref(v_type_2557_);
v_value_2558_ = lean_ctor_get(v_preDef_2548_, 7);
lean_inc_ref(v_value_2558_);
lean_dec_ref(v_preDef_2548_);
{
struct lean_results_1 _res = l_Lean_Meta_ensureEqnReservedNamesAvailable(v_declName_2556_, v_a_2552_, v_a_2553_);
v___y_2559_ = _res.v0;
v___y_2560_ = _res.v1;
}
if (v___y_2560_ == 0)
{
lean_object* v___x_2561_; lean_object* v_env_2562_; lean_object* v_nextMacroScope_2563_; lean_object* v_ngen_2564_; lean_object* v_auxDeclNGen_2565_; lean_object* v_traceState_2566_; lean_object* v_recordedDeps_2567_; lean_object* v_messages_2568_; lean_object* v_infoState_2569_; lean_object* v_snapshotTasks_2570_; lean_object* v___x_2572_; uint8_t v_isShared_2573_; uint8_t v_isSharedCheck_2587_; 
lean_dec(v___y_2559_);
v___x_2561_ = lean_st_ref_take(v_a_2553_);
v_env_2562_ = lean_ctor_get(v___x_2561_, 0);
v_nextMacroScope_2563_ = lean_ctor_get(v___x_2561_, 1);
v_ngen_2564_ = lean_ctor_get(v___x_2561_, 2);
v_auxDeclNGen_2565_ = lean_ctor_get(v___x_2561_, 3);
v_traceState_2566_ = lean_ctor_get(v___x_2561_, 4);
v_recordedDeps_2567_ = lean_ctor_get(v___x_2561_, 6);
v_messages_2568_ = lean_ctor_get(v___x_2561_, 7);
v_infoState_2569_ = lean_ctor_get(v___x_2561_, 8);
v_snapshotTasks_2570_ = lean_ctor_get(v___x_2561_, 9);
v_isSharedCheck_2587_ = !lean_is_exclusive(v___x_2561_);
if (v_isSharedCheck_2587_ == 0)
{
lean_object* v_unused_2588_; 
v_unused_2588_ = lean_ctor_get(v___x_2561_, 5);
lean_dec(v_unused_2588_);
v___x_2572_ = v___x_2561_;
v_isShared_2573_ = v_isSharedCheck_2587_;
goto v_resetjp_2571_;
}
else
{
lean_inc(v_snapshotTasks_2570_);
lean_inc(v_infoState_2569_);
lean_inc(v_messages_2568_);
lean_inc(v_recordedDeps_2567_);
lean_inc(v_traceState_2566_);
lean_inc(v_auxDeclNGen_2565_);
lean_inc(v_ngen_2564_);
lean_inc(v_nextMacroScope_2563_);
lean_inc(v_env_2562_);
lean_dec(v___x_2561_);
v___x_2572_ = lean_box(0);
v_isShared_2573_ = v_isSharedCheck_2587_;
goto v_resetjp_2571_;
}
v_resetjp_2571_:
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; uint8_t v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2583_; 
v___x_2574_ = lean_box(0);
v___x_2575_ = l_Lean_Elab_Structural_eqnInfoExt;
lean_inc(v_recArgPos_2550_);
lean_inc_n(v_declName_2556_, 2);
v___x_2576_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2576_, 0, v_declName_2556_);
lean_ctor_set(v___x_2576_, 1, v_levelParams_2555_);
lean_ctor_set(v___x_2576_, 2, v_type_2557_);
lean_ctor_set(v___x_2576_, 3, v_value_2558_);
lean_ctor_set(v___x_2576_, 4, v_recArgPos_2550_);
lean_ctor_set(v___x_2576_, 5, v_declNames_2549_);
lean_ctor_set(v___x_2576_, 6, v_fixedParamPerms_2551_);
v___x_2577_ = 0;
v___x_2578_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2575_, v_env_2562_, v_declName_2556_, v___x_2576_, v___x_2577_);
v___x_2579_ = l_Lean_Meta_structuralRecArgPosExt;
v___x_2580_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2579_, v___x_2578_, v_declName_2556_, v_recArgPos_2550_, v___x_2577_);
v___x_2581_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__1, &l_Lean_Elab_Structural_registerEqnsInfo___closed__1_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__1);
if (v_isShared_2573_ == 0)
{
lean_ctor_set(v___x_2572_, 5, v___x_2581_);
lean_ctor_set(v___x_2572_, 0, v___x_2580_);
v___x_2583_ = v___x_2572_;
goto v_reusejp_2582_;
}
else
{
lean_object* v_reuseFailAlloc_2586_; 
v_reuseFailAlloc_2586_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2586_, 0, v___x_2580_);
lean_ctor_set(v_reuseFailAlloc_2586_, 1, v_nextMacroScope_2563_);
lean_ctor_set(v_reuseFailAlloc_2586_, 2, v_ngen_2564_);
lean_ctor_set(v_reuseFailAlloc_2586_, 3, v_auxDeclNGen_2565_);
lean_ctor_set(v_reuseFailAlloc_2586_, 4, v_traceState_2566_);
lean_ctor_set(v_reuseFailAlloc_2586_, 5, v___x_2581_);
lean_ctor_set(v_reuseFailAlloc_2586_, 6, v_recordedDeps_2567_);
lean_ctor_set(v_reuseFailAlloc_2586_, 7, v_messages_2568_);
lean_ctor_set(v_reuseFailAlloc_2586_, 8, v_infoState_2569_);
lean_ctor_set(v_reuseFailAlloc_2586_, 9, v_snapshotTasks_2570_);
v___x_2583_ = v_reuseFailAlloc_2586_;
goto v_reusejp_2582_;
}
v_reusejp_2582_:
{
lean_object* v___x_2584_; uint8_t v_tag_2585_; 
v___x_2584_ = lean_st_ref_put(v_a_2553_, v___x_2583_);
v_tag_2585_ = 0;
struct lean_results_1 _res = {v___x_2574_, v_tag_2585_};
return _res;
}
}
}
else
{
lean_dec_ref(v_value_2558_);
lean_dec_ref(v_type_2557_);
lean_dec(v_declName_2556_);
lean_dec(v_levelParams_2555_);
lean_dec_ref(v_fixedParamPerms_2551_);
lean_dec(v_recArgPos_2550_);
lean_dec_ref(v_declNames_2549_);
struct lean_results_1 _res = {v___y_2559_, v___y_2560_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_registerEqnsInfo___boxed(lean_object* v_preDef_2589_, lean_object* v_declNames_2590_, lean_object* v_recArgPos_2591_, lean_object* v_fixedParamPerms_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_){
_start:
{
lean_object* v_res_2596_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_registerEqnsInfo(v_preDef_2589_, v_declNames_2590_, v_recArgPos_2591_, v_fixedParamPerms_2592_, v_a_2593_, v_a_2594_);
v_res_2596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2596_, 0, _res.v0);
}
lean_dec(v_a_2594_);
lean_dec_ref(v_a_2593_);
return v_res_2596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(lean_object* v_e_2597_, lean_object* v_k_2598_, uint8_t v_cleanupAnnotations_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_){
_start:
{
lean_object* v___f_2605_; uint8_t v___x_2606_; uint8_t v___x_2607_; lean_object* v___x_2608_; lean_object* v___y_2609_; uint8_t v___y_2610_; 
v___f_2605_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2605_, 0, v_k_2598_);
v___x_2606_ = 1;
v___x_2607_ = 0;
v___x_2608_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_2597_, v___x_2606_, v___x_2607_, v___x_2606_, v___x_2607_, v___x_2608_, v___f_2605_, v_cleanupAnnotations_2599_, v___y_2600_, v___y_2601_, v___y_2602_, v___y_2603_);
v___y_2609_ = _res.v0;
v___y_2610_ = _res.v1;
}
if (v___y_2610_ == 0)
{
uint8_t v_tag_2611_; 
v_tag_2611_ = 0;
struct lean_results_1 _res = {v___y_2609_, v_tag_2611_};
return _res;
}
else
{
uint8_t v_tag_2612_; 
v_tag_2612_ = 1;
struct lean_results_1 _res = {v___y_2609_, v_tag_2612_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg___boxed(lean_object* v_e_2613_, lean_object* v_k_2614_, lean_object* v_cleanupAnnotations_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2621_; lean_object* v_res_2622_; 
v_cleanupAnnotations_boxed_2621_ = lean_unbox(v_cleanupAnnotations_2615_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(v_e_2613_, v_k_2614_, v_cleanupAnnotations_boxed_2621_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_);
v_res_2622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2622_, 0, _res.v0);
}
lean_dec(v___y_2619_);
lean_dec_ref(v___y_2618_);
lean_dec(v___y_2617_);
lean_dec_ref(v___y_2616_);
return v_res_2622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2(lean_object* v_00_u03b1_2623_, lean_object* v_e_2624_, lean_object* v_k_2625_, uint8_t v_cleanupAnnotations_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(v_e_2624_, v_k_2625_, v_cleanupAnnotations_2626_, v___y_2627_, v___y_2628_, v___y_2629_, v___y_2630_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___boxed(lean_object* v_00_u03b1_2634_, lean_object* v_e_2635_, lean_object* v_k_2636_, lean_object* v_cleanupAnnotations_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2643_; lean_object* v_res_2644_; 
v_cleanupAnnotations_boxed_2643_ = lean_unbox(v_cleanupAnnotations_2637_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2(v_00_u03b1_2634_, v_e_2635_, v_k_2636_, v_cleanupAnnotations_boxed_2643_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_);
v_res_2644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2644_, 0, _res.v0);
}
lean_dec(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
return v_res_2644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(lean_object* v___y_2645_, uint8_t v_isExporting_2646_, lean_object* v___x_2647_, lean_object* v___y_2648_, lean_object* v___x_2649_, lean_object* v_a_x3f_2650_){
_start:
{
lean_object* v___x_2652_; lean_object* v_env_2653_; lean_object* v_nextMacroScope_2654_; lean_object* v_ngen_2655_; lean_object* v_auxDeclNGen_2656_; lean_object* v_traceState_2657_; lean_object* v_recordedDeps_2658_; lean_object* v_messages_2659_; lean_object* v_infoState_2660_; lean_object* v_snapshotTasks_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2686_; 
v___x_2652_ = lean_st_ref_take(v___y_2645_);
v_env_2653_ = lean_ctor_get(v___x_2652_, 0);
v_nextMacroScope_2654_ = lean_ctor_get(v___x_2652_, 1);
v_ngen_2655_ = lean_ctor_get(v___x_2652_, 2);
v_auxDeclNGen_2656_ = lean_ctor_get(v___x_2652_, 3);
v_traceState_2657_ = lean_ctor_get(v___x_2652_, 4);
v_recordedDeps_2658_ = lean_ctor_get(v___x_2652_, 6);
v_messages_2659_ = lean_ctor_get(v___x_2652_, 7);
v_infoState_2660_ = lean_ctor_get(v___x_2652_, 8);
v_snapshotTasks_2661_ = lean_ctor_get(v___x_2652_, 9);
v_isSharedCheck_2686_ = !lean_is_exclusive(v___x_2652_);
if (v_isSharedCheck_2686_ == 0)
{
lean_object* v_unused_2687_; 
v_unused_2687_ = lean_ctor_get(v___x_2652_, 5);
lean_dec(v_unused_2687_);
v___x_2663_ = v___x_2652_;
v_isShared_2664_ = v_isSharedCheck_2686_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_snapshotTasks_2661_);
lean_inc(v_infoState_2660_);
lean_inc(v_messages_2659_);
lean_inc(v_recordedDeps_2658_);
lean_inc(v_traceState_2657_);
lean_inc(v_auxDeclNGen_2656_);
lean_inc(v_ngen_2655_);
lean_inc(v_nextMacroScope_2654_);
lean_inc(v_env_2653_);
lean_dec(v___x_2652_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2686_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2665_; lean_object* v___x_2667_; 
v___x_2665_ = l_Lean_Environment_setExporting(v_env_2653_, v_isExporting_2646_);
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 5, v___x_2647_);
lean_ctor_set(v___x_2663_, 0, v___x_2665_);
v___x_2667_ = v___x_2663_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2665_);
lean_ctor_set(v_reuseFailAlloc_2685_, 1, v_nextMacroScope_2654_);
lean_ctor_set(v_reuseFailAlloc_2685_, 2, v_ngen_2655_);
lean_ctor_set(v_reuseFailAlloc_2685_, 3, v_auxDeclNGen_2656_);
lean_ctor_set(v_reuseFailAlloc_2685_, 4, v_traceState_2657_);
lean_ctor_set(v_reuseFailAlloc_2685_, 5, v___x_2647_);
lean_ctor_set(v_reuseFailAlloc_2685_, 6, v_recordedDeps_2658_);
lean_ctor_set(v_reuseFailAlloc_2685_, 7, v_messages_2659_);
lean_ctor_set(v_reuseFailAlloc_2685_, 8, v_infoState_2660_);
lean_ctor_set(v_reuseFailAlloc_2685_, 9, v_snapshotTasks_2661_);
v___x_2667_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v_mctx_2670_; lean_object* v_zetaDeltaFVarIds_2671_; lean_object* v_postponed_2672_; lean_object* v_diag_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2683_; 
v___x_2668_ = lean_st_ref_put(v___y_2645_, v___x_2667_);
v___x_2669_ = lean_st_ref_take(v___y_2648_);
v_mctx_2670_ = lean_ctor_get(v___x_2669_, 0);
v_zetaDeltaFVarIds_2671_ = lean_ctor_get(v___x_2669_, 2);
v_postponed_2672_ = lean_ctor_get(v___x_2669_, 3);
v_diag_2673_ = lean_ctor_get(v___x_2669_, 4);
v_isSharedCheck_2683_ = !lean_is_exclusive(v___x_2669_);
if (v_isSharedCheck_2683_ == 0)
{
lean_object* v_unused_2684_; 
v_unused_2684_ = lean_ctor_get(v___x_2669_, 1);
lean_dec(v_unused_2684_);
v___x_2675_ = v___x_2669_;
v_isShared_2676_ = v_isSharedCheck_2683_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_diag_2673_);
lean_inc(v_postponed_2672_);
lean_inc(v_zetaDeltaFVarIds_2671_);
lean_inc(v_mctx_2670_);
lean_dec(v___x_2669_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2683_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v___x_2677_; lean_object* v___x_2679_; 
v___x_2677_ = lean_box(0);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 1, v___x_2649_);
v___x_2679_ = v___x_2675_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v_mctx_2670_);
lean_ctor_set(v_reuseFailAlloc_2682_, 1, v___x_2649_);
lean_ctor_set(v_reuseFailAlloc_2682_, 2, v_zetaDeltaFVarIds_2671_);
lean_ctor_set(v_reuseFailAlloc_2682_, 3, v_postponed_2672_);
lean_ctor_set(v_reuseFailAlloc_2682_, 4, v_diag_2673_);
v___x_2679_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
lean_object* v___x_2680_; uint8_t v_tag_2681_; 
v___x_2680_ = lean_st_ref_put(v___y_2648_, v___x_2679_);
v_tag_2681_ = 0;
struct lean_results_1 _res = {v___x_2677_, v_tag_2681_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v___y_2688_, lean_object* v_isExporting_2689_, lean_object* v___x_2690_, lean_object* v___y_2691_, lean_object* v___x_2692_, lean_object* v_a_x3f_2693_, lean_object* v___y_2694_){
_start:
{
uint8_t v_isExporting_boxed_2695_; lean_object* v_res_2696_; 
v_isExporting_boxed_2695_ = lean_unbox(v_isExporting_2689_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(v___y_2688_, v_isExporting_boxed_2695_, v___x_2690_, v___y_2691_, v___x_2692_, v_a_x3f_2693_);
v_res_2696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2696_, 0, _res.v0);
}
lean_dec(v_a_x3f_2693_);
lean_dec(v___y_2691_);
lean_dec(v___y_2688_);
return v_res_2696_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2697_; lean_object* v___x_2698_; 
v___x_2697_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4);
v___x_2698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2697_);
return v___x_2698_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg(){
_start:
{
lean_object* v___x_2700_; 
v___x_2700_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v___dummy_2701_){
_start:
{
lean_object* v_res_2702_; 
v_res_2702_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg();
return v_res_2702_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2703_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4);
v___x_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2703_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg(){
_start:
{
lean_object* v___x_2706_; 
v___x_2706_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0);
return v___x_2706_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v___dummy_2707_){
_start:
{
lean_object* v_res_2708_; 
v_res_2708_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg();
return v_res_2708_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2709_; 
v___x_2709_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg();
return v___x_2709_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2710_; lean_object* v___x_2711_; 
v___x_2710_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__0, &l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0);
v___x_2711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2710_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
return v___x_2711_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; 
v___x_2712_ = lean_unsigned_to_nat(0u);
v___x_2713_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__0, &l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0);
v___x_2714_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2714_, 0, v___x_2713_);
lean_ctor_set(v___x_2714_, 1, v___x_2713_);
lean_ctor_set(v___x_2714_, 2, v___x_2712_);
return v___x_2714_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2715_; 
v___x_2715_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg();
return v___x_2715_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_2716_; lean_object* v___x_2717_; 
v___x_2716_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3);
v___x_2717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2717_, 0, v___x_2716_);
lean_ctor_set(v___x_2717_, 1, v___x_2716_);
return v___x_2717_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; 
v___x_2718_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3);
v___x_2719_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4);
v___x_2720_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2);
v___x_2721_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1);
v___x_2722_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__0, &l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0);
v___x_2723_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0);
v___x_2724_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2724_, 0, v___x_2723_);
lean_ctor_set(v___x_2724_, 1, v___x_2722_);
lean_ctor_set(v___x_2724_, 2, v___x_2721_);
lean_ctor_set(v___x_2724_, 3, v___x_2722_);
lean_ctor_set(v___x_2724_, 4, v___x_2722_);
lean_ctor_set(v___x_2724_, 5, v___x_2722_);
lean_ctor_set(v___x_2724_, 6, v___x_2720_);
lean_ctor_set(v___x_2724_, 7, v___x_2719_);
lean_ctor_set(v___x_2724_, 8, v___x_2718_);
return v___x_2724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(lean_object* v_x_2725_, uint8_t v_isExporting_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_){
_start:
{
lean_object* v___x_2732_; lean_object* v_env_2733_; lean_object* v___x_2734_; uint8_t v_isModule_2735_; 
v___x_2732_ = lean_st_ref_get(v___y_2730_);
v_env_2733_ = lean_ctor_get(v___x_2732_, 0);
lean_inc_ref(v_env_2733_);
lean_dec(v___x_2732_);
v___x_2734_ = l_Lean_Environment_header(v_env_2733_);
v_isModule_2735_ = lean_ctor_get_uint8(v___x_2734_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2734_);
if (v_isModule_2735_ == 0)
{
lean_object* v___x_2736_; 
lean_dec_ref(v_env_2733_);
lean_inc(v___y_2730_);
lean_inc_ref(v___y_2729_);
lean_inc(v___y_2728_);
lean_inc_ref(v___y_2727_);
v___x_2736_ = lean_apply_5(v_x_2725_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2736_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2736_);
lean_dec_ref(v___x_2736_);
return _res;
}
else
{
uint8_t v_isExporting_2737_; 
v_isExporting_2737_ = lean_ctor_get_uint8(v_env_2733_, sizeof(void*)*13);
lean_dec_ref(v_env_2733_);
if (v_isExporting_2726_ == 0)
{
if (v_isExporting_2737_ == 0)
{
lean_object* v___x_2792_; 
lean_inc(v___y_2730_);
lean_inc_ref(v___y_2729_);
lean_inc(v___y_2728_);
lean_inc_ref(v___y_2727_);
v___x_2792_ = lean_apply_5(v_x_2725_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2792_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2792_);
lean_dec_ref(v___x_2792_);
return _res;
}
else
{
goto v___jp_2738_;
}
}
else
{
if (v_isExporting_2737_ == 0)
{
goto v___jp_2738_;
}
else
{
lean_object* v___x_2793_; 
lean_inc(v___y_2730_);
lean_inc_ref(v___y_2729_);
lean_inc(v___y_2728_);
lean_inc_ref(v___y_2727_);
v___x_2793_ = lean_apply_5(v_x_2725_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2793_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2793_);
lean_dec_ref(v___x_2793_);
return _res;
}
}
v___jp_2738_:
{
lean_object* v___x_2739_; lean_object* v_env_2740_; lean_object* v_nextMacroScope_2741_; lean_object* v_ngen_2742_; lean_object* v_auxDeclNGen_2743_; lean_object* v_traceState_2744_; lean_object* v_recordedDeps_2745_; lean_object* v_messages_2746_; lean_object* v_infoState_2747_; lean_object* v_snapshotTasks_2748_; lean_object* v___x_2750_; uint8_t v_isShared_2751_; uint8_t v_isSharedCheck_2790_; 
v___x_2739_ = lean_st_ref_take(v___y_2730_);
v_env_2740_ = lean_ctor_get(v___x_2739_, 0);
v_nextMacroScope_2741_ = lean_ctor_get(v___x_2739_, 1);
v_ngen_2742_ = lean_ctor_get(v___x_2739_, 2);
v_auxDeclNGen_2743_ = lean_ctor_get(v___x_2739_, 3);
v_traceState_2744_ = lean_ctor_get(v___x_2739_, 4);
v_recordedDeps_2745_ = lean_ctor_get(v___x_2739_, 6);
v_messages_2746_ = lean_ctor_get(v___x_2739_, 7);
v_infoState_2747_ = lean_ctor_get(v___x_2739_, 8);
v_snapshotTasks_2748_ = lean_ctor_get(v___x_2739_, 9);
v_isSharedCheck_2790_ = !lean_is_exclusive(v___x_2739_);
if (v_isSharedCheck_2790_ == 0)
{
lean_object* v_unused_2791_; 
v_unused_2791_ = lean_ctor_get(v___x_2739_, 5);
lean_dec(v_unused_2791_);
v___x_2750_ = v___x_2739_;
v_isShared_2751_ = v_isSharedCheck_2790_;
goto v_resetjp_2749_;
}
else
{
lean_inc(v_snapshotTasks_2748_);
lean_inc(v_infoState_2747_);
lean_inc(v_messages_2746_);
lean_inc(v_recordedDeps_2745_);
lean_inc(v_traceState_2744_);
lean_inc(v_auxDeclNGen_2743_);
lean_inc(v_ngen_2742_);
lean_inc(v_nextMacroScope_2741_);
lean_inc(v_env_2740_);
lean_dec(v___x_2739_);
v___x_2750_ = lean_box(0);
v_isShared_2751_ = v_isSharedCheck_2790_;
goto v_resetjp_2749_;
}
v_resetjp_2749_:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2755_; 
v___x_2752_ = l_Lean_Environment_setExporting(v_env_2740_, v_isExporting_2726_);
v___x_2753_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__1, &l_Lean_Elab_Structural_registerEqnsInfo___closed__1_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__1);
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 5, v___x_2753_);
lean_ctor_set(v___x_2750_, 0, v___x_2752_);
v___x_2755_ = v___x_2750_;
goto v_reusejp_2754_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v_nextMacroScope_2741_);
lean_ctor_set(v_reuseFailAlloc_2789_, 2, v_ngen_2742_);
lean_ctor_set(v_reuseFailAlloc_2789_, 3, v_auxDeclNGen_2743_);
lean_ctor_set(v_reuseFailAlloc_2789_, 4, v_traceState_2744_);
lean_ctor_set(v_reuseFailAlloc_2789_, 5, v___x_2753_);
lean_ctor_set(v_reuseFailAlloc_2789_, 6, v_recordedDeps_2745_);
lean_ctor_set(v_reuseFailAlloc_2789_, 7, v_messages_2746_);
lean_ctor_set(v_reuseFailAlloc_2789_, 8, v_infoState_2747_);
lean_ctor_set(v_reuseFailAlloc_2789_, 9, v_snapshotTasks_2748_);
v___x_2755_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2754_;
}
v_reusejp_2754_:
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v_mctx_2758_; lean_object* v_zetaDeltaFVarIds_2759_; lean_object* v_postponed_2760_; lean_object* v_diag_2761_; lean_object* v___x_2763_; uint8_t v_isShared_2764_; uint8_t v_isSharedCheck_2787_; 
v___x_2756_ = lean_st_ref_put(v___y_2730_, v___x_2755_);
v___x_2757_ = lean_st_ref_take(v___y_2728_);
v_mctx_2758_ = lean_ctor_get(v___x_2757_, 0);
v_zetaDeltaFVarIds_2759_ = lean_ctor_get(v___x_2757_, 2);
v_postponed_2760_ = lean_ctor_get(v___x_2757_, 3);
v_diag_2761_ = lean_ctor_get(v___x_2757_, 4);
v_isSharedCheck_2787_ = !lean_is_exclusive(v___x_2757_);
if (v_isSharedCheck_2787_ == 0)
{
lean_object* v_unused_2788_; 
v_unused_2788_ = lean_ctor_get(v___x_2757_, 1);
lean_dec(v_unused_2788_);
v___x_2763_ = v___x_2757_;
v_isShared_2764_ = v_isSharedCheck_2787_;
goto v_resetjp_2762_;
}
else
{
lean_inc(v_diag_2761_);
lean_inc(v_postponed_2760_);
lean_inc(v_zetaDeltaFVarIds_2759_);
lean_inc(v_mctx_2758_);
lean_dec(v___x_2757_);
v___x_2763_ = lean_box(0);
v_isShared_2764_ = v_isSharedCheck_2787_;
goto v_resetjp_2762_;
}
v_resetjp_2762_:
{
lean_object* v___x_2765_; lean_object* v___x_2767_; 
v___x_2765_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5);
if (v_isShared_2764_ == 0)
{
lean_ctor_set(v___x_2763_, 1, v___x_2765_);
v___x_2767_ = v___x_2763_;
goto v_reusejp_2766_;
}
else
{
lean_object* v_reuseFailAlloc_2786_; 
v_reuseFailAlloc_2786_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2786_, 0, v_mctx_2758_);
lean_ctor_set(v_reuseFailAlloc_2786_, 1, v___x_2765_);
lean_ctor_set(v_reuseFailAlloc_2786_, 2, v_zetaDeltaFVarIds_2759_);
lean_ctor_set(v_reuseFailAlloc_2786_, 3, v_postponed_2760_);
lean_ctor_set(v_reuseFailAlloc_2786_, 4, v_diag_2761_);
v___x_2767_ = v_reuseFailAlloc_2786_;
goto v_reusejp_2766_;
}
v_reusejp_2766_:
{
lean_object* v___x_2768_; lean_object* v_r_2769_; 
v___x_2768_ = lean_st_ref_put(v___y_2728_, v___x_2767_);
lean_inc(v___y_2730_);
lean_inc_ref(v___y_2729_);
lean_inc(v___y_2728_);
lean_inc_ref(v___y_2727_);
v_r_2769_ = lean_apply_5(v_x_2725_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, lean_box(0));
if (lean_ptr_tag(v_r_2769_) == 0)
{
lean_object* v_a_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2780_; 
v_a_2770_ = lean_ctor_get(v_r_2769_, 0);
v_isSharedCheck_2780_ = !lean_is_exclusive(v_r_2769_);
if (v_isSharedCheck_2780_ == 0)
{
v___x_2772_ = v_r_2769_;
v_isShared_2773_ = v_isSharedCheck_2780_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_a_2770_);
lean_dec(v_r_2769_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2780_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
lean_object* v___x_2775_; 
lean_inc(v_a_2770_);
if (v_isShared_2773_ == 0)
{
lean_ctor_set_tag(v___x_2772_, 1);
v___x_2775_ = v___x_2772_;
goto v_reusejp_2774_;
}
else
{
lean_object* v_reuseFailAlloc_2779_; 
v_reuseFailAlloc_2779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2779_, 0, v_a_2770_);
v___x_2775_ = v_reuseFailAlloc_2779_;
goto v_reusejp_2774_;
}
v_reusejp_2774_:
{
lean_object* v___y_2776_; uint8_t v___y_2777_; uint8_t v_tag_2778_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(v___y_2730_, v_isExporting_2737_, v___x_2753_, v___y_2728_, v___x_2765_, v___x_2775_);
v___y_2776_ = _res.v0;
v___y_2777_ = _res.v1;
}
lean_dec_ref(v___x_2775_);
lean_dec(v___y_2776_);
v_tag_2778_ = 0;
struct lean_results_1 _res = {v_a_2770_, v_tag_2778_};
return _res;
}
}
}
else
{
lean_object* v_a_2781_; lean_object* v___x_2782_; lean_object* v___y_2783_; uint8_t v___y_2784_; uint8_t v_tag_2785_; 
v_a_2781_ = lean_ctor_get(v_r_2769_, 0);
lean_inc(v_a_2781_);
lean_dec_ref_known(v_r_2769_, 1);
v___x_2782_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(v___y_2730_, v_isExporting_2737_, v___x_2753_, v___y_2728_, v___x_2765_, v___x_2782_);
v___y_2783_ = _res.v0;
v___y_2784_ = _res.v1;
}
lean_dec(v___y_2783_);
v_tag_2785_ = 1;
struct lean_results_1 _res = {v_a_2781_, v_tag_2785_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___boxed(lean_object* v_x_2794_, lean_object* v_isExporting_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_){
_start:
{
uint8_t v_isExporting_boxed_2801_; lean_object* v_res_2802_; 
v_isExporting_boxed_2801_ = lean_unbox(v_isExporting_2795_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(v_x_2794_, v_isExporting_boxed_2801_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_);
v_res_2802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2802_, 0, _res.v0);
}
lean_dec(v___y_2799_);
lean_dec_ref(v___y_2798_);
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
return v_res_2802_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(lean_object* v_x_2803_, uint8_t v_when_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_){
_start:
{
if (v_when_2804_ == 0)
{
lean_object* v___x_2810_; 
lean_inc(v___y_2808_);
lean_inc_ref(v___y_2807_);
lean_inc(v___y_2806_);
lean_inc_ref(v___y_2805_);
v___x_2810_ = lean_apply_5(v_x_2803_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2810_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2810_);
lean_dec_ref(v___x_2810_);
return _res;
}
else
{
uint8_t v___x_2811_; 
v___x_2811_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(v_x_2803_, v___x_2811_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg___boxed(lean_object* v_x_2814_, lean_object* v_when_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_){
_start:
{
uint8_t v_when_boxed_2821_; lean_object* v_res_2822_; 
v_when_boxed_2821_ = lean_unbox(v_when_2815_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(v_x_2814_, v_when_boxed_2821_, v___y_2816_, v___y_2817_, v___y_2818_, v___y_2819_);
v_res_2822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2822_, 0, _res.v0);
}
lean_dec(v___y_2819_);
lean_dec_ref(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec_ref(v___y_2816_);
return v_res_2822_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__0(lean_object* v_a_2823_, lean_object* v_a_2824_){
_start:
{
if (!lean_is_scalar(v_a_2823_))
{
lean_object* v_head_2826_; lean_object* v_tail_2827_; lean_object* v___x_2829_; uint8_t v_isShared_2830_; uint8_t v_isSharedCheck_2836_; 
v_head_2826_ = lean_ctor_get(v_a_2823_, 0);
v_tail_2827_ = lean_ctor_get(v_a_2823_, 1);
v_isSharedCheck_2836_ = !lean_is_exclusive(v_a_2823_);
if (v_isSharedCheck_2836_ == 0)
{
v___x_2829_ = v_a_2823_;
v_isShared_2830_ = v_isSharedCheck_2836_;
goto v_resetjp_2828_;
}
else
{
lean_inc(v_tail_2827_);
lean_inc(v_head_2826_);
lean_dec(v_a_2823_);
v___x_2829_ = lean_box(0);
v_isShared_2830_ = v_isSharedCheck_2836_;
goto v_resetjp_2828_;
}
v_resetjp_2828_:
{
lean_object* v___x_2831_; lean_object* v___x_2833_; 
v___x_2831_ = l_Lean_mkLevelParam(v_head_2826_);
if (v_isShared_2830_ == 0)
{
lean_ctor_set(v___x_2829_, 1, v_a_2824_);
lean_ctor_set(v___x_2829_, 0, v___x_2831_);
v___x_2833_ = v___x_2829_;
goto v_reusejp_2832_;
}
else
{
lean_object* v_reuseFailAlloc_2835_; 
v_reuseFailAlloc_2835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2835_, 0, v___x_2831_);
lean_ctor_set(v_reuseFailAlloc_2835_, 1, v_a_2824_);
v___x_2833_ = v_reuseFailAlloc_2835_;
goto v_reusejp_2832_;
}
v_reusejp_2832_:
{
v_a_2823_ = v_tail_2827_;
v_a_2824_ = v___x_2833_;
goto _start;
}
}
}
else
{
lean_object* v___x_2825_; 
v___x_2825_ = l_List_reverse___redArg(v_a_2824_);
return v___x_2825_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0(lean_object* v_levelParams_2837_, lean_object* v_declName_2838_, lean_object* v_name_2839_, lean_object* v_xs_2840_, lean_object* v_body_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_){
_start:
{
lean_object* v___x_2847_; lean_object* v_us_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___y_2851_; uint8_t v___y_2852_; 
v___x_2847_ = lean_box(0);
lean_inc(v_levelParams_2837_);
v_us_2848_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__0(v_levelParams_2837_, v___x_2847_);
lean_inc(v_declName_2838_);
v___x_2849_ = l_Lean_mkConst(v_declName_2838_, v_us_2848_);
v___x_2850_ = l_Lean_mkAppN(v___x_2849_, v_xs_2840_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_2850_, v_body_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
v___y_2851_ = _res.v0;
v___y_2852_ = _res.v1;
}
if (v___y_2852_ == 0)
{
lean_object* v___x_2853_; uint8_t v___x_2854_; lean_object* v___y_2855_; uint8_t v___y_2856_; 
lean_inc(v___y_2851_);
v___x_2853_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___boxed), 7, 2);
lean_closure_set(v___x_2853_, 0, v_declName_2838_);
lean_closure_set(v___x_2853_, 1, v___y_2851_);
v___x_2854_ = 1;
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(v___x_2853_, v___x_2854_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
v___y_2855_ = _res.v0;
v___y_2856_ = _res.v1;
}
if (v___y_2856_ == 0)
{
uint8_t v___x_2857_; uint8_t v___x_2858_; lean_object* v___y_2859_; uint8_t v___y_2860_; 
v___x_2857_ = 0;
v___x_2858_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2840_, v___y_2851_, v___x_2857_, v___x_2854_, v___x_2854_, v___x_2858_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
v___y_2859_ = _res.v0;
v___y_2860_ = _res.v1;
}
if (v___y_2860_ == 0)
{
lean_object* v___y_2861_; uint8_t v___y_2862_; 
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v___y_2859_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
v___y_2861_ = _res.v0;
v___y_2862_ = _res.v1;
}
if (v___y_2862_ == 0)
{
lean_object* v___y_2863_; uint8_t v___y_2864_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2840_, v___y_2855_, v___x_2857_, v___x_2854_, v___x_2857_, v___x_2854_, v___x_2858_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
v___y_2863_ = _res.v0;
v___y_2864_ = _res.v1;
}
if (v___y_2864_ == 0)
{
lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___y_2869_; uint8_t v___y_2870_; 
lean_inc_n(v_name_2839_, 2);
v___x_2865_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2865_, 0, v_name_2839_);
lean_ctor_set(v___x_2865_, 1, v_levelParams_2837_);
lean_ctor_set(v___x_2865_, 2, v___y_2861_);
v___x_2866_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2866_, 0, v_name_2839_);
lean_ctor_set(v___x_2866_, 1, v___x_2847_);
v___x_2867_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2867_, 0, v___x_2865_);
lean_ctor_set(v___x_2867_, 1, v___y_2863_);
lean_ctor_set(v___x_2867_, 2, v___x_2866_);
v___x_2868_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2868_, 0, v___x_2867_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2868_, v___x_2857_, v___y_2844_, v___y_2845_);
v___y_2869_ = _res.v0;
v___y_2870_ = _res.v1;
}
if (v___y_2870_ == 0)
{
lean_dec(v___y_2869_);
return l_Lean_inferDefEqAttr(v_name_2839_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
}
else
{
lean_dec(v_name_2839_);
struct lean_results_1 _res = {v___y_2869_, v___y_2870_};
return _res;
}
}
else
{
uint8_t v_tag_2873_; 
lean_dec(v___y_2861_);
lean_dec(v_name_2839_);
lean_dec(v_levelParams_2837_);
v_tag_2873_ = 1;
struct lean_results_1 _res = {v___y_2863_, v_tag_2873_};
return _res;
}
}
else
{
uint8_t v_tag_2874_; 
lean_dec(v___y_2855_);
lean_dec(v_name_2839_);
lean_dec(v_levelParams_2837_);
v_tag_2874_ = 1;
struct lean_results_1 _res = {v___y_2861_, v_tag_2874_};
return _res;
}
}
else
{
uint8_t v_tag_2875_; 
lean_dec(v___y_2855_);
lean_dec(v_name_2839_);
lean_dec(v_levelParams_2837_);
v_tag_2875_ = 1;
struct lean_results_1 _res = {v___y_2859_, v_tag_2875_};
return _res;
}
}
else
{
uint8_t v_tag_2876_; 
lean_dec(v___y_2851_);
lean_dec(v_name_2839_);
lean_dec(v_levelParams_2837_);
v_tag_2876_ = 1;
struct lean_results_1 _res = {v___y_2855_, v_tag_2876_};
return _res;
}
}
else
{
uint8_t v_tag_2877_; 
lean_dec(v_name_2839_);
lean_dec(v_declName_2838_);
lean_dec(v_levelParams_2837_);
v_tag_2877_ = 1;
struct lean_results_1 _res = {v___y_2851_, v_tag_2877_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0___boxed(lean_object* v_levelParams_2878_, lean_object* v_declName_2879_, lean_object* v_name_2880_, lean_object* v_xs_2881_, lean_object* v_body_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_){
_start:
{
lean_object* v_res_2888_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0(v_levelParams_2878_, v_declName_2879_, v_name_2880_, v_xs_2881_, v_body_2882_, v___y_2883_, v___y_2884_, v___y_2885_, v___y_2886_);
v_res_2888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2888_, 0, _res.v0);
}
lean_dec(v___y_2886_);
lean_dec_ref(v___y_2885_);
lean_dec(v___y_2884_);
lean_dec_ref(v___y_2883_);
lean_dec_ref(v_xs_2881_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4(lean_object* v_o_2889_, lean_object* v_k_2890_, uint8_t v_v_2891_){
_start:
{
lean_object* v_map_2892_; uint8_t v_hasTrace_2893_; lean_object* v___x_2895_; uint8_t v_isShared_2896_; uint8_t v_isSharedCheck_2907_; 
v_map_2892_ = lean_ctor_get(v_o_2889_, 0);
v_hasTrace_2893_ = lean_ctor_get_uint8(v_o_2889_, sizeof(void*)*1);
v_isSharedCheck_2907_ = !lean_is_exclusive(v_o_2889_);
if (v_isSharedCheck_2907_ == 0)
{
v___x_2895_ = v_o_2889_;
v_isShared_2896_ = v_isSharedCheck_2907_;
goto v_resetjp_2894_;
}
else
{
lean_inc(v_map_2892_);
lean_dec(v_o_2889_);
v___x_2895_ = lean_box(0);
v_isShared_2896_ = v_isSharedCheck_2907_;
goto v_resetjp_2894_;
}
v_resetjp_2894_:
{
lean_object* v___x_2897_; lean_object* v___x_2898_; 
v___x_2897_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2897_, 0, v_v_2891_);
lean_inc(v_k_2890_);
v___x_2898_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_2890_, v___x_2897_, v_map_2892_);
if (v_hasTrace_2893_ == 0)
{
lean_object* v___x_2899_; uint8_t v___x_2900_; lean_object* v___x_2902_; 
v___x_2899_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20));
v___x_2900_ = l_Lean_Name_isPrefixOf(v___x_2899_, v_k_2890_);
lean_dec(v_k_2890_);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 0, v___x_2898_);
v___x_2902_ = v___x_2895_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v___x_2898_);
v___x_2902_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
lean_ctor_set_uint8(v___x_2902_, sizeof(void*)*1, v___x_2900_);
return v___x_2902_;
}
}
else
{
lean_object* v___x_2905_; 
lean_dec(v_k_2890_);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 0, v___x_2898_);
v___x_2905_ = v___x_2895_;
goto v_reusejp_2904_;
}
else
{
lean_object* v_reuseFailAlloc_2906_; 
v_reuseFailAlloc_2906_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2906_, 0, v___x_2898_);
lean_ctor_set_uint8(v_reuseFailAlloc_2906_, sizeof(void*)*1, v_hasTrace_2893_);
v___x_2905_ = v_reuseFailAlloc_2906_;
goto v_reusejp_2904_;
}
v_reusejp_2904_:
{
return v___x_2905_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4___boxed(lean_object* v_o_2908_, lean_object* v_k_2909_, lean_object* v_v_2910_){
_start:
{
uint8_t v_v_boxed_2911_; lean_object* v_res_2912_; 
v_v_boxed_2911_ = lean_unbox(v_v_2910_);
v_res_2912_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4(v_o_2908_, v_k_2909_, v_v_boxed_2911_);
return v_res_2912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3(lean_object* v_opts_2913_, lean_object* v_opt_2914_, uint8_t v_val_2915_){
_start:
{
lean_object* v_name_2916_; lean_object* v___x_2917_; 
v_name_2916_ = lean_ctor_get(v_opt_2914_, 0);
lean_inc(v_name_2916_);
lean_dec_ref(v_opt_2914_);
v___x_2917_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4(v_opts_2913_, v_name_2916_, v_val_2915_);
return v___x_2917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3___boxed(lean_object* v_opts_2918_, lean_object* v_opt_2919_, lean_object* v_val_2920_){
_start:
{
uint8_t v_val_boxed_2921_; lean_object* v_res_2922_; 
v_val_boxed_2921_ = lean_unbox(v_val_2920_);
v_res_2922_ = l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3(v_opts_2918_, v_opt_2919_, v_val_boxed_2921_);
return v_res_2922_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize(lean_object* v_declName_2923_, lean_object* v_info_2924_, lean_object* v_name_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_, lean_object* v_a_2929_){
_start:
{
lean_object* v_toCold_2931_; lean_object* v_levelParams_2932_; lean_object* v_value_2933_; lean_object* v_currRecDepth_2934_; lean_object* v_ref_2935_; uint8_t v_suppressElabErrors_2936_; uint8_t v_checkDeprecated_2937_; uint8_t v_isRecordingDeps_2938_; lean_object* v_fileName_2939_; lean_object* v_fileMap_2940_; lean_object* v_options_2941_; lean_object* v_currNamespace_2942_; lean_object* v_openDecls_2943_; lean_object* v_initHeartbeats_2944_; lean_object* v_maxHeartbeats_2945_; lean_object* v_quotContext_2946_; lean_object* v_currMacroScope_2947_; lean_object* v_cancelTk_x3f_2948_; lean_object* v_inheritedTraceOptions_2949_; lean_object* v___f_2950_; uint8_t v___x_2951_; uint16_t v___y_2953_; lean_object* v___y_2954_; lean_object* v_fileName_2955_; lean_object* v_fileMap_2956_; lean_object* v_currNamespace_2957_; lean_object* v_openDecls_2958_; lean_object* v_initHeartbeats_2959_; lean_object* v_maxHeartbeats_2960_; lean_object* v_quotContext_2961_; lean_object* v_currMacroScope_2962_; lean_object* v_cancelTk_x3f_2963_; lean_object* v_inheritedTraceOptions_2964_; lean_object* v_currRecDepth_2965_; lean_object* v_ref_2966_; uint8_t v_suppressElabErrors_2967_; uint8_t v_checkDeprecated_2968_; uint8_t v_isRecordingDeps_2969_; lean_object* v___y_2970_; uint16_t v___y_2978_; uint8_t v___y_2979_; lean_object* v___y_2980_; lean_object* v___y_3003_; 
v_toCold_2931_ = lean_ctor_get(v_a_2928_, 0);
v_levelParams_2932_ = lean_ctor_get(v_info_2924_, 1);
lean_inc(v_levelParams_2932_);
v_value_2933_ = lean_ctor_get(v_info_2924_, 3);
lean_inc_ref(v_value_2933_);
lean_dec_ref(v_info_2924_);
v_currRecDepth_2934_ = lean_ctor_get(v_a_2928_, 1);
v_ref_2935_ = lean_ctor_get(v_a_2928_, 2);
v_suppressElabErrors_2936_ = lean_ctor_get_uint8(v_a_2928_, sizeof(void*)*3 + 2);
v_checkDeprecated_2937_ = lean_ctor_get_uint8(v_a_2928_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2938_ = lean_ctor_get_uint8(v_a_2928_, sizeof(void*)*3 + 4);
v_fileName_2939_ = lean_ctor_get(v_toCold_2931_, 0);
v_fileMap_2940_ = lean_ctor_get(v_toCold_2931_, 1);
v_options_2941_ = lean_ctor_get(v_toCold_2931_, 2);
v_currNamespace_2942_ = lean_ctor_get(v_toCold_2931_, 4);
v_openDecls_2943_ = lean_ctor_get(v_toCold_2931_, 5);
v_initHeartbeats_2944_ = lean_ctor_get(v_toCold_2931_, 6);
v_maxHeartbeats_2945_ = lean_ctor_get(v_toCold_2931_, 7);
v_quotContext_2946_ = lean_ctor_get(v_toCold_2931_, 8);
v_currMacroScope_2947_ = lean_ctor_get(v_toCold_2931_, 9);
v_cancelTk_x3f_2948_ = lean_ctor_get(v_toCold_2931_, 10);
v_inheritedTraceOptions_2949_ = lean_ctor_get(v_toCold_2931_, 11);
v___f_2950_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0___boxed), 10, 3);
lean_closure_set(v___f_2950_, 0, v_levelParams_2932_);
lean_closure_set(v___f_2950_, 1, v_declName_2923_);
lean_closure_set(v___f_2950_, 2, v_name_2925_);
v___x_2951_ = 0;
if (v_isRecordingDeps_2938_ == 0)
{
lean_object* v___x_3013_; lean_object* v___x_3014_; 
v___x_3013_ = l_Lean_Meta_tactic_hygienic;
lean_inc_ref(v_options_2941_);
v___x_3014_ = l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3(v_options_2941_, v___x_3013_, v_isRecordingDeps_2938_);
v___y_3003_ = v___x_3014_;
goto v___jp_3002_;
}
else
{
lean_object* v___x_3015_; 
lean_inc_ref(v_options_2941_);
v___x_3015_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_2941_);
v___y_3003_ = v___x_3015_;
goto v___jp_3002_;
}
v___jp_2952_:
{
lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___y_2975_; uint8_t v___y_2976_; 
v___x_2971_ = l_Lean_maxRecDepth;
v___x_2972_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v___y_2954_, v___x_2971_);
v___x_2973_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2973_, 0, v_fileName_2955_);
lean_ctor_set(v___x_2973_, 1, v_fileMap_2956_);
lean_ctor_set(v___x_2973_, 2, v___y_2954_);
lean_ctor_set(v___x_2973_, 3, v___x_2972_);
lean_ctor_set(v___x_2973_, 4, v_currNamespace_2957_);
lean_ctor_set(v___x_2973_, 5, v_openDecls_2958_);
lean_ctor_set(v___x_2973_, 6, v_initHeartbeats_2959_);
lean_ctor_set(v___x_2973_, 7, v_maxHeartbeats_2960_);
lean_ctor_set(v___x_2973_, 8, v_quotContext_2961_);
lean_ctor_set(v___x_2973_, 9, v_currMacroScope_2962_);
lean_ctor_set(v___x_2973_, 10, v_cancelTk_x3f_2963_);
lean_ctor_set(v___x_2973_, 11, v_inheritedTraceOptions_2964_);
lean_inc(v_ref_2966_);
lean_inc(v_currRecDepth_2965_);
v___x_2974_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2974_, 0, v___x_2973_);
lean_ctor_set(v___x_2974_, 1, v_currRecDepth_2965_);
lean_ctor_set(v___x_2974_, 2, v_ref_2966_);
lean_ctor_set_uint16(v___x_2974_, sizeof(void*)*3, v___y_2953_);
lean_ctor_set_uint8(v___x_2974_, sizeof(void*)*3 + 2, v_suppressElabErrors_2967_);
lean_ctor_set_uint8(v___x_2974_, sizeof(void*)*3 + 3, v_checkDeprecated_2968_);
lean_ctor_set_uint8(v___x_2974_, sizeof(void*)*3 + 4, v_isRecordingDeps_2969_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(v_value_2933_, v___f_2950_, v___x_2951_, v_a_2926_, v_a_2927_, v___x_2974_, v___y_2970_);
v___y_2975_ = _res.v0;
v___y_2976_ = _res.v1;
}
lean_dec_ref_known(v___x_2974_, 3);
struct lean_results_1 _res = {v___y_2975_, v___y_2976_};
return _res;
}
v___jp_2977_:
{
lean_object* v___x_2981_; lean_object* v_env_2982_; lean_object* v_nextMacroScope_2983_; lean_object* v_ngen_2984_; lean_object* v_auxDeclNGen_2985_; lean_object* v_traceState_2986_; lean_object* v_recordedDeps_2987_; lean_object* v_messages_2988_; lean_object* v_infoState_2989_; lean_object* v_snapshotTasks_2990_; lean_object* v___x_2992_; uint8_t v_isShared_2993_; uint8_t v_isSharedCheck_3000_; 
v___x_2981_ = lean_st_ref_take(v_a_2929_);
v_env_2982_ = lean_ctor_get(v___x_2981_, 0);
v_nextMacroScope_2983_ = lean_ctor_get(v___x_2981_, 1);
v_ngen_2984_ = lean_ctor_get(v___x_2981_, 2);
v_auxDeclNGen_2985_ = lean_ctor_get(v___x_2981_, 3);
v_traceState_2986_ = lean_ctor_get(v___x_2981_, 4);
v_recordedDeps_2987_ = lean_ctor_get(v___x_2981_, 6);
v_messages_2988_ = lean_ctor_get(v___x_2981_, 7);
v_infoState_2989_ = lean_ctor_get(v___x_2981_, 8);
v_snapshotTasks_2990_ = lean_ctor_get(v___x_2981_, 9);
v_isSharedCheck_3000_ = !lean_is_exclusive(v___x_2981_);
if (v_isSharedCheck_3000_ == 0)
{
lean_object* v_unused_3001_; 
v_unused_3001_ = lean_ctor_get(v___x_2981_, 5);
lean_dec(v_unused_3001_);
v___x_2992_ = v___x_2981_;
v_isShared_2993_ = v_isSharedCheck_3000_;
goto v_resetjp_2991_;
}
else
{
lean_inc(v_snapshotTasks_2990_);
lean_inc(v_infoState_2989_);
lean_inc(v_messages_2988_);
lean_inc(v_recordedDeps_2987_);
lean_inc(v_traceState_2986_);
lean_inc(v_auxDeclNGen_2985_);
lean_inc(v_ngen_2984_);
lean_inc(v_nextMacroScope_2983_);
lean_inc(v_env_2982_);
lean_dec(v___x_2981_);
v___x_2992_ = lean_box(0);
v_isShared_2993_ = v_isSharedCheck_3000_;
goto v_resetjp_2991_;
}
v_resetjp_2991_:
{
lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2997_; 
v___x_2994_ = l_Lean_Kernel_enableDiag(v_env_2982_, v___y_2979_);
v___x_2995_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__1, &l_Lean_Elab_Structural_registerEqnsInfo___closed__1_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__1);
if (v_isShared_2993_ == 0)
{
lean_ctor_set(v___x_2992_, 5, v___x_2995_);
lean_ctor_set(v___x_2992_, 0, v___x_2994_);
v___x_2997_ = v___x_2992_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v___x_2994_);
lean_ctor_set(v_reuseFailAlloc_2999_, 1, v_nextMacroScope_2983_);
lean_ctor_set(v_reuseFailAlloc_2999_, 2, v_ngen_2984_);
lean_ctor_set(v_reuseFailAlloc_2999_, 3, v_auxDeclNGen_2985_);
lean_ctor_set(v_reuseFailAlloc_2999_, 4, v_traceState_2986_);
lean_ctor_set(v_reuseFailAlloc_2999_, 5, v___x_2995_);
lean_ctor_set(v_reuseFailAlloc_2999_, 6, v_recordedDeps_2987_);
lean_ctor_set(v_reuseFailAlloc_2999_, 7, v_messages_2988_);
lean_ctor_set(v_reuseFailAlloc_2999_, 8, v_infoState_2989_);
lean_ctor_set(v_reuseFailAlloc_2999_, 9, v_snapshotTasks_2990_);
v___x_2997_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
lean_object* v___x_2998_; 
v___x_2998_ = lean_st_ref_put(v_a_2929_, v___x_2997_);
lean_inc_ref(v_inheritedTraceOptions_2949_);
lean_inc(v_cancelTk_x3f_2948_);
lean_inc(v_currMacroScope_2947_);
lean_inc(v_quotContext_2946_);
lean_inc(v_maxHeartbeats_2945_);
lean_inc(v_initHeartbeats_2944_);
lean_inc(v_openDecls_2943_);
lean_inc(v_currNamespace_2942_);
lean_inc_ref(v_fileMap_2940_);
lean_inc_ref(v_fileName_2939_);
v___y_2953_ = v___y_2978_;
v___y_2954_ = v___y_2980_;
v_fileName_2955_ = v_fileName_2939_;
v_fileMap_2956_ = v_fileMap_2940_;
v_currNamespace_2957_ = v_currNamespace_2942_;
v_openDecls_2958_ = v_openDecls_2943_;
v_initHeartbeats_2959_ = v_initHeartbeats_2944_;
v_maxHeartbeats_2960_ = v_maxHeartbeats_2945_;
v_quotContext_2961_ = v_quotContext_2946_;
v_currMacroScope_2962_ = v_currMacroScope_2947_;
v_cancelTk_x3f_2963_ = v_cancelTk_x3f_2948_;
v_inheritedTraceOptions_2964_ = v_inheritedTraceOptions_2949_;
v_currRecDepth_2965_ = v_currRecDepth_2934_;
v_ref_2966_ = v_ref_2935_;
v_suppressElabErrors_2967_ = v_suppressElabErrors_2936_;
v_checkDeprecated_2968_ = v_checkDeprecated_2937_;
v_isRecordingDeps_2969_ = v_isRecordingDeps_2938_;
v___y_2970_ = v_a_2929_;
goto v___jp_2952_;
}
}
}
v___jp_3002_:
{
uint16_t v___x_3004_; lean_object* v___x_3005_; lean_object* v_env_3006_; uint8_t v___x_3007_; uint16_t v___x_3008_; uint16_t v___x_3009_; uint16_t v___x_3010_; uint8_t v___x_3011_; 
v___x_3004_ = l_Lean_OptionFlags_ofOptions(v___y_3003_);
v___x_3005_ = lean_st_ref_get(v_a_2929_);
v_env_3006_ = lean_ctor_get(v___x_3005_, 0);
lean_inc_ref(v_env_3006_);
lean_dec(v___x_3005_);
v___x_3007_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3006_);
lean_dec_ref(v_env_3006_);
v___x_3008_ = 512;
v___x_3009_ = lean_uint16_land(v___x_3004_, v___x_3008_);
v___x_3010_ = 0;
v___x_3011_ = lean_uint16_dec_eq(v___x_3009_, v___x_3010_);
if (v___x_3011_ == 0)
{
if (v___x_3007_ == 0)
{
uint8_t v___x_3012_; 
v___x_3012_ = 1;
v___y_2978_ = v___x_3004_;
v___y_2979_ = v___x_3012_;
v___y_2980_ = v___y_3003_;
goto v___jp_2977_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_2949_);
lean_inc(v_cancelTk_x3f_2948_);
lean_inc(v_currMacroScope_2947_);
lean_inc(v_quotContext_2946_);
lean_inc(v_maxHeartbeats_2945_);
lean_inc(v_initHeartbeats_2944_);
lean_inc(v_openDecls_2943_);
lean_inc(v_currNamespace_2942_);
lean_inc_ref(v_fileMap_2940_);
lean_inc_ref(v_fileName_2939_);
v___y_2953_ = v___x_3004_;
v___y_2954_ = v___y_3003_;
v_fileName_2955_ = v_fileName_2939_;
v_fileMap_2956_ = v_fileMap_2940_;
v_currNamespace_2957_ = v_currNamespace_2942_;
v_openDecls_2958_ = v_openDecls_2943_;
v_initHeartbeats_2959_ = v_initHeartbeats_2944_;
v_maxHeartbeats_2960_ = v_maxHeartbeats_2945_;
v_quotContext_2961_ = v_quotContext_2946_;
v_currMacroScope_2962_ = v_currMacroScope_2947_;
v_cancelTk_x3f_2963_ = v_cancelTk_x3f_2948_;
v_inheritedTraceOptions_2964_ = v_inheritedTraceOptions_2949_;
v_currRecDepth_2965_ = v_currRecDepth_2934_;
v_ref_2966_ = v_ref_2935_;
v_suppressElabErrors_2967_ = v_suppressElabErrors_2936_;
v_checkDeprecated_2968_ = v_checkDeprecated_2937_;
v_isRecordingDeps_2969_ = v_isRecordingDeps_2938_;
v___y_2970_ = v_a_2929_;
goto v___jp_2952_;
}
}
else
{
if (v___x_3007_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_2949_);
lean_inc(v_cancelTk_x3f_2948_);
lean_inc(v_currMacroScope_2947_);
lean_inc(v_quotContext_2946_);
lean_inc(v_maxHeartbeats_2945_);
lean_inc(v_initHeartbeats_2944_);
lean_inc(v_openDecls_2943_);
lean_inc(v_currNamespace_2942_);
lean_inc_ref(v_fileMap_2940_);
lean_inc_ref(v_fileName_2939_);
v___y_2953_ = v___x_3004_;
v___y_2954_ = v___y_3003_;
v_fileName_2955_ = v_fileName_2939_;
v_fileMap_2956_ = v_fileMap_2940_;
v_currNamespace_2957_ = v_currNamespace_2942_;
v_openDecls_2958_ = v_openDecls_2943_;
v_initHeartbeats_2959_ = v_initHeartbeats_2944_;
v_maxHeartbeats_2960_ = v_maxHeartbeats_2945_;
v_quotContext_2961_ = v_quotContext_2946_;
v_currMacroScope_2962_ = v_currMacroScope_2947_;
v_cancelTk_x3f_2963_ = v_cancelTk_x3f_2948_;
v_inheritedTraceOptions_2964_ = v_inheritedTraceOptions_2949_;
v_currRecDepth_2965_ = v_currRecDepth_2934_;
v_ref_2966_ = v_ref_2935_;
v_suppressElabErrors_2967_ = v_suppressElabErrors_2936_;
v_checkDeprecated_2968_ = v_checkDeprecated_2937_;
v_isRecordingDeps_2969_ = v_isRecordingDeps_2938_;
v___y_2970_ = v_a_2929_;
goto v___jp_2952_;
}
else
{
v___y_2978_ = v___x_3004_;
v___y_2979_ = v___x_2951_;
v___y_2980_ = v___y_3003_;
goto v___jp_2977_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___boxed(lean_object* v_declName_3016_, lean_object* v_info_3017_, lean_object* v_name_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_){
_start:
{
lean_object* v_res_3024_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize(v_declName_3016_, v_info_3017_, v_name_3018_, v_a_3019_, v_a_3020_, v_a_3021_, v_a_3022_);
v_res_3024_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3024_, 0, _res.v0);
}
lean_dec(v_a_3022_);
lean_dec_ref(v_a_3021_);
lean_dec(v_a_3020_);
lean_dec_ref(v_a_3019_);
return v_res_3024_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1(lean_object* v_00_u03b1_3025_, lean_object* v_x_3026_, uint8_t v_when_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_){
_start:
{
return l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(v_x_3026_, v_when_3027_, v___y_3028_, v___y_3029_, v___y_3030_, v___y_3031_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___boxed(lean_object* v_00_u03b1_3035_, lean_object* v_x_3036_, lean_object* v_when_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_){
_start:
{
uint8_t v_when_boxed_3043_; lean_object* v_res_3044_; 
v_when_boxed_3043_ = lean_unbox(v_when_3037_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1(v_00_u03b1_3035_, v_x_3036_, v_when_boxed_3043_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_);
v_res_3044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3044_, 0, _res.v0);
}
lean_dec(v___y_3041_);
lean_dec_ref(v___y_3040_);
lean_dec(v___y_3039_);
lean_dec_ref(v___y_3038_);
return v_res_3044_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_3045_){
_start:
{
lean_object* v___x_3046_; 
v___x_3046_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3);
return v___x_3046_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1(lean_object* v_00_u03b1_3047_, lean_object* v_x_3048_, uint8_t v_isExporting_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(v_x_3048_, v_isExporting_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___boxed(lean_object* v_00_u03b1_3057_, lean_object* v_x_3058_, lean_object* v_isExporting_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_){
_start:
{
uint8_t v_isExporting_boxed_3065_; lean_object* v_res_3066_; 
v_isExporting_boxed_3065_ = lean_unbox(v_isExporting_3059_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1(v_00_u03b1_3057_, v_x_3058_, v_isExporting_boxed_3065_, v___y_3060_, v___y_3061_, v___y_3062_, v___y_3063_);
v_res_3066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3066_, 0, _res.v0);
}
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3061_);
lean_dec_ref(v___y_3060_);
return v_res_3066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_3067_){
_start:
{
lean_object* v___x_3068_; 
v___x_3068_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0);
return v___x_3068_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg(){
_start:
{
lean_object* v___x_3070_; 
v___x_3070_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0);
return v___x_3070_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v___dummy_3071_){
_start:
{
lean_object* v_res_3072_; 
v_res_3072_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg();
return v_res_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_3073_){
_start:
{
lean_object* v___x_3074_; 
v___x_3074_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0);
return v___x_3074_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq(lean_object* v_declName_3075_, lean_object* v_info_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_){
_start:
{
lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v_env_3084_; lean_object* v_declName_3085_; lean_object* v_declNames_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___y_3093_; uint8_t v___y_3094_; 
v___x_3082_ = lean_box(0);
v___x_3083_ = lean_st_ref_get(v_a_3080_);
v_env_3084_ = lean_ctor_get(v___x_3083_, 0);
lean_inc_ref(v_env_3084_);
lean_dec(v___x_3083_);
v_declName_3085_ = lean_ctor_get(v_info_3076_, 0);
v_declNames_3086_ = lean_ctor_get(v_info_3076_, 5);
v___x_3087_ = l_Lean_Meta_unfoldThmSuffix;
lean_inc(v_declName_3085_);
v___x_3088_ = l_Lean_Meta_mkEqLikeNameFor(v_env_3084_, v_declName_3085_, v___x_3087_);
v___x_3089_ = lean_unsigned_to_nat(0u);
v___x_3090_ = lean_array_get(v___x_3082_, v_declNames_3086_, v___x_3089_);
lean_inc_n(v___x_3088_, 2);
lean_inc(v_declName_3075_);
v___x_3091_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___boxed), 8, 3);
lean_closure_set(v___x_3091_, 0, v_declName_3075_);
lean_closure_set(v___x_3091_, 1, v_info_3076_);
lean_closure_set(v___x_3091_, 2, v___x_3088_);
v___x_3092_ = lean_alloc_closure((void*)(l_Lean_Meta_withEqnOptions___boxed), 8, 3);
lean_closure_set(v___x_3092_, 0, lean_box(0));
lean_closure_set(v___x_3092_, 1, v_declName_3075_);
lean_closure_set(v___x_3092_, 2, v___x_3091_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeConst(v___x_3090_, v___x_3088_, v___x_3092_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
v___y_3093_ = _res.v0;
v___y_3094_ = _res.v1;
}
if (v___y_3094_ == 0)
{
uint8_t v_tag_3095_; 
lean_dec(v___y_3093_);
v_tag_3095_ = 0;
struct lean_results_1 _res = {v___x_3088_, v_tag_3095_};
return _res;
}
else
{
uint8_t v_tag_3096_; 
lean_dec(v___x_3088_);
v_tag_3096_ = 1;
struct lean_results_1 _res = {v___y_3093_, v_tag_3096_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq___boxed(lean_object* v_declName_3097_, lean_object* v_info_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_){
_start:
{
lean_object* v_res_3104_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq(v_declName_3097_, v_info_3098_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_);
v_res_3104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3104_, 0, _res.v0);
}
lean_dec(v_a_3102_);
lean_dec_ref(v_a_3101_);
lean_dec(v_a_3100_);
lean_dec_ref(v_a_3099_);
return v_res_3104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f(lean_object* v_declName_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v___x_3111_; lean_object* v_env_3112_; lean_object* v___x_3113_; lean_object* v_toEnvExtension_3114_; lean_object* v_asyncMode_3115_; uint8_t v___x_3116_; lean_object* v___x_3117_; 
v___x_3111_ = lean_st_ref_get(v_a_3109_);
v_env_3112_ = lean_ctor_get(v___x_3111_, 0);
lean_inc_ref(v_env_3112_);
lean_dec(v___x_3111_);
v___x_3113_ = l_Lean_Elab_Structural_eqnInfoExt;
v_toEnvExtension_3114_ = lean_ctor_get(v___x_3113_, 0);
v_asyncMode_3115_ = lean_ctor_get(v_toEnvExtension_3114_, 2);
v___x_3116_ = 0;
lean_inc(v_declName_3105_);
v___x_3117_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_3113_, v_env_3112_, v_declName_3105_, v_asyncMode_3115_, v___x_3116_);
lean_dec_ref(v_env_3112_);
if (lean_obj_tag(v___x_3117_) == 1)
{
lean_object* v_val_3118_; lean_object* v___x_3120_; uint8_t v_isShared_3121_; uint8_t v_isSharedCheck_3129_; 
v_val_3118_ = lean_ctor_get(v___x_3117_, 0);
v_isSharedCheck_3129_ = !lean_is_exclusive(v___x_3117_);
if (v_isSharedCheck_3129_ == 0)
{
v___x_3120_ = v___x_3117_;
v_isShared_3121_ = v_isSharedCheck_3129_;
goto v_resetjp_3119_;
}
else
{
lean_inc(v_val_3118_);
lean_dec(v___x_3117_);
v___x_3120_ = lean_box(0);
v_isShared_3121_ = v_isSharedCheck_3129_;
goto v_resetjp_3119_;
}
v_resetjp_3119_:
{
lean_object* v___y_3122_; uint8_t v___y_3123_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq(v_declName_3105_, v_val_3118_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_);
v___y_3122_ = _res.v0;
v___y_3123_ = _res.v1;
}
if (v___y_3123_ == 0)
{
lean_object* v___x_3125_; 
if (v_isShared_3121_ == 0)
{
lean_ctor_set(v___x_3120_, 0, v___y_3122_);
v___x_3125_ = v___x_3120_;
goto v_reusejp_3124_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v___y_3122_);
v___x_3125_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3124_;
}
v_reusejp_3124_:
{
uint8_t v_tag_3126_; 
v_tag_3126_ = 0;
struct lean_results_1 _res = {v___x_3125_, v_tag_3126_};
return _res;
}
}
else
{
uint8_t v_tag_3128_; 
lean_del_object(v___x_3120_);
v_tag_3128_ = 1;
struct lean_results_1 _res = {v___y_3122_, v_tag_3128_};
return _res;
}
}
}
else
{
lean_object* v___x_3130_; uint8_t v_tag_3131_; 
lean_dec(v___x_3117_);
lean_dec(v_declName_3105_);
v___x_3130_ = lean_box(0);
v_tag_3131_ = 0;
struct lean_results_1 _res = {v___x_3130_, v_tag_3131_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f___boxed(lean_object* v_declName_3132_, lean_object* v_a_3133_, lean_object* v_a_3134_, lean_object* v_a_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_){
_start:
{
lean_object* v_res_3138_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f(v_declName_3132_, v_a_3133_, v_a_3134_, v_a_3135_, v_a_3136_);
v_res_3138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3138_, 0, _res.v0);
}
lean_dec(v_a_3136_);
lean_dec_ref(v_a_3135_);
lean_dec(v_a_3134_);
lean_dec_ref(v_a_3133_);
return v_res_3138_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; 
v___x_3196_ = lean_unsigned_to_nat(2295916746u);
v___x_3197_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_));
v___x_3198_ = l_Lean_Name_num___override(v___x_3197_, v___x_3196_);
return v___x_3198_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; 
v___x_3200_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_));
v___x_3201_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_);
v___x_3202_ = l_Lean_Name_str___override(v___x_3201_, v___x_3200_);
return v___x_3202_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; 
v___x_3204_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_));
v___x_3205_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_);
v___x_3206_ = l_Lean_Name_str___override(v___x_3205_, v___x_3204_);
return v___x_3206_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; 
v___x_3207_ = lean_unsigned_to_nat(2u);
v___x_3208_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_);
v___x_3209_ = l_Lean_Name_num___override(v___x_3208_, v___x_3207_);
return v___x_3209_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3211_; lean_object* v___y_3212_; uint8_t v___y_3213_; 
v___x_3211_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Meta_registerGetUnfoldEqnFn(v___x_3211_);
v___y_3212_ = _res.v0;
v___y_3213_ = _res.v1;
}
if (v___y_3213_ == 0)
{
lean_object* v___x_3214_; uint8_t v___x_3215_; lean_object* v___x_3216_; 
lean_dec(v___y_3212_);
v___x_3214_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
v___x_3215_ = 0;
v___x_3216_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3214_, v___x_3215_, v___x_3216_);
}
else
{
struct lean_results_1 _res = {v___y_3212_, v___y_3213_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2____boxed(lean_object* v_a_3219_){
_start:
{
lean_object* v_res_3220_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_();
v_res_3220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3220_, 0, _res.v0);
}
return v_res_3220_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_EqnsUtils(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_CasesOnStuckLHS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_CasesOnStuckLHS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Split(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_EqnsUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_CasesOnStuckLHS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_CasesOnStuckLHS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Structural_instInhabitedEqnInfo_default = _init_l_Lean_Elab_Structural_instInhabitedEqnInfo_default();
lean_mark_persistent(l_Lean_Elab_Structural_instInhabitedEqnInfo_default);
l_Lean_Elab_Structural_instInhabitedEqnInfo = _init_l_Lean_Elab_Structural_instInhabitedEqnInfo();
lean_mark_persistent(l_Lean_Elab_Structural_instInhabitedEqnInfo);
res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_Structural_eqnInfoExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_Structural_eqnInfoExt);
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_Structural_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_EqnsUtils(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_CasesOnStuckLHS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_CasesOnStuckLHS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Split(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_Structural_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_EqnsUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_CasesOnStuckLHS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_CasesOnStuckLHS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_Structural_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_Structural_Eqns(builtin);
}
#ifdef __cplusplus
}
#endif
