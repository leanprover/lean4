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
lean_object* l_Lean_Meta_ensureEqnReservedNamesAvailable(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint8_t l_Lean_Environment_hasExposedBody(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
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
lean_object* l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_Meta_delta_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_isBRecOnRecursor(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_define(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Elab_Eqns_tryURefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Eqns_tryContradiction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Eqns_simpMatch_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Eqns_simpIf_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_simpTargetStar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_casesOnStuckLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Meta_splitTarget_x3f(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_MVarId_intros(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Eqns_deltaLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_inferDefEqAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Meta_tactic_hygienic;
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* l_Lean_Meta_withEqnOptions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_registerGetUnfoldEqnFn(lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "goal not an equality"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "step:\n"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "goUnfold:\n"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "proving:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "failed to generate equational theorem for `"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_eqnInfoExt;
static lean_once_cell_t l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_registerEqnsInfo___closed__0;
static lean_once_cell_t l_Lean_Elab_Structural_registerEqnsInfo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_registerEqnsInfo___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_registerEqnsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_registerEqnsInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0(lean_object* v_k_18_, lean_object* v_b_19_, lean_object* v_c_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v___x_26_; 
lean_inc(v___y_24_);
lean_inc_ref(v___y_23_);
lean_inc(v___y_22_);
lean_inc_ref(v___y_21_);
v___x_26_ = lean_apply_7(v_k_18_, v_b_19_, v_c_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, lean_box(0));
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0___boxed(lean_object* v_k_27_, lean_object* v_b_28_, lean_object* v_c_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0(v_k_27_, v_b_28_, v_c_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
lean_dec(v___y_33_);
lean_dec_ref(v___y_32_);
lean_dec(v___y_31_);
lean_dec_ref(v___y_30_);
return v_res_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(lean_object* v_type_36_, lean_object* v_k_37_, uint8_t v_cleanupAnnotations_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v___f_44_; uint8_t v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___f_44_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_44_, 0, v_k_37_);
v___x_45_ = 0;
v___x_46_ = lean_box(0);
v___x_47_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_45_, v___x_46_, v_type_36_, v___f_44_, v_cleanupAnnotations_38_, v___x_45_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
if (lean_ptr_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_55_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
v_isSharedCheck_55_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_55_ == 0)
{
v___x_50_ = v___x_47_;
v_isShared_51_ = v_isSharedCheck_55_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_a_48_);
lean_dec(v___x_47_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_55_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v___x_53_; 
if (v_isShared_51_ == 0)
{
v___x_53_ = v___x_50_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v_a_48_);
v___x_53_ = v_reuseFailAlloc_54_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
return v___x_53_;
}
}
}
else
{
lean_object* v_a_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_63_; 
v_a_56_ = lean_ctor_get(v___x_47_, 0);
v_isSharedCheck_63_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_63_ == 0)
{
v___x_58_ = v___x_47_;
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_a_56_);
lean_dec(v___x_47_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_61_; 
if (v_isShared_59_ == 0)
{
v___x_61_ = v___x_58_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_a_56_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
return v___x_61_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___boxed(lean_object* v_type_64_, lean_object* v_k_65_, lean_object* v_cleanupAnnotations_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_72_; lean_object* v_res_73_; 
v_cleanupAnnotations_boxed_72_ = lean_unbox(v_cleanupAnnotations_66_);
v_res_73_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(v_type_64_, v_k_65_, v_cleanupAnnotations_boxed_72_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1(lean_object* v_00_u03b1_74_, lean_object* v_type_75_, lean_object* v_k_76_, uint8_t v_cleanupAnnotations_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(v_type_75_, v_k_76_, v_cleanupAnnotations_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___boxed(lean_object* v_00_u03b1_84_, lean_object* v_type_85_, lean_object* v_k_86_, lean_object* v_cleanupAnnotations_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_93_; lean_object* v_res_94_; 
v_cleanupAnnotations_boxed_93_ = lean_unbox(v_cleanupAnnotations_87_);
v_res_94_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1(v_00_u03b1_84_, v_type_85_, v_k_86_, v_cleanupAnnotations_boxed_93_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0(lean_object* v_xs_95_, lean_object* v_x_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_102_ = lean_array_get_size(v_xs_95_);
v___x_103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0___boxed(lean_object* v_xs_104_, lean_object* v_x_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__0(v_xs_104_, v_x_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec_ref(v_x_105_);
lean_dec_ref(v_xs_104_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1(lean_object* v_typeName_112_, lean_object* v_idx_113_, lean_object* v_xs_114_, lean_object* v_k_115_, lean_object* v_brecOnApp_116_, lean_object* v_x_117_, lean_object* v_c_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_124_ = l_Lean_mkProj(v_typeName_112_, v_idx_113_, v_c_118_);
v___x_125_ = l_Lean_mkAppN(v___x_124_, v_xs_114_);
lean_inc(v___y_122_);
lean_inc_ref(v___y_121_);
lean_inc(v___y_120_);
lean_inc_ref(v___y_119_);
v___x_126_ = lean_apply_8(v_k_115_, v_brecOnApp_116_, v_x_117_, v___x_125_, v___y_119_, v___y_120_, v___y_121_, v___y_122_, lean_box(0));
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1___boxed(lean_object* v_typeName_127_, lean_object* v_idx_128_, lean_object* v_xs_129_, lean_object* v_k_130_, lean_object* v_brecOnApp_131_, lean_object* v_x_132_, lean_object* v_c_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1(v_typeName_127_, v_idx_128_, v_xs_129_, v_k_130_, v_brecOnApp_131_, v_x_132_, v_c_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec_ref(v_xs_129_);
return v_res_139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2(lean_object* v___x_140_, lean_object* v_k_141_, lean_object* v___x_142_, lean_object* v_x_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = l_Subarray_copy___redArg(v___x_140_);
lean_inc_ref(v_x_143_);
v___x_150_ = l_Lean_mkAppN(v_x_143_, v___x_149_);
lean_dec_ref(v___x_149_);
lean_inc(v___y_147_);
lean_inc_ref(v___y_146_);
lean_inc(v___y_145_);
lean_inc_ref(v___y_144_);
v___x_151_ = lean_apply_8(v_k_141_, v___x_142_, v_x_143_, v___x_150_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, lean_box(0));
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2___boxed(lean_object* v___x_152_, lean_object* v_k_153_, lean_object* v___x_154_, lean_object* v_x_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2(v___x_152_, v_k_153_, v___x_154_, v_x_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_);
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0(lean_object* v_k_162_, lean_object* v_b_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
lean_object* v___x_169_; 
lean_inc(v___y_167_);
lean_inc_ref(v___y_166_);
lean_inc(v___y_165_);
lean_inc_ref(v___y_164_);
v___x_169_ = lean_apply_6(v_k_162_, v_b_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, lean_box(0));
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_k_170_, lean_object* v_b_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0(v_k_170_, v_b_171_, v___y_172_, v___y_173_, v___y_174_, v___y_175_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec(v___y_173_);
lean_dec_ref(v___y_172_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(lean_object* v_name_178_, uint8_t v_bi_179_, lean_object* v_type_180_, lean_object* v_k_181_, uint8_t v_kind_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v___f_188_; lean_object* v___x_189_; 
v___f_188_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_188_, 0, v_k_181_);
v___x_189_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_178_, v_bi_179_, v_type_180_, v___f_188_, v_kind_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
if (lean_ptr_tag(v___x_189_) == 0)
{
lean_object* v_a_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_197_; 
v_a_190_ = lean_ctor_get(v___x_189_, 0);
v_isSharedCheck_197_ = !lean_is_exclusive(v___x_189_);
if (v_isSharedCheck_197_ == 0)
{
v___x_192_ = v___x_189_;
v_isShared_193_ = v_isSharedCheck_197_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_a_190_);
lean_dec(v___x_189_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_197_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_195_; 
if (v_isShared_193_ == 0)
{
v___x_195_ = v___x_192_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_a_190_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
}
else
{
lean_object* v_a_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_205_; 
v_a_198_ = lean_ctor_get(v___x_189_, 0);
v_isSharedCheck_205_ = !lean_is_exclusive(v___x_189_);
if (v_isSharedCheck_205_ == 0)
{
v___x_200_ = v___x_189_;
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_a_198_);
lean_dec(v___x_189_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_203_; 
if (v_isShared_201_ == 0)
{
v___x_203_ = v___x_200_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_a_198_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg___boxed(lean_object* v_name_206_, lean_object* v_bi_207_, lean_object* v_type_208_, lean_object* v_k_209_, lean_object* v_kind_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
uint8_t v_bi_boxed_216_; uint8_t v_kind_boxed_217_; lean_object* v_res_218_; 
v_bi_boxed_216_ = lean_unbox(v_bi_207_);
v_kind_boxed_217_ = lean_unbox(v_kind_210_);
v_res_218_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(v_name_206_, v_bi_boxed_216_, v_type_208_, v_k_209_, v_kind_boxed_217_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(lean_object* v_name_219_, lean_object* v_type_220_, lean_object* v_k_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_){
_start:
{
uint8_t v___x_227_; uint8_t v___x_228_; lean_object* v___x_229_; 
v___x_227_ = 0;
v___x_228_ = 0;
v___x_229_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(v_name_219_, v___x_227_, v_type_220_, v_k_221_, v___x_228_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg___boxed(lean_object* v_name_230_, lean_object* v_type_231_, lean_object* v_k_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(v_name_230_, v_type_231_, v_k_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
lean_dec(v___y_236_);
lean_dec_ref(v___y_235_);
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(lean_object* v_msgData_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
lean_object* v___x_245_; lean_object* v_env_246_; uint8_t v___x_247_; lean_object* v_env_248_; lean_object* v___x_249_; lean_object* v_toCold_250_; lean_object* v_mctx_251_; lean_object* v_lctx_252_; lean_object* v_options_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_245_ = lean_st_ref_get(v___y_243_);
v_env_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc_ref(v_env_246_);
lean_dec(v___x_245_);
v___x_247_ = 0;
v_env_248_ = l_Lean_Environment_setRecordingDeps(v_env_246_, v___x_247_);
v___x_249_ = lean_st_ref_get(v___y_241_);
v_toCold_250_ = lean_ctor_get(v___y_242_, 0);
v_mctx_251_ = lean_ctor_get(v___x_249_, 0);
lean_inc_ref(v_mctx_251_);
lean_dec(v___x_249_);
v_lctx_252_ = lean_ctor_get(v___y_240_, 2);
v_options_253_ = lean_ctor_get(v_toCold_250_, 2);
lean_inc_ref(v_options_253_);
lean_inc_ref(v_lctx_252_);
v___x_254_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_254_, 0, v_env_248_);
lean_ctor_set(v___x_254_, 1, v_mctx_251_);
lean_ctor_set(v___x_254_, 2, v_lctx_252_);
lean_ctor_set(v___x_254_, 3, v_options_253_);
v___x_255_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
lean_ctor_set(v___x_255_, 1, v_msgData_239_);
v___x_256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_256_, 0, v___x_255_);
return v___x_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0___boxed(lean_object* v_msgData_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(v_msgData_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_);
lean_dec(v___y_261_);
lean_dec_ref(v___y_260_);
lean_dec(v___y_259_);
lean_dec_ref(v___y_258_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(lean_object* v_msg_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
lean_object* v_ref_270_; lean_object* v___x_271_; lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_280_; 
v_ref_270_ = lean_ctor_get(v___y_267_, 2);
v___x_271_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(v_msg_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v_a_272_ = lean_ctor_get(v___x_271_, 0);
v_isSharedCheck_280_ = !lean_is_exclusive(v___x_271_);
if (v_isSharedCheck_280_ == 0)
{
v___x_274_ = v___x_271_;
v_isShared_275_ = v_isSharedCheck_280_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_dec(v___x_271_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_280_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v___x_278_; 
lean_inc(v_ref_270_);
v___x_276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_276_, 0, v_ref_270_);
lean_ctor_set(v___x_276_, 1, v_a_272_);
if (v_isShared_275_ == 0)
{
lean_ctor_set_tag(v___x_274_, 1);
lean_ctor_set(v___x_274_, 0, v___x_276_);
v___x_278_ = v___x_274_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_276_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg___boxed(lean_object* v_msg_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v_msg_281_, v___y_282_, v___y_283_, v___y_284_, v___y_285_);
lean_dec(v___y_285_);
lean_dec_ref(v___y_284_);
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
return v_res_287_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1(void){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_289_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__0));
v___x_290_ = l_Lean_stringToMessageData(v___x_289_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(lean_object* v_e_297_, lean_object* v_k_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v___y_305_; lean_object* v___y_306_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v___f_313_; lean_object* v_f_315_; lean_object* v_xs_316_; lean_object* v___y_317_; lean_object* v___y_318_; lean_object* v___y_319_; lean_object* v___y_320_; lean_object* v___x_371_; uint8_t v___x_372_; 
v___f_313_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__2));
v___x_371_ = l_Lean_Expr_getAppFn(v_e_297_);
v___x_372_ = l_Lean_Expr_isApp(v_e_297_);
if (v___x_372_ == 0)
{
lean_object* v___x_373_; 
v___x_373_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5));
v_f_315_ = v___x_371_;
v_xs_316_ = v___x_373_;
v___y_317_ = v_a_299_;
v___y_318_ = v_a_300_;
v___y_319_ = v_a_301_;
v___y_320_ = v_a_302_;
goto v___jp_314_;
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_374_ = l_Lean_Expr_getAppNumArgs(v_e_297_);
v___x_375_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_374_, v_e_297_);
lean_dec(v___x_374_);
v_f_315_ = v___x_371_;
v_xs_316_ = v___x_375_;
v___y_317_ = v_a_299_;
v___y_318_ = v_a_300_;
v___y_319_ = v_a_301_;
v___y_320_ = v_a_302_;
goto v___jp_314_;
}
v___jp_304_:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_309_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__1);
v___x_310_ = l_Lean_indentExpr(v_e_297_);
v___x_311_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_311_, 0, v___x_309_);
lean_ctor_set(v___x_311_, 1, v___x_310_);
v___x_312_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_311_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
return v___x_312_;
}
v___jp_314_:
{
if (lean_ptr_tag(v_f_315_) == 11)
{
lean_object* v_typeName_321_; lean_object* v_idx_322_; lean_object* v_struct_323_; lean_object* v___f_324_; 
lean_dec_ref(v_e_297_);
v_typeName_321_ = lean_ctor_get(v_f_315_, 0);
lean_inc(v_typeName_321_);
v_idx_322_ = lean_ctor_get(v_f_315_, 1);
lean_inc(v_idx_322_);
v_struct_323_ = lean_ctor_get(v_f_315_, 2);
lean_inc_ref(v_struct_323_);
lean_dec_ref_known(v_f_315_, 3);
v___f_324_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__1___boxed), 12, 4);
lean_closure_set(v___f_324_, 0, v_typeName_321_);
lean_closure_set(v___f_324_, 1, v_idx_322_);
lean_closure_set(v___f_324_, 2, v_xs_316_);
lean_closure_set(v___f_324_, 3, v_k_298_);
v_e_297_ = v_struct_323_;
v_k_298_ = v___f_324_;
v_a_299_ = v___y_317_;
v_a_300_ = v___y_318_;
v_a_301_ = v___y_319_;
v_a_302_ = v___y_320_;
goto _start;
}
else
{
if (lean_ptr_tag(v_f_315_) == 4)
{
lean_object* v_declName_326_; lean_object* v___x_327_; lean_object* v_env_328_; uint8_t v___x_329_; 
v_declName_326_ = lean_ctor_get(v_f_315_, 0);
v___x_327_ = lean_st_ref_get(v___y_320_);
v_env_328_ = lean_ctor_get(v___x_327_, 0);
lean_inc_ref(v_env_328_);
lean_dec(v___x_327_);
lean_inc(v_declName_326_);
v___x_329_ = l_Lean_isBRecOnRecursor(v_env_328_, v_declName_326_);
lean_dec_ref(v_env_328_);
if (v___x_329_ == 0)
{
lean_dec_ref_known(v_f_315_, 2);
lean_dec_ref(v_xs_316_);
lean_dec_ref(v_k_298_);
v___y_305_ = v___y_317_;
v___y_306_ = v___y_318_;
v___y_307_ = v___y_319_;
v___y_308_ = v___y_320_;
goto v___jp_304_;
}
else
{
lean_object* v___x_330_; 
lean_inc_ref(v_f_315_);
v___x_330_ = lean_infer_type(v_f_315_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
if (lean_ptr_tag(v___x_330_) == 0)
{
lean_object* v_a_331_; uint8_t v___x_332_; lean_object* v___x_333_; 
v_a_331_ = lean_ctor_get(v___x_330_, 0);
lean_inc(v_a_331_);
lean_dec_ref_known(v___x_330_, 1);
v___x_332_ = 0;
v___x_333_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg(v_a_331_, v___f_313_, v___x_332_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
if (lean_ptr_tag(v___x_333_) == 0)
{
lean_object* v_a_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v_a_334_ = lean_ctor_get(v___x_333_, 0);
lean_inc(v_a_334_);
lean_dec_ref_known(v___x_333_, 1);
v___x_335_ = lean_array_get_size(v_xs_316_);
v___x_336_ = lean_nat_dec_le(v_a_334_, v___x_335_);
if (v___x_336_ == 0)
{
lean_dec(v_a_334_);
lean_dec_ref_known(v_f_315_, 2);
lean_dec_ref(v_xs_316_);
lean_dec_ref(v_k_298_);
v___y_305_ = v___y_317_;
v___y_306_ = v___y_318_;
v___y_307_ = v___y_319_;
v___y_308_ = v___y_320_;
goto v___jp_304_;
}
else
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___f_342_; lean_object* v___x_343_; 
lean_dec_ref(v_e_297_);
v___x_337_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_334_);
lean_inc_ref(v_xs_316_);
v___x_338_ = l_Array_toSubarray___redArg(v_xs_316_, v___x_337_, v_a_334_);
v___x_339_ = l_Subarray_copy___redArg(v___x_338_);
v___x_340_ = l_Lean_mkAppN(v_f_315_, v___x_339_);
lean_dec_ref(v___x_339_);
v___x_341_ = l_Array_toSubarray___redArg(v_xs_316_, v_a_334_, v___x_335_);
lean_inc_ref(v___x_340_);
v___f_342_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___lam__2___boxed), 9, 3);
lean_closure_set(v___f_342_, 0, v___x_341_);
lean_closure_set(v___f_342_, 1, v_k_298_);
lean_closure_set(v___f_342_, 2, v___x_340_);
v___x_343_ = lean_infer_type(v___x_340_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
if (lean_ptr_tag(v___x_343_) == 0)
{
lean_object* v_a_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v_a_344_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_a_344_);
lean_dec_ref_known(v___x_343_, 1);
v___x_345_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__4));
v___x_346_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(v___x_345_, v_a_344_, v___f_342_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
return v___x_346_;
}
else
{
lean_object* v_a_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_354_; 
lean_dec_ref(v___f_342_);
v_a_347_ = lean_ctor_get(v___x_343_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_354_ == 0)
{
v___x_349_ = v___x_343_;
v_isShared_350_ = v_isSharedCheck_354_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_a_347_);
lean_dec(v___x_343_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_354_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_352_; 
if (v_isShared_350_ == 0)
{
v___x_352_ = v___x_349_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_a_347_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
}
}
}
else
{
lean_object* v_a_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_362_; 
lean_dec_ref_known(v_f_315_, 2);
lean_dec_ref(v_xs_316_);
lean_dec_ref(v_k_298_);
lean_dec_ref(v_e_297_);
v_a_355_ = lean_ctor_get(v___x_333_, 0);
v_isSharedCheck_362_ = !lean_is_exclusive(v___x_333_);
if (v_isSharedCheck_362_ == 0)
{
v___x_357_ = v___x_333_;
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_a_355_);
lean_dec(v___x_333_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_360_; 
if (v_isShared_358_ == 0)
{
v___x_360_ = v___x_357_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v_a_355_);
v___x_360_ = v_reuseFailAlloc_361_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
return v___x_360_;
}
}
}
}
else
{
lean_object* v_a_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_370_; 
lean_dec_ref_known(v_f_315_, 2);
lean_dec_ref(v_xs_316_);
lean_dec_ref(v_k_298_);
lean_dec_ref(v_e_297_);
v_a_363_ = lean_ctor_get(v___x_330_, 0);
v_isSharedCheck_370_ = !lean_is_exclusive(v___x_330_);
if (v_isSharedCheck_370_ == 0)
{
v___x_365_ = v___x_330_;
v_isShared_366_ = v_isSharedCheck_370_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_a_363_);
lean_dec(v___x_330_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_370_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_368_; 
if (v_isShared_366_ == 0)
{
v___x_368_ = v___x_365_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_a_363_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
}
}
}
else
{
lean_dec_ref(v_xs_316_);
lean_dec_ref(v_f_315_);
lean_dec_ref(v_k_298_);
v___y_305_ = v___y_317_;
v___y_306_ = v___y_318_;
v___y_307_ = v___y_319_;
v___y_308_ = v___y_320_;
goto v___jp_304_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___boxed(lean_object* v_e_376_, lean_object* v_k_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(v_e_376_, v_k_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go(lean_object* v_00_u03b1_384_, lean_object* v_e_385_, lean_object* v_k_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(v_e_385_, v_k_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___boxed(lean_object* v_00_u03b1_393_, lean_object* v_e_394_, lean_object* v_k_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go(v_00_u03b1_393_, v_e_394_, v_k_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_);
lean_dec(v_a_399_);
lean_dec_ref(v_a_398_);
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0(lean_object* v_00_u03b1_402_, lean_object* v_msg_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v_msg_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___boxed(lean_object* v_00_u03b1_410_, lean_object* v_msg_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0(v_00_u03b1_410_, v_msg_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
lean_dec_ref(v___y_412_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3(lean_object* v_00_u03b1_418_, lean_object* v_name_419_, uint8_t v_bi_420_, lean_object* v_type_421_, lean_object* v_k_422_, uint8_t v_kind_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___redArg(v_name_419_, v_bi_420_, v_type_421_, v_k_422_, v_kind_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3___boxed(lean_object* v_00_u03b1_430_, lean_object* v_name_431_, lean_object* v_bi_432_, lean_object* v_type_433_, lean_object* v_k_434_, lean_object* v_kind_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_){
_start:
{
uint8_t v_bi_boxed_441_; uint8_t v_kind_boxed_442_; lean_object* v_res_443_; 
v_bi_boxed_441_ = lean_unbox(v_bi_432_);
v_kind_boxed_442_ = lean_unbox(v_kind_435_);
v_res_443_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2_spec__3(v_00_u03b1_430_, v_name_431_, v_bi_boxed_441_, v_type_433_, v_k_434_, v_kind_boxed_442_, v___y_436_, v___y_437_, v___y_438_, v___y_439_);
lean_dec(v___y_439_);
lean_dec_ref(v___y_438_);
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
return v_res_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2(lean_object* v_00_u03b1_444_, lean_object* v_name_445_, lean_object* v_type_446_, lean_object* v_k_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___redArg(v_name_445_, v_type_446_, v_k_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2___boxed(lean_object* v_00_u03b1_454_, lean_object* v_name_455_, lean_object* v_type_456_, lean_object* v_k_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__2(v_00_u03b1_454_, v_name_455_, v_type_456_, v_k_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0(lean_object* v___x_464_, uint8_t v___x_465_, lean_object* v_brecOnApp_466_, lean_object* v_x_467_, lean_object* v_c_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v___x_474_; 
v___x_474_ = l_Lean_Meta_mkEq(v_c_468_, v___x_464_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
if (lean_ptr_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v___x_479_; uint8_t v___x_480_; lean_object* v___x_481_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
lean_inc(v_a_475_);
lean_dec_ref_known(v___x_474_, 1);
v___x_476_ = lean_unsigned_to_nat(1u);
v___x_477_ = lean_mk_empty_array_with_capacity(v___x_476_);
v___x_478_ = lean_array_push(v___x_477_, v_x_467_);
v___x_479_ = 0;
v___x_480_ = 1;
v___x_481_ = l_Lean_Meta_mkLambdaFVars(v___x_478_, v_a_475_, v___x_479_, v___x_465_, v___x_479_, v___x_465_, v___x_480_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
lean_dec_ref(v___x_478_);
if (lean_ptr_tag(v___x_481_) == 0)
{
lean_object* v_a_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_490_; 
v_a_482_ = lean_ctor_get(v___x_481_, 0);
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_481_);
if (v_isSharedCheck_490_ == 0)
{
v___x_484_ = v___x_481_;
v_isShared_485_ = v_isSharedCheck_490_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_a_482_);
lean_dec(v___x_481_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_490_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___x_486_; lean_object* v___x_488_; 
v___x_486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_486_, 0, v_brecOnApp_466_);
lean_ctor_set(v___x_486_, 1, v_a_482_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 0, v___x_486_);
v___x_488_ = v___x_484_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v___x_486_);
v___x_488_ = v_reuseFailAlloc_489_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
return v___x_488_;
}
}
}
else
{
lean_object* v_a_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_498_; 
lean_dec_ref(v_brecOnApp_466_);
v_a_491_ = lean_ctor_get(v___x_481_, 0);
v_isSharedCheck_498_ = !lean_is_exclusive(v___x_481_);
if (v_isSharedCheck_498_ == 0)
{
v___x_493_ = v___x_481_;
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_a_491_);
lean_dec(v___x_481_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_496_; 
if (v_isShared_494_ == 0)
{
v___x_496_ = v___x_493_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_a_491_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
}
else
{
lean_object* v_a_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_506_; 
lean_dec_ref(v_x_467_);
lean_dec_ref(v_brecOnApp_466_);
v_a_499_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_506_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_506_ == 0)
{
v___x_501_ = v___x_474_;
v_isShared_502_ = v_isSharedCheck_506_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_a_499_);
lean_dec(v___x_474_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_506_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v___x_504_; 
if (v_isShared_502_ == 0)
{
v___x_504_ = v___x_501_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_a_499_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
return v___x_504_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0___boxed(lean_object* v___x_507_, lean_object* v___x_508_, lean_object* v_brecOnApp_509_, lean_object* v_x_510_, lean_object* v_c_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
uint8_t v___x_463__boxed_517_; lean_object* v_res_518_; 
v___x_463__boxed_517_ = lean_unbox(v___x_508_);
v_res_518_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0(v___x_507_, v___x_463__boxed_517_, v_brecOnApp_509_, v_x_510_, v_c_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
return v_res_518_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3(void){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__2));
v___x_524_ = l_Lean_stringToMessageData(v___x_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS(lean_object* v_goal_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_){
_start:
{
lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_531_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1));
v___x_532_ = lean_unsigned_to_nat(3u);
v___x_533_ = l_Lean_Expr_isAppOfArity(v_goal_525_, v___x_531_, v___x_532_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_534_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__3);
v___x_535_ = l_Lean_indentExpr(v_goal_525_);
v___x_536_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_534_);
lean_ctor_set(v___x_536_, 1, v___x_535_);
v___x_537_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_536_, v_a_526_, v_a_527_, v_a_528_, v_a_529_);
return v___x_537_;
}
else
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___f_542_; lean_object* v___x_543_; 
v___x_538_ = l_Lean_Expr_appFn_x21(v_goal_525_);
v___x_539_ = l_Lean_Expr_appArg_x21(v___x_538_);
lean_dec_ref(v___x_538_);
v___x_540_ = l_Lean_Expr_appArg_x21(v_goal_525_);
lean_dec_ref(v_goal_525_);
v___x_541_ = lean_box(v___x_533_);
v___f_542_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___lam__0___boxed), 10, 2);
lean_closure_set(v___f_542_, 0, v___x_540_);
lean_closure_set(v___f_542_, 1, v___x_541_);
v___x_543_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg(v___x_539_, v___f_542_, v_a_526_, v_a_527_, v_a_528_, v_a_529_);
return v___x_543_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___boxed(lean_object* v_goal_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS(v_goal_544_, v_a_545_, v_a_546_, v_a_547_, v_a_548_);
lean_dec(v_a_548_);
lean_dec_ref(v_a_547_);
lean_dec(v_a_546_);
lean_dec_ref(v_a_545_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(lean_object* v_mvarId_551_, lean_object* v_x_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_551_, v_x_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_);
if (lean_ptr_tag(v___x_558_) == 0)
{
lean_object* v_a_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_566_; 
v_a_559_ = lean_ctor_get(v___x_558_, 0);
v_isSharedCheck_566_ = !lean_is_exclusive(v___x_558_);
if (v_isSharedCheck_566_ == 0)
{
v___x_561_ = v___x_558_;
v_isShared_562_ = v_isSharedCheck_566_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_a_559_);
lean_dec(v___x_558_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_566_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_564_; 
if (v_isShared_562_ == 0)
{
v___x_564_ = v___x_561_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v_a_559_);
v___x_564_ = v_reuseFailAlloc_565_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
return v___x_564_;
}
}
}
else
{
lean_object* v_a_567_; lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_574_; 
v_a_567_ = lean_ctor_get(v___x_558_, 0);
v_isSharedCheck_574_ = !lean_is_exclusive(v___x_558_);
if (v_isSharedCheck_574_ == 0)
{
v___x_569_ = v___x_558_;
v_isShared_570_ = v_isSharedCheck_574_;
goto v_resetjp_568_;
}
else
{
lean_inc(v_a_567_);
lean_dec(v___x_558_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_574_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
lean_object* v___x_572_; 
if (v_isShared_570_ == 0)
{
v___x_572_ = v___x_569_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_a_567_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_575_, lean_object* v_x_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
lean_object* v_res_582_; 
v_res_582_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_575_, v_x_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0(lean_object* v_00_u03b1_583_, lean_object* v_mvarId_584_, lean_object* v_x_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_584_, v_x_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___boxed(lean_object* v_00_u03b1_592_, lean_object* v_mvarId_593_, lean_object* v_x_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_){
_start:
{
lean_object* v_res_600_; 
v_res_600_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0(v_00_u03b1_592_, v_mvarId_593_, v_x_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_);
lean_dec(v___y_598_);
lean_dec_ref(v___y_597_);
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
return v_res_600_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0(lean_object* v_declName_601_, lean_object* v_x_602_){
_start:
{
uint8_t v___x_603_; 
v___x_603_ = lean_name_eq(v_x_602_, v_declName_601_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0___boxed(lean_object* v_declName_604_, lean_object* v_x_605_){
_start:
{
uint8_t v_res_606_; lean_object* v_r_607_; 
v_res_606_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0(v_declName_604_, v_x_605_);
lean_dec(v_x_605_);
lean_dec(v_declName_604_);
v_r_607_ = lean_box(v_res_606_);
return v_r_607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1(lean_object* v_mvarId_608_, lean_object* v___f_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
lean_object* v___x_615_; 
lean_inc(v_mvarId_608_);
v___x_615_ = l_Lean_MVarId_getType_x27(v_mvarId_608_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
if (lean_ptr_tag(v___x_615_) == 0)
{
lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_685_; 
v_a_616_ = lean_ctor_get(v___x_615_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_615_);
if (v_isSharedCheck_685_ == 0)
{
v___x_618_ = v___x_615_;
v_isShared_619_ = v_isSharedCheck_685_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_dec(v___x_615_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_685_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_620_; lean_object* v___x_621_; uint8_t v___x_622_; 
v___x_620_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1));
v___x_621_ = lean_unsigned_to_nat(3u);
v___x_622_ = l_Lean_Expr_isAppOfArity(v_a_616_, v___x_620_, v___x_621_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; lean_object* v___x_625_; 
lean_dec(v_a_616_);
lean_dec_ref(v___f_609_);
lean_dec(v_mvarId_608_);
v___x_623_ = lean_box(0);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 0, v___x_623_);
v___x_625_ = v___x_618_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v___x_623_);
v___x_625_ = v_reuseFailAlloc_626_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
return v___x_625_;
}
}
else
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; uint8_t v___x_631_; lean_object* v___x_632_; 
lean_del_object(v___x_618_);
v___x_627_ = l_Lean_Expr_appFn_x21(v_a_616_);
v___x_628_ = l_Lean_Expr_appArg_x21(v___x_627_);
lean_dec_ref(v___x_627_);
v___x_629_ = l_Lean_Expr_appArg_x21(v_a_616_);
lean_dec(v_a_616_);
v___x_630_ = l_Lean_Expr_consumeMData(v___x_629_);
lean_dec_ref(v___x_629_);
v___x_631_ = 0;
v___x_632_ = l_Lean_Meta_delta_x3f(v___x_630_, v___f_609_, v___x_631_, v___y_612_, v___y_613_);
lean_dec_ref(v___x_630_);
if (lean_ptr_tag(v___x_632_) == 0)
{
lean_object* v_a_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_676_; 
v_a_633_ = lean_ctor_get(v___x_632_, 0);
v_isSharedCheck_676_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_676_ == 0)
{
v___x_635_ = v___x_632_;
v_isShared_636_ = v_isSharedCheck_676_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_a_633_);
lean_dec(v___x_632_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_676_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
if (lean_obj_tag(v_a_633_) == 1)
{
lean_object* v_val_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_671_; 
lean_del_object(v___x_635_);
v_val_637_ = lean_ctor_get(v_a_633_, 0);
v_isSharedCheck_671_ = !lean_is_exclusive(v_a_633_);
if (v_isSharedCheck_671_ == 0)
{
v___x_639_ = v_a_633_;
v_isShared_640_ = v_isSharedCheck_671_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_val_637_);
lean_dec(v_a_633_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_671_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; 
v___x_641_ = l_Lean_Meta_mkEq(v___x_628_, v_val_637_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
if (lean_ptr_tag(v___x_641_) == 0)
{
lean_object* v_a_642_; lean_object* v___x_643_; 
v_a_642_ = lean_ctor_get(v___x_641_, 0);
lean_inc(v_a_642_);
lean_dec_ref_known(v___x_641_, 1);
v___x_643_ = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_608_, v_a_642_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
if (lean_ptr_tag(v___x_643_) == 0)
{
lean_object* v_a_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_654_; 
v_a_644_ = lean_ctor_get(v___x_643_, 0);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_643_);
if (v_isSharedCheck_654_ == 0)
{
v___x_646_ = v___x_643_;
v_isShared_647_ = v_isSharedCheck_654_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_a_644_);
lean_dec(v___x_643_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_654_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_649_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v_a_644_);
v___x_649_ = v___x_639_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_a_644_);
v___x_649_ = v_reuseFailAlloc_653_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
lean_object* v___x_651_; 
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 0, v___x_649_);
v___x_651_ = v___x_646_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
}
else
{
lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_662_; 
lean_del_object(v___x_639_);
v_a_655_ = lean_ctor_get(v___x_643_, 0);
v_isSharedCheck_662_ = !lean_is_exclusive(v___x_643_);
if (v_isSharedCheck_662_ == 0)
{
v___x_657_ = v___x_643_;
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_dec(v___x_643_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_660_; 
if (v_isShared_658_ == 0)
{
v___x_660_ = v___x_657_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_a_655_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
else
{
lean_object* v_a_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_670_; 
lean_del_object(v___x_639_);
lean_dec(v_mvarId_608_);
v_a_663_ = lean_ctor_get(v___x_641_, 0);
v_isSharedCheck_670_ = !lean_is_exclusive(v___x_641_);
if (v_isSharedCheck_670_ == 0)
{
v___x_665_ = v___x_641_;
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_a_663_);
lean_dec(v___x_641_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_668_; 
if (v_isShared_666_ == 0)
{
v___x_668_ = v___x_665_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_a_663_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
}
}
}
else
{
lean_object* v___x_672_; lean_object* v___x_674_; 
lean_dec(v_a_633_);
lean_dec_ref(v___x_628_);
lean_dec(v_mvarId_608_);
v___x_672_ = lean_box(0);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 0, v___x_672_);
v___x_674_ = v___x_635_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_672_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
}
}
else
{
lean_object* v_a_677_; lean_object* v___x_679_; uint8_t v_isShared_680_; uint8_t v_isSharedCheck_684_; 
lean_dec_ref(v___x_628_);
lean_dec(v_mvarId_608_);
v_a_677_ = lean_ctor_get(v___x_632_, 0);
v_isSharedCheck_684_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_684_ == 0)
{
v___x_679_ = v___x_632_;
v_isShared_680_ = v_isSharedCheck_684_;
goto v_resetjp_678_;
}
else
{
lean_inc(v_a_677_);
lean_dec(v___x_632_);
v___x_679_ = lean_box(0);
v_isShared_680_ = v_isSharedCheck_684_;
goto v_resetjp_678_;
}
v_resetjp_678_:
{
lean_object* v___x_682_; 
if (v_isShared_680_ == 0)
{
v___x_682_ = v___x_679_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_a_677_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
}
}
}
}
else
{
lean_object* v_a_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_693_; 
lean_dec_ref(v___f_609_);
lean_dec(v_mvarId_608_);
v_a_686_ = lean_ctor_get(v___x_615_, 0);
v_isSharedCheck_693_ = !lean_is_exclusive(v___x_615_);
if (v_isSharedCheck_693_ == 0)
{
v___x_688_ = v___x_615_;
v_isShared_689_ = v_isSharedCheck_693_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_a_686_);
lean_dec(v___x_615_);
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
lean_ctor_set(v_reuseFailAlloc_692_, 0, v_a_686_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1___boxed(lean_object* v_mvarId_694_, lean_object* v___f_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1(v_mvarId_694_, v___f_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_);
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
lean_dec(v___y_697_);
lean_dec_ref(v___y_696_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(lean_object* v_mvarId_702_, lean_object* v_declName_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_){
_start:
{
lean_object* v___f_709_; lean_object* v___f_710_; lean_object* v___x_711_; 
v___f_709_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__0___boxed), 2, 1);
lean_closure_set(v___f_709_, 0, v_declName_703_);
lean_inc(v_mvarId_702_);
v___f_710_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___lam__1___boxed), 7, 2);
lean_closure_set(v___f_710_, 0, v_mvarId_702_);
lean_closure_set(v___f_710_, 1, v___f_709_);
v___x_711_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_702_, v___f_710_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f___boxed(lean_object* v_mvarId_712_, lean_object* v_declName_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_712_, v_declName_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_);
lean_dec(v_a_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
return v_res_719_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_720_ = lean_unsigned_to_nat(32u);
v___x_721_ = lean_mk_empty_array_with_capacity(v___x_720_);
v___x_722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
return v___x_722_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1(void){
_start:
{
size_t v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_723_ = ((size_t)5ULL);
v___x_724_ = lean_unsigned_to_nat(0u);
v___x_725_ = lean_unsigned_to_nat(32u);
v___x_726_ = lean_mk_empty_array_with_capacity(v___x_725_);
v___x_727_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__0);
v___x_728_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_728_, 0, v___x_727_);
lean_ctor_set(v___x_728_, 1, v___x_726_);
lean_ctor_set(v___x_728_, 2, v___x_724_);
lean_ctor_set(v___x_728_, 3, v___x_724_);
lean_ctor_set_usize(v___x_728_, 4, v___x_723_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(lean_object* v___y_729_){
_start:
{
lean_object* v___x_731_; lean_object* v_traceState_732_; lean_object* v_traces_733_; lean_object* v___x_734_; lean_object* v_traceState_735_; lean_object* v_env_736_; lean_object* v_nextMacroScope_737_; lean_object* v_ngen_738_; lean_object* v_auxDeclNGen_739_; lean_object* v_cache_740_; lean_object* v_recordedDeps_741_; lean_object* v_messages_742_; lean_object* v_infoState_743_; lean_object* v_snapshotTasks_744_; lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_763_; 
v___x_731_ = lean_st_ref_get(v___y_729_);
v_traceState_732_ = lean_ctor_get(v___x_731_, 4);
lean_inc_ref(v_traceState_732_);
lean_dec(v___x_731_);
v_traces_733_ = lean_ctor_get(v_traceState_732_, 0);
lean_inc_ref(v_traces_733_);
lean_dec_ref(v_traceState_732_);
v___x_734_ = lean_st_ref_take(v___y_729_);
v_traceState_735_ = lean_ctor_get(v___x_734_, 4);
v_env_736_ = lean_ctor_get(v___x_734_, 0);
v_nextMacroScope_737_ = lean_ctor_get(v___x_734_, 1);
v_ngen_738_ = lean_ctor_get(v___x_734_, 2);
v_auxDeclNGen_739_ = lean_ctor_get(v___x_734_, 3);
v_cache_740_ = lean_ctor_get(v___x_734_, 5);
v_recordedDeps_741_ = lean_ctor_get(v___x_734_, 6);
v_messages_742_ = lean_ctor_get(v___x_734_, 7);
v_infoState_743_ = lean_ctor_get(v___x_734_, 8);
v_snapshotTasks_744_ = lean_ctor_get(v___x_734_, 9);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_734_);
if (v_isSharedCheck_763_ == 0)
{
v___x_746_ = v___x_734_;
v_isShared_747_ = v_isSharedCheck_763_;
goto v_resetjp_745_;
}
else
{
lean_inc(v_snapshotTasks_744_);
lean_inc(v_infoState_743_);
lean_inc(v_messages_742_);
lean_inc(v_recordedDeps_741_);
lean_inc(v_cache_740_);
lean_inc(v_traceState_735_);
lean_inc(v_auxDeclNGen_739_);
lean_inc(v_ngen_738_);
lean_inc(v_nextMacroScope_737_);
lean_inc(v_env_736_);
lean_dec(v___x_734_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_763_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
uint64_t v_tid_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_761_; 
v_tid_748_ = lean_ctor_get_uint64(v_traceState_735_, sizeof(void*)*1);
v_isSharedCheck_761_ = !lean_is_exclusive(v_traceState_735_);
if (v_isSharedCheck_761_ == 0)
{
lean_object* v_unused_762_; 
v_unused_762_ = lean_ctor_get(v_traceState_735_, 0);
lean_dec(v_unused_762_);
v___x_750_ = v_traceState_735_;
v_isShared_751_ = v_isSharedCheck_761_;
goto v_resetjp_749_;
}
else
{
lean_dec(v_traceState_735_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_761_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_752_; lean_object* v___x_754_; 
v___x_752_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___closed__1);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 0, v___x_752_);
v___x_754_ = v___x_750_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_752_);
lean_ctor_set_uint64(v_reuseFailAlloc_760_, sizeof(void*)*1, v_tid_748_);
v___x_754_ = v_reuseFailAlloc_760_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
lean_object* v___x_756_; 
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 4, v___x_754_);
v___x_756_ = v___x_746_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_env_736_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_nextMacroScope_737_);
lean_ctor_set(v_reuseFailAlloc_759_, 2, v_ngen_738_);
lean_ctor_set(v_reuseFailAlloc_759_, 3, v_auxDeclNGen_739_);
lean_ctor_set(v_reuseFailAlloc_759_, 4, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_759_, 5, v_cache_740_);
lean_ctor_set(v_reuseFailAlloc_759_, 6, v_recordedDeps_741_);
lean_ctor_set(v_reuseFailAlloc_759_, 7, v_messages_742_);
lean_ctor_set(v_reuseFailAlloc_759_, 8, v_infoState_743_);
lean_ctor_set(v_reuseFailAlloc_759_, 9, v_snapshotTasks_744_);
v___x_756_ = v_reuseFailAlloc_759_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_757_ = lean_st_ref_put(v___y_729_, v___x_756_);
v___x_758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_758_, 0, v_traces_733_);
return v___x_758_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg___boxed(lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v___y_764_);
lean_dec(v___y_764_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3(lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v___y_770_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___boxed(lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3(v___y_773_, v___y_774_, v___y_775_, v___y_776_);
lean_dec(v___y_776_);
lean_dec_ref(v___y_775_);
lean_dec(v___y_774_);
lean_dec_ref(v___y_773_);
return v_res_778_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(lean_object* v_opts_779_, lean_object* v_opt_780_){
_start:
{
lean_object* v_name_781_; lean_object* v_defValue_782_; lean_object* v_map_783_; lean_object* v___x_784_; 
v_name_781_ = lean_ctor_get(v_opt_780_, 0);
v_defValue_782_ = lean_ctor_get(v_opt_780_, 1);
v_map_783_ = lean_ctor_get(v_opts_779_, 0);
v___x_784_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_783_, v_name_781_);
if (!lean_is_scalar(v___x_784_))
{
lean_object* v_val_786_; 
v_val_786_ = lean_ctor_get(v___x_784_, 0);
lean_inc(v_val_786_);
lean_dec_ref_known(v___x_784_, 1);
if (lean_obj_tag(v_val_786_) == 1)
{
uint8_t v_v_787_; 
v_v_787_ = lean_ctor_get_uint8(v_val_786_, 0);
lean_dec_ref_known(v_val_786_, 0);
return v_v_787_;
}
else
{
uint8_t v___x_788_; 
lean_dec(v_val_786_);
v___x_788_ = lean_unbox(v_defValue_782_);
return v___x_788_;
}
}
else
{
uint8_t v___x_785_; 
v___x_785_ = lean_unbox(v_defValue_782_);
return v___x_785_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4___boxed(lean_object* v_opts_789_, lean_object* v_opt_790_){
_start:
{
uint8_t v_res_791_; lean_object* v_r_792_; 
v_res_791_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_789_, v_opt_790_);
lean_dec_ref(v_opt_790_);
lean_dec_ref(v_opts_789_);
v_r_792_ = lean_box(v_res_791_);
return v_r_792_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1(void){
_start:
{
lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_794_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__0));
v___x_795_ = l_Lean_stringToMessageData(v___x_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0(lean_object* v_mvarId_796_, lean_object* v_x_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_803_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___closed__1);
v___x_804_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_804_, 0, v_mvarId_796_);
v___x_805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_805_, 0, v___x_803_);
lean_ctor_set(v___x_805_, 1, v___x_804_);
v___x_806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___boxed(lean_object* v_mvarId_807_, lean_object* v_x_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v_res_814_; 
v_res_814_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0(v_mvarId_807_, v_x_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec_ref(v_x_808_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(lean_object* v_____r_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = lean_box(0);
v___x_822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_822_, 0, v___x_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1___boxed(lean_object* v_____r_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v_____r_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_);
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(lean_object* v_cls_833_, lean_object* v_msg_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
lean_object* v_ref_840_; lean_object* v___x_841_; lean_object* v_a_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_887_; 
v_ref_840_ = lean_ctor_get(v___y_837_, 2);
v___x_841_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(v_msg_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
v_a_842_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_887_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_887_ == 0)
{
v___x_844_ = v___x_841_;
v_isShared_845_ = v_isSharedCheck_887_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_a_842_);
lean_dec(v___x_841_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_887_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_846_; lean_object* v_traceState_847_; lean_object* v_env_848_; lean_object* v_nextMacroScope_849_; lean_object* v_ngen_850_; lean_object* v_auxDeclNGen_851_; lean_object* v_cache_852_; lean_object* v_recordedDeps_853_; lean_object* v_messages_854_; lean_object* v_infoState_855_; lean_object* v_snapshotTasks_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_886_; 
v___x_846_ = lean_st_ref_take(v___y_838_);
v_traceState_847_ = lean_ctor_get(v___x_846_, 4);
v_env_848_ = lean_ctor_get(v___x_846_, 0);
v_nextMacroScope_849_ = lean_ctor_get(v___x_846_, 1);
v_ngen_850_ = lean_ctor_get(v___x_846_, 2);
v_auxDeclNGen_851_ = lean_ctor_get(v___x_846_, 3);
v_cache_852_ = lean_ctor_get(v___x_846_, 5);
v_recordedDeps_853_ = lean_ctor_get(v___x_846_, 6);
v_messages_854_ = lean_ctor_get(v___x_846_, 7);
v_infoState_855_ = lean_ctor_get(v___x_846_, 8);
v_snapshotTasks_856_ = lean_ctor_get(v___x_846_, 9);
v_isSharedCheck_886_ = !lean_is_exclusive(v___x_846_);
if (v_isSharedCheck_886_ == 0)
{
v___x_858_ = v___x_846_;
v_isShared_859_ = v_isSharedCheck_886_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_snapshotTasks_856_);
lean_inc(v_infoState_855_);
lean_inc(v_messages_854_);
lean_inc(v_recordedDeps_853_);
lean_inc(v_cache_852_);
lean_inc(v_traceState_847_);
lean_inc(v_auxDeclNGen_851_);
lean_inc(v_ngen_850_);
lean_inc(v_nextMacroScope_849_);
lean_inc(v_env_848_);
lean_dec(v___x_846_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_886_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
uint64_t v_tid_860_; lean_object* v_traces_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_885_; 
v_tid_860_ = lean_ctor_get_uint64(v_traceState_847_, sizeof(void*)*1);
v_traces_861_ = lean_ctor_get(v_traceState_847_, 0);
v_isSharedCheck_885_ = !lean_is_exclusive(v_traceState_847_);
if (v_isSharedCheck_885_ == 0)
{
v___x_863_ = v_traceState_847_;
v_isShared_864_ = v_isSharedCheck_885_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_traces_861_);
lean_dec(v_traceState_847_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_885_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v___x_865_; lean_object* v___x_866_; double v___x_867_; uint8_t v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_876_; 
v___x_865_ = lean_box(0);
v___x_866_ = lean_box(0);
v___x_867_ = lean_float_of_bits(0ULL);
v___x_868_ = 0;
v___x_869_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0));
v___x_870_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_870_, 0, v_cls_833_);
lean_ctor_set(v___x_870_, 1, v___x_866_);
lean_ctor_set(v___x_870_, 2, v___x_869_);
lean_ctor_set_float(v___x_870_, sizeof(void*)*3, v___x_867_);
lean_ctor_set_float(v___x_870_, sizeof(void*)*3 + 8, v___x_867_);
lean_ctor_set_uint8(v___x_870_, sizeof(void*)*3 + 16, v___x_868_);
v___x_871_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__1));
v___x_872_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_872_, 0, v___x_870_);
lean_ctor_set(v___x_872_, 1, v_a_842_);
lean_ctor_set(v___x_872_, 2, v___x_871_);
lean_inc(v_ref_840_);
v___x_873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_873_, 0, v_ref_840_);
lean_ctor_set(v___x_873_, 1, v___x_872_);
v___x_874_ = l_Lean_PersistentArray_push___redArg(v_traces_861_, v___x_873_);
if (v_isShared_864_ == 0)
{
lean_ctor_set(v___x_863_, 0, v___x_874_);
v___x_876_ = v___x_863_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v___x_874_);
lean_ctor_set_uint64(v_reuseFailAlloc_884_, sizeof(void*)*1, v_tid_860_);
v___x_876_ = v_reuseFailAlloc_884_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
lean_object* v___x_878_; 
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 4, v___x_876_);
v___x_878_ = v___x_858_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_env_848_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_nextMacroScope_849_);
lean_ctor_set(v_reuseFailAlloc_883_, 2, v_ngen_850_);
lean_ctor_set(v_reuseFailAlloc_883_, 3, v_auxDeclNGen_851_);
lean_ctor_set(v_reuseFailAlloc_883_, 4, v___x_876_);
lean_ctor_set(v_reuseFailAlloc_883_, 5, v_cache_852_);
lean_ctor_set(v_reuseFailAlloc_883_, 6, v_recordedDeps_853_);
lean_ctor_set(v_reuseFailAlloc_883_, 7, v_messages_854_);
lean_ctor_set(v_reuseFailAlloc_883_, 8, v_infoState_855_);
lean_ctor_set(v_reuseFailAlloc_883_, 9, v_snapshotTasks_856_);
v___x_878_ = v_reuseFailAlloc_883_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
lean_object* v___x_879_; lean_object* v___x_881_; 
v___x_879_ = lean_st_ref_put(v___y_838_, v___x_878_);
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 0, v___x_865_);
v___x_881_ = v___x_844_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_865_);
v___x_881_ = v_reuseFailAlloc_882_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
return v___x_881_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___boxed(lean_object* v_cls_888_, lean_object* v_msg_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_){
_start:
{
lean_object* v_res_895_; 
v_res_895_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_888_, v_msg_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_);
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(lean_object* v_opts_896_, lean_object* v_opt_897_){
_start:
{
lean_object* v_name_898_; lean_object* v_defValue_899_; lean_object* v_map_900_; lean_object* v___x_901_; 
v_name_898_ = lean_ctor_get(v_opt_897_, 0);
v_defValue_899_ = lean_ctor_get(v_opt_897_, 1);
v_map_900_ = lean_ctor_get(v_opts_896_, 0);
v___x_901_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_900_, v_name_898_);
if (!lean_is_scalar(v___x_901_))
{
lean_object* v_val_902_; 
v_val_902_ = lean_ctor_get(v___x_901_, 0);
lean_inc(v_val_902_);
lean_dec_ref_known(v___x_901_, 1);
if (lean_obj_tag(v_val_902_) == 3)
{
lean_object* v_v_903_; 
v_v_903_ = lean_ctor_get(v_val_902_, 0);
lean_inc(v_v_903_);
lean_dec_ref_known(v_val_902_, 1);
return v_v_903_;
}
else
{
lean_dec(v_val_902_);
lean_inc(v_defValue_899_);
return v_defValue_899_;
}
}
else
{
lean_inc(v_defValue_899_);
return v_defValue_899_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8___boxed(lean_object* v_opts_904_, lean_object* v_opt_905_){
_start:
{
lean_object* v_res_906_; 
v_res_906_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_904_, v_opt_905_);
lean_dec_ref(v_opt_905_);
lean_dec_ref(v_opts_904_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6(size_t v_sz_907_, size_t v_i_908_, lean_object* v_bs_909_){
_start:
{
uint8_t v___x_910_; 
v___x_910_ = lean_usize_dec_lt(v_i_908_, v_sz_907_);
if (v___x_910_ == 0)
{
return v_bs_909_;
}
else
{
lean_object* v_v_911_; lean_object* v_msg_912_; lean_object* v___x_913_; lean_object* v_bs_x27_914_; size_t v___x_915_; size_t v___x_916_; lean_object* v___x_917_; 
v_v_911_ = lean_array_uget_borrowed(v_bs_909_, v_i_908_);
v_msg_912_ = lean_ctor_get(v_v_911_, 1);
lean_inc_ref(v_msg_912_);
v___x_913_ = lean_unsigned_to_nat(0u);
v_bs_x27_914_ = lean_array_uset(v_bs_909_, v_i_908_, v___x_913_);
v___x_915_ = ((size_t)1ULL);
v___x_916_ = lean_usize_add(v_i_908_, v___x_915_);
v___x_917_ = lean_array_uset(v_bs_x27_914_, v_i_908_, v_msg_912_);
v_i_908_ = v___x_916_;
v_bs_909_ = v___x_917_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6___boxed(lean_object* v_sz_919_, lean_object* v_i_920_, lean_object* v_bs_921_){
_start:
{
size_t v_sz_boxed_922_; size_t v_i_boxed_923_; lean_object* v_res_924_; 
v_sz_boxed_922_ = lean_unbox_usize(v_sz_919_);
lean_dec(v_sz_919_);
v_i_boxed_923_ = lean_unbox_usize(v_i_920_);
lean_dec(v_i_920_);
v_res_924_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6(v_sz_boxed_922_, v_i_boxed_923_, v_bs_921_);
return v_res_924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(lean_object* v_oldTraces_925_, lean_object* v_data_926_, lean_object* v_ref_927_, lean_object* v_msg_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
lean_object* v_toCold_934_; lean_object* v_currRecDepth_935_; lean_object* v_ref_936_; uint16_t v_optionFlags_937_; uint8_t v_suppressElabErrors_938_; uint8_t v_checkDeprecated_939_; uint8_t v_isRecordingDeps_940_; lean_object* v_ref_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v_traceState_944_; lean_object* v_traces_945_; lean_object* v___x_946_; size_t v_sz_947_; size_t v___x_948_; lean_object* v___x_949_; lean_object* v_msg_950_; lean_object* v___x_951_; lean_object* v_a_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_990_; 
v_toCold_934_ = lean_ctor_get(v___y_931_, 0);
v_currRecDepth_935_ = lean_ctor_get(v___y_931_, 1);
v_ref_936_ = lean_ctor_get(v___y_931_, 2);
v_optionFlags_937_ = lean_ctor_get_uint16(v___y_931_, sizeof(void*)*3);
v_suppressElabErrors_938_ = lean_ctor_get_uint8(v___y_931_, sizeof(void*)*3 + 2);
v_checkDeprecated_939_ = lean_ctor_get_uint8(v___y_931_, sizeof(void*)*3 + 3);
v_isRecordingDeps_940_ = lean_ctor_get_uint8(v___y_931_, sizeof(void*)*3 + 4);
v_ref_941_ = l_Lean_replaceRef(v_ref_927_, v_ref_936_);
lean_inc(v_currRecDepth_935_);
lean_inc_ref(v_toCold_934_);
v___x_942_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_942_, 0, v_toCold_934_);
lean_ctor_set(v___x_942_, 1, v_currRecDepth_935_);
lean_ctor_set(v___x_942_, 2, v_ref_941_);
lean_ctor_set_uint16(v___x_942_, sizeof(void*)*3, v_optionFlags_937_);
lean_ctor_set_uint8(v___x_942_, sizeof(void*)*3 + 2, v_suppressElabErrors_938_);
lean_ctor_set_uint8(v___x_942_, sizeof(void*)*3 + 3, v_checkDeprecated_939_);
lean_ctor_set_uint8(v___x_942_, sizeof(void*)*3 + 4, v_isRecordingDeps_940_);
v___x_943_ = lean_st_ref_get(v___y_932_);
v_traceState_944_ = lean_ctor_get(v___x_943_, 4);
lean_inc_ref(v_traceState_944_);
lean_dec(v___x_943_);
v_traces_945_ = lean_ctor_get(v_traceState_944_, 0);
lean_inc_ref(v_traces_945_);
lean_dec_ref(v_traceState_944_);
v___x_946_ = l_Lean_PersistentArray_toArray___redArg(v_traces_945_);
lean_dec_ref(v_traces_945_);
v_sz_947_ = lean_array_size(v___x_946_);
v___x_948_ = ((size_t)0ULL);
v___x_949_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5_spec__6(v_sz_947_, v___x_948_, v___x_946_);
v_msg_950_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_950_, 0, v_data_926_);
lean_ctor_set(v_msg_950_, 1, v_msg_928_);
lean_ctor_set(v_msg_950_, 2, v___x_949_);
v___x_951_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0_spec__0(v_msg_950_, v___y_929_, v___y_930_, v___x_942_, v___y_932_);
lean_dec_ref_known(v___x_942_, 3);
v_a_952_ = lean_ctor_get(v___x_951_, 0);
v_isSharedCheck_990_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_990_ == 0)
{
v___x_954_ = v___x_951_;
v_isShared_955_ = v_isSharedCheck_990_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_a_952_);
lean_dec(v___x_951_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_990_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_956_; lean_object* v_traceState_957_; lean_object* v_env_958_; lean_object* v_nextMacroScope_959_; lean_object* v_ngen_960_; lean_object* v_auxDeclNGen_961_; lean_object* v_cache_962_; lean_object* v_recordedDeps_963_; lean_object* v_messages_964_; lean_object* v_infoState_965_; lean_object* v_snapshotTasks_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_989_; 
v___x_956_ = lean_st_ref_take(v___y_932_);
v_traceState_957_ = lean_ctor_get(v___x_956_, 4);
v_env_958_ = lean_ctor_get(v___x_956_, 0);
v_nextMacroScope_959_ = lean_ctor_get(v___x_956_, 1);
v_ngen_960_ = lean_ctor_get(v___x_956_, 2);
v_auxDeclNGen_961_ = lean_ctor_get(v___x_956_, 3);
v_cache_962_ = lean_ctor_get(v___x_956_, 5);
v_recordedDeps_963_ = lean_ctor_get(v___x_956_, 6);
v_messages_964_ = lean_ctor_get(v___x_956_, 7);
v_infoState_965_ = lean_ctor_get(v___x_956_, 8);
v_snapshotTasks_966_ = lean_ctor_get(v___x_956_, 9);
v_isSharedCheck_989_ = !lean_is_exclusive(v___x_956_);
if (v_isSharedCheck_989_ == 0)
{
v___x_968_ = v___x_956_;
v_isShared_969_ = v_isSharedCheck_989_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_snapshotTasks_966_);
lean_inc(v_infoState_965_);
lean_inc(v_messages_964_);
lean_inc(v_recordedDeps_963_);
lean_inc(v_cache_962_);
lean_inc(v_traceState_957_);
lean_inc(v_auxDeclNGen_961_);
lean_inc(v_ngen_960_);
lean_inc(v_nextMacroScope_959_);
lean_inc(v_env_958_);
lean_dec(v___x_956_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_989_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
uint64_t v_tid_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_987_; 
v_tid_970_ = lean_ctor_get_uint64(v_traceState_957_, sizeof(void*)*1);
v_isSharedCheck_987_ = !lean_is_exclusive(v_traceState_957_);
if (v_isSharedCheck_987_ == 0)
{
lean_object* v_unused_988_; 
v_unused_988_ = lean_ctor_get(v_traceState_957_, 0);
lean_dec(v_unused_988_);
v___x_972_ = v_traceState_957_;
v_isShared_973_ = v_isSharedCheck_987_;
goto v_resetjp_971_;
}
else
{
lean_dec(v_traceState_957_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_987_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_978_; 
v___x_974_ = lean_box(0);
v___x_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_975_, 0, v_ref_927_);
lean_ctor_set(v___x_975_, 1, v_a_952_);
v___x_976_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_925_, v___x_975_);
if (v_isShared_973_ == 0)
{
lean_ctor_set(v___x_972_, 0, v___x_976_);
v___x_978_ = v___x_972_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_976_);
lean_ctor_set_uint64(v_reuseFailAlloc_986_, sizeof(void*)*1, v_tid_970_);
v___x_978_ = v_reuseFailAlloc_986_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
lean_object* v___x_980_; 
if (v_isShared_969_ == 0)
{
lean_ctor_set(v___x_968_, 4, v___x_978_);
v___x_980_ = v___x_968_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_env_958_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_nextMacroScope_959_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_ngen_960_);
lean_ctor_set(v_reuseFailAlloc_985_, 3, v_auxDeclNGen_961_);
lean_ctor_set(v_reuseFailAlloc_985_, 4, v___x_978_);
lean_ctor_set(v_reuseFailAlloc_985_, 5, v_cache_962_);
lean_ctor_set(v_reuseFailAlloc_985_, 6, v_recordedDeps_963_);
lean_ctor_set(v_reuseFailAlloc_985_, 7, v_messages_964_);
lean_ctor_set(v_reuseFailAlloc_985_, 8, v_infoState_965_);
lean_ctor_set(v_reuseFailAlloc_985_, 9, v_snapshotTasks_966_);
v___x_980_ = v_reuseFailAlloc_985_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_981_; lean_object* v___x_983_; 
v___x_981_ = lean_st_ref_put(v___y_932_, v___x_980_);
if (v_isShared_955_ == 0)
{
lean_ctor_set(v___x_954_, 0, v___x_974_);
v___x_983_ = v___x_954_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_974_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5___boxed(lean_object* v_oldTraces_991_, lean_object* v_data_992_, lean_object* v_ref_993_, lean_object* v_msg_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(v_oldTraces_991_, v_data_992_, v_ref_993_, v_msg_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(lean_object* v_x_1001_){
_start:
{
if (lean_ptr_tag(v_x_1001_) == 0)
{
lean_object* v_a_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1010_; 
v_a_1003_ = lean_ctor_get(v_x_1001_, 0);
v_isSharedCheck_1010_ = !lean_is_exclusive(v_x_1001_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_1005_ = v_x_1001_;
v_isShared_1006_ = v_isSharedCheck_1010_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_a_1003_);
lean_dec(v_x_1001_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1010_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v___x_1008_; 
if (v_isShared_1006_ == 0)
{
lean_ctor_set_tag(v___x_1005_, 1);
v___x_1008_ = v___x_1005_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_a_1003_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
}
else
{
lean_object* v_a_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1018_; 
v_a_1011_ = lean_ctor_get(v_x_1001_, 0);
v_isSharedCheck_1018_ = !lean_is_exclusive(v_x_1001_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_1013_ = v_x_1001_;
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_a_1011_);
lean_dec(v_x_1001_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1016_; 
if (v_isShared_1014_ == 0)
{
lean_ctor_set_tag(v___x_1013_, 0);
v___x_1016_ = v___x_1013_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_a_1011_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg___boxed(lean_object* v_x_1019_, lean_object* v___y_1020_){
_start:
{
lean_object* v_res_1021_; 
v_res_1021_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_x_1019_);
return v_res_1021_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7(lean_object* v_e_1022_){
_start:
{
if (lean_ptr_tag(v_e_1022_) == 0)
{
uint8_t v___x_1023_; 
v___x_1023_ = 2;
return v___x_1023_;
}
else
{
uint8_t v___x_1024_; 
v___x_1024_ = 0;
return v___x_1024_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7___boxed(lean_object* v_e_1025_){
_start:
{
uint8_t v_res_1026_; lean_object* v_r_1027_; 
v_res_1026_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7(v_e_1025_);
lean_dec_ref(v_e_1025_);
v_r_1027_ = lean_box(v_res_1026_);
return v_r_1027_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1(void){
_start:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__0));
v___x_1030_ = l_Lean_stringToMessageData(v___x_1029_);
return v___x_1030_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(lean_object* v_cls_1031_, uint8_t v_collapsed_1032_, lean_object* v_tag_1033_, lean_object* v_opts_1034_, uint8_t v_clsEnabled_1035_, lean_object* v_oldTraces_1036_, lean_object* v_msg_1037_, lean_object* v_resStartStop_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
lean_object* v_fst_1044_; lean_object* v_snd_1045_; lean_object* v___y_1047_; lean_object* v___y_1048_; lean_object* v_data_1049_; lean_object* v_fst_1052_; lean_object* v_snd_1053_; lean_object* v___x_1054_; uint8_t v___x_1055_; lean_object* v___y_1057_; lean_object* v_a_1058_; uint8_t v___y_1073_; double v___y_1105_; 
v_fst_1044_ = lean_ctor_get(v_resStartStop_1038_, 0);
lean_inc(v_fst_1044_);
v_snd_1045_ = lean_ctor_get(v_resStartStop_1038_, 1);
lean_inc(v_snd_1045_);
lean_dec_ref(v_resStartStop_1038_);
v_fst_1052_ = lean_ctor_get(v_snd_1045_, 0);
lean_inc(v_fst_1052_);
v_snd_1053_ = lean_ctor_get(v_snd_1045_, 1);
lean_inc(v_snd_1053_);
lean_dec(v_snd_1045_);
v___x_1054_ = l_Lean_trace_profiler;
v___x_1055_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_1034_, v___x_1054_);
if (v___x_1055_ == 0)
{
v___y_1073_ = v___x_1055_;
goto v___jp_1072_;
}
else
{
lean_object* v___x_1110_; uint8_t v___x_1111_; 
v___x_1110_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1111_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_1034_, v___x_1110_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; lean_object* v___x_1113_; double v___x_1114_; double v___x_1115_; double v___x_1116_; 
v___x_1112_ = l_Lean_trace_profiler_threshold;
v___x_1113_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_1034_, v___x_1112_);
v___x_1114_ = lean_float_of_nat(v___x_1113_);
lean_dec(v___x_1113_);
v___x_1115_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1116_ = lean_float_div(v___x_1114_, v___x_1115_);
v___y_1105_ = v___x_1116_;
goto v___jp_1104_;
}
else
{
lean_object* v___x_1117_; lean_object* v___x_1118_; double v___x_1119_; 
v___x_1117_ = l_Lean_trace_profiler_threshold;
v___x_1118_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_1034_, v___x_1117_);
v___x_1119_ = lean_float_of_nat(v___x_1118_);
lean_dec(v___x_1118_);
v___y_1105_ = v___x_1119_;
goto v___jp_1104_;
}
}
v___jp_1046_:
{
lean_object* v___x_1050_; 
lean_inc(v___y_1047_);
v___x_1050_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(v_oldTraces_1036_, v_data_1049_, v___y_1047_, v___y_1048_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
if (lean_ptr_tag(v___x_1050_) == 0)
{
lean_object* v___x_1051_; 
lean_dec_ref_known(v___x_1050_, 1);
v___x_1051_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_fst_1044_);
return v___x_1051_;
}
else
{
lean_dec(v_fst_1044_);
return v___x_1050_;
}
}
v___jp_1056_:
{
uint8_t v_result_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; double v___x_1062_; lean_object* v_data_1063_; 
v_result_1059_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__7(v_fst_1044_);
v___x_1060_ = lean_box(v_result_1059_);
v___x_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
v___x_1062_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1033_);
lean_inc_ref(v___x_1061_);
lean_inc(v_cls_1031_);
v_data_1063_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1063_, 0, v_cls_1031_);
lean_ctor_set(v_data_1063_, 1, v___x_1061_);
lean_ctor_set(v_data_1063_, 2, v_tag_1033_);
lean_ctor_set_float(v_data_1063_, sizeof(void*)*3, v___x_1062_);
lean_ctor_set_float(v_data_1063_, sizeof(void*)*3 + 8, v___x_1062_);
lean_ctor_set_uint8(v_data_1063_, sizeof(void*)*3 + 16, v_collapsed_1032_);
if (v___x_1055_ == 0)
{
lean_dec_ref_known(v___x_1061_, 1);
lean_dec(v_snd_1053_);
lean_dec(v_fst_1052_);
lean_dec_ref(v_tag_1033_);
lean_dec(v_cls_1031_);
v___y_1047_ = v___y_1057_;
v___y_1048_ = v_a_1058_;
v_data_1049_ = v_data_1063_;
goto v___jp_1046_;
}
else
{
lean_object* v_data_1064_; double v___x_1065_; double v___x_1066_; 
lean_dec_ref_known(v_data_1063_, 3);
v_data_1064_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1064_, 0, v_cls_1031_);
lean_ctor_set(v_data_1064_, 1, v___x_1061_);
lean_ctor_set(v_data_1064_, 2, v_tag_1033_);
v___x_1065_ = lean_unbox_float(v_fst_1052_);
lean_dec(v_fst_1052_);
lean_ctor_set_float(v_data_1064_, sizeof(void*)*3, v___x_1065_);
v___x_1066_ = lean_unbox_float(v_snd_1053_);
lean_dec(v_snd_1053_);
lean_ctor_set_float(v_data_1064_, sizeof(void*)*3 + 8, v___x_1066_);
lean_ctor_set_uint8(v_data_1064_, sizeof(void*)*3 + 16, v_collapsed_1032_);
v___y_1047_ = v___y_1057_;
v___y_1048_ = v_a_1058_;
v_data_1049_ = v_data_1064_;
goto v___jp_1046_;
}
}
v___jp_1067_:
{
lean_object* v_ref_1068_; lean_object* v___x_1069_; 
v_ref_1068_ = lean_ctor_get(v___y_1041_, 2);
lean_inc(v___y_1042_);
lean_inc_ref(v___y_1041_);
lean_inc(v___y_1040_);
lean_inc_ref(v___y_1039_);
lean_inc(v_fst_1044_);
v___x_1069_ = lean_apply_6(v_msg_1037_, v_fst_1044_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_, lean_box(0));
if (lean_ptr_tag(v___x_1069_) == 0)
{
lean_object* v_a_1070_; 
v_a_1070_ = lean_ctor_get(v___x_1069_, 0);
lean_inc(v_a_1070_);
lean_dec_ref_known(v___x_1069_, 1);
v___y_1057_ = v_ref_1068_;
v_a_1058_ = v_a_1070_;
goto v___jp_1056_;
}
else
{
lean_object* v___x_1071_; 
lean_dec_ref_known(v___x_1069_, 1);
v___x_1071_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1);
v___y_1057_ = v_ref_1068_;
v_a_1058_ = v___x_1071_;
goto v___jp_1056_;
}
}
v___jp_1072_:
{
if (v_clsEnabled_1035_ == 0)
{
if (v___y_1073_ == 0)
{
lean_object* v___x_1074_; lean_object* v_traceState_1075_; lean_object* v_env_1076_; lean_object* v_nextMacroScope_1077_; lean_object* v_ngen_1078_; lean_object* v_auxDeclNGen_1079_; lean_object* v_cache_1080_; lean_object* v_recordedDeps_1081_; lean_object* v_messages_1082_; lean_object* v_infoState_1083_; lean_object* v_snapshotTasks_1084_; lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1103_; 
lean_dec(v_snd_1053_);
lean_dec(v_fst_1052_);
lean_dec_ref(v_msg_1037_);
lean_dec_ref(v_tag_1033_);
lean_dec(v_cls_1031_);
v___x_1074_ = lean_st_ref_take(v___y_1042_);
v_traceState_1075_ = lean_ctor_get(v___x_1074_, 4);
v_env_1076_ = lean_ctor_get(v___x_1074_, 0);
v_nextMacroScope_1077_ = lean_ctor_get(v___x_1074_, 1);
v_ngen_1078_ = lean_ctor_get(v___x_1074_, 2);
v_auxDeclNGen_1079_ = lean_ctor_get(v___x_1074_, 3);
v_cache_1080_ = lean_ctor_get(v___x_1074_, 5);
v_recordedDeps_1081_ = lean_ctor_get(v___x_1074_, 6);
v_messages_1082_ = lean_ctor_get(v___x_1074_, 7);
v_infoState_1083_ = lean_ctor_get(v___x_1074_, 8);
v_snapshotTasks_1084_ = lean_ctor_get(v___x_1074_, 9);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1074_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1086_ = v___x_1074_;
v_isShared_1087_ = v_isSharedCheck_1103_;
goto v_resetjp_1085_;
}
else
{
lean_inc(v_snapshotTasks_1084_);
lean_inc(v_infoState_1083_);
lean_inc(v_messages_1082_);
lean_inc(v_recordedDeps_1081_);
lean_inc(v_cache_1080_);
lean_inc(v_traceState_1075_);
lean_inc(v_auxDeclNGen_1079_);
lean_inc(v_ngen_1078_);
lean_inc(v_nextMacroScope_1077_);
lean_inc(v_env_1076_);
lean_dec(v___x_1074_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1103_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
uint64_t v_tid_1088_; lean_object* v_traces_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1102_; 
v_tid_1088_ = lean_ctor_get_uint64(v_traceState_1075_, sizeof(void*)*1);
v_traces_1089_ = lean_ctor_get(v_traceState_1075_, 0);
v_isSharedCheck_1102_ = !lean_is_exclusive(v_traceState_1075_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1091_ = v_traceState_1075_;
v_isShared_1092_ = v_isSharedCheck_1102_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_traces_1089_);
lean_dec(v_traceState_1075_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1102_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1093_; lean_object* v___x_1095_; 
v___x_1093_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1036_, v_traces_1089_);
lean_dec_ref(v_traces_1089_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 0, v___x_1093_);
v___x_1095_ = v___x_1091_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v___x_1093_);
lean_ctor_set_uint64(v_reuseFailAlloc_1101_, sizeof(void*)*1, v_tid_1088_);
v___x_1095_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
lean_object* v___x_1097_; 
if (v_isShared_1087_ == 0)
{
lean_ctor_set(v___x_1086_, 4, v___x_1095_);
v___x_1097_ = v___x_1086_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v_env_1076_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v_nextMacroScope_1077_);
lean_ctor_set(v_reuseFailAlloc_1100_, 2, v_ngen_1078_);
lean_ctor_set(v_reuseFailAlloc_1100_, 3, v_auxDeclNGen_1079_);
lean_ctor_set(v_reuseFailAlloc_1100_, 4, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1100_, 5, v_cache_1080_);
lean_ctor_set(v_reuseFailAlloc_1100_, 6, v_recordedDeps_1081_);
lean_ctor_set(v_reuseFailAlloc_1100_, 7, v_messages_1082_);
lean_ctor_set(v_reuseFailAlloc_1100_, 8, v_infoState_1083_);
lean_ctor_set(v_reuseFailAlloc_1100_, 9, v_snapshotTasks_1084_);
v___x_1097_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = lean_st_ref_put(v___y_1042_, v___x_1097_);
v___x_1099_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_fst_1044_);
return v___x_1099_;
}
}
}
}
}
else
{
goto v___jp_1067_;
}
}
else
{
goto v___jp_1067_;
}
}
v___jp_1104_:
{
double v___x_1106_; double v___x_1107_; double v___x_1108_; uint8_t v___x_1109_; 
v___x_1106_ = lean_unbox_float(v_snd_1053_);
v___x_1107_ = lean_unbox_float(v_fst_1052_);
v___x_1108_ = lean_float_sub(v___x_1106_, v___x_1107_);
v___x_1109_ = lean_float_decLt(v___y_1105_, v___x_1108_);
v___y_1073_ = v___x_1109_;
goto v___jp_1072_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___boxed(lean_object* v_cls_1120_, lean_object* v_collapsed_1121_, lean_object* v_tag_1122_, lean_object* v_opts_1123_, lean_object* v_clsEnabled_1124_, lean_object* v_oldTraces_1125_, lean_object* v_msg_1126_, lean_object* v_resStartStop_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_){
_start:
{
uint8_t v_collapsed_boxed_1133_; uint8_t v_clsEnabled_boxed_1134_; lean_object* v_res_1135_; 
v_collapsed_boxed_1133_ = lean_unbox(v_collapsed_1121_);
v_clsEnabled_boxed_1134_ = lean_unbox(v_clsEnabled_1124_);
v_res_1135_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_1120_, v_collapsed_boxed_1133_, v_tag_1122_, v_opts_1123_, v_clsEnabled_boxed_1134_, v_oldTraces_1125_, v_msg_1126_, v_resStartStop_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
lean_dec_ref(v_opts_1123_);
return v_res_1135_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4(void){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1140_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5(void){
_start:
{
lean_object* v___x_1141_; lean_object* v___x_1142_; 
v___x_1141_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4);
v___x_1142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
return v___x_1142_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2(void){
_start:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1143_ = lean_box(0);
v___x_1144_ = lean_unsigned_to_nat(16u);
v___x_1145_ = lean_mk_array(v___x_1144_, v___x_1143_);
return v___x_1145_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3(void){
_start:
{
lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1146_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__2);
v___x_1147_ = lean_unsigned_to_nat(0u);
v___x_1148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
lean_ctor_set(v___x_1148_, 1, v___x_1146_);
return v___x_1148_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6(void){
_start:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; lean_object* v___x_1152_; 
v___x_1149_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1150_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3);
v___x_1151_ = 1;
v___x_1152_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1152_, 0, v___x_1150_);
lean_ctor_set(v___x_1152_, 1, v___x_1149_);
lean_ctor_set_uint8(v___x_1152_, sizeof(void*)*2, v___x_1151_);
return v___x_1152_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1153_ = lean_unsigned_to_nat(32u);
v___x_1154_ = lean_mk_empty_array_with_capacity(v___x_1153_);
v___x_1155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
return v___x_1155_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9(void){
_start:
{
size_t v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1156_ = ((size_t)5ULL);
v___x_1157_ = lean_unsigned_to_nat(0u);
v___x_1158_ = lean_unsigned_to_nat(32u);
v___x_1159_ = lean_mk_empty_array_with_capacity(v___x_1158_);
v___x_1160_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__8);
v___x_1161_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
lean_ctor_set(v___x_1161_, 1, v___x_1159_);
lean_ctor_set(v___x_1161_, 2, v___x_1157_);
lean_ctor_set(v___x_1161_, 3, v___x_1157_);
lean_ctor_set_usize(v___x_1161_, 4, v___x_1156_);
return v___x_1161_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10(void){
_start:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1162_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__9);
v___x_1163_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1164_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
lean_ctor_set(v___x_1164_, 1, v___x_1163_);
lean_ctor_set(v___x_1164_, 2, v___x_1163_);
lean_ctor_set(v___x_1164_, 3, v___x_1162_);
return v___x_1164_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7(void){
_start:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1165_ = lean_unsigned_to_nat(0u);
v___x_1166_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
lean_ctor_set(v___x_1167_, 1, v___x_1165_);
return v___x_1167_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11(void){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1168_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__10);
v___x_1169_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__7);
v___x_1170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
lean_ctor_set(v___x_1170_, 1, v___x_1168_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(lean_object* v_declName_1171_, lean_object* v_as_1172_, size_t v_i_1173_, size_t v_stop_1174_, lean_object* v_b_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_){
_start:
{
uint8_t v___x_1181_; 
v___x_1181_ = lean_usize_dec_eq(v_i_1173_, v_stop_1174_);
if (v___x_1181_ == 0)
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = lean_array_uget_borrowed(v_as_1172_, v_i_1173_);
lean_inc(v___x_1182_);
lean_inc(v_declName_1171_);
v___x_1183_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1171_, v___x_1182_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_);
if (lean_ptr_tag(v___x_1183_) == 0)
{
lean_object* v_a_1184_; size_t v___x_1185_; size_t v___x_1186_; 
v_a_1184_ = lean_ctor_get(v___x_1183_, 0);
lean_inc(v_a_1184_);
lean_dec_ref_known(v___x_1183_, 1);
v___x_1185_ = ((size_t)1ULL);
v___x_1186_ = lean_usize_add(v_i_1173_, v___x_1185_);
v_i_1173_ = v___x_1186_;
v_b_1175_ = v_a_1184_;
goto _start;
}
else
{
lean_dec(v_declName_1171_);
return v___x_1183_;
}
}
else
{
lean_object* v___x_1188_; 
lean_dec(v_declName_1171_);
v___x_1188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1188_, 0, v_b_1175_);
return v___x_1188_;
}
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13(void){
_start:
{
lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1190_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__12));
v___x_1191_ = l_Lean_stringToMessageData(v___x_1190_);
return v___x_1191_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21(void){
_start:
{
lean_object* v_cls_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; 
v_cls_1204_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
v___x_1205_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20));
v___x_1206_ = l_Lean_Name_append(v___x_1205_, v_cls_1204_);
return v___x_1206_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23(void){
_start:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__22));
v___x_1209_ = l_Lean_stringToMessageData(v___x_1208_);
return v___x_1209_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25(void){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__24));
v___x_1212_ = l_Lean_stringToMessageData(v___x_1211_);
return v___x_1212_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27(void){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1214_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__26));
v___x_1215_ = l_Lean_stringToMessageData(v___x_1214_);
return v___x_1215_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29(void){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1217_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__28));
v___x_1218_ = l_Lean_stringToMessageData(v___x_1217_);
return v___x_1218_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31(void){
_start:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1220_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__30));
v___x_1221_ = l_Lean_stringToMessageData(v___x_1220_);
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(lean_object* v_val_1222_, lean_object* v___x_1223_, lean_object* v_declName_1224_, lean_object* v_____r_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v___x_1231_ = lean_array_get_size(v_val_1222_);
v___x_1232_ = lean_box(0);
v___x_1233_ = lean_nat_dec_lt(v___x_1223_, v___x_1231_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; 
lean_dec(v_declName_1224_);
v___x_1234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1232_);
return v___x_1234_;
}
else
{
size_t v___x_1235_; size_t v___x_1236_; lean_object* v___x_1237_; 
v___x_1235_ = ((size_t)0ULL);
v___x_1236_ = lean_usize_of_nat(v___x_1231_);
v___x_1237_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(v_declName_1224_, v_val_1222_, v___x_1235_, v___x_1236_, v___x_1232_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
return v___x_1237_;
}
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33(void){
_start:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; 
v___x_1239_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__32));
v___x_1240_ = l_Lean_stringToMessageData(v___x_1239_);
return v___x_1240_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35(void){
_start:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1242_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__34));
v___x_1243_ = l_Lean_stringToMessageData(v___x_1242_);
return v___x_1243_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37(void){
_start:
{
lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1245_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__36));
v___x_1246_ = l_Lean_stringToMessageData(v___x_1245_);
return v___x_1246_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39(void){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1248_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__38));
v___x_1249_ = l_Lean_stringToMessageData(v___x_1248_);
return v___x_1249_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41(void){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__40));
v___x_1252_ = l_Lean_stringToMessageData(v___x_1251_);
return v___x_1252_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(lean_object* v_declName_1253_, lean_object* v_mvarId_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_){
_start:
{
lean_object* v_toCold_1266_; lean_object* v_options_1267_; lean_object* v_inheritedTraceOptions_1268_; uint8_t v_hasTrace_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v_toCold_1266_ = lean_ctor_get(v_a_1257_, 0);
v_options_1267_ = lean_ctor_get(v_toCold_1266_, 2);
v_inheritedTraceOptions_1268_ = lean_ctor_get(v_toCold_1266_, 11);
v_hasTrace_1269_ = lean_ctor_get_uint8(v_options_1267_, sizeof(void*)*1);
v___x_1270_ = lean_unsigned_to_nat(0u);
v___x_1271_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__0));
if (v_hasTrace_1269_ == 0)
{
lean_object* v___x_1272_; 
lean_inc(v_mvarId_1254_);
v___x_1272_ = l_Lean_Elab_Eqns_tryURefl(v_mvarId_1254_, v___x_1271_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1272_) == 0)
{
lean_object* v_a_1273_; lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1448_; 
v_a_1273_ = lean_ctor_get(v___x_1272_, 0);
v_isSharedCheck_1448_ = !lean_is_exclusive(v___x_1272_);
if (v_isSharedCheck_1448_ == 0)
{
v___x_1275_ = v___x_1272_;
v_isShared_1276_ = v_isSharedCheck_1448_;
goto v_resetjp_1274_;
}
else
{
lean_inc(v_a_1273_);
lean_dec(v___x_1272_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1448_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
uint8_t v___x_1277_; 
v___x_1277_ = lean_unbox(v_a_1273_);
lean_dec(v_a_1273_);
if (v___x_1277_ == 0)
{
uint8_t v___x_1278_; lean_object* v___x_1279_; 
lean_del_object(v___x_1275_);
v___x_1278_ = 1;
lean_inc(v_mvarId_1254_);
v___x_1279_ = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1279_) == 0)
{
lean_object* v_a_1280_; lean_object* v___x_1282_; uint8_t v_isShared_1283_; uint8_t v_isSharedCheck_1435_; 
v_a_1280_ = lean_ctor_get(v___x_1279_, 0);
v_isSharedCheck_1435_ = !lean_is_exclusive(v___x_1279_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1282_ = v___x_1279_;
v_isShared_1283_ = v_isSharedCheck_1435_;
goto v_resetjp_1281_;
}
else
{
lean_inc(v_a_1280_);
lean_dec(v___x_1279_);
v___x_1282_ = lean_box(0);
v_isShared_1283_ = v_isSharedCheck_1435_;
goto v_resetjp_1281_;
}
v_resetjp_1281_:
{
uint8_t v___x_1284_; 
v___x_1284_ = lean_unbox(v_a_1280_);
if (v___x_1284_ == 0)
{
lean_object* v___x_1285_; 
lean_del_object(v___x_1282_);
lean_inc(v_mvarId_1254_);
v___x_1285_ = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_a_1286_);
lean_dec_ref_known(v___x_1285_, 1);
if (lean_obj_tag(v_a_1286_) == 1)
{
lean_object* v_val_1287_; 
lean_dec(v_a_1280_);
lean_dec(v_mvarId_1254_);
v_val_1287_ = lean_ctor_get(v_a_1286_, 0);
lean_inc(v_val_1287_);
lean_dec_ref_known(v_a_1286_, 1);
v_mvarId_1254_ = v_val_1287_;
goto _start;
}
else
{
lean_object* v___x_1289_; 
lean_dec(v_a_1286_);
lean_inc(v_mvarId_1254_);
v___x_1289_ = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1289_) == 0)
{
lean_object* v_a_1290_; 
v_a_1290_ = lean_ctor_get(v___x_1289_, 0);
lean_inc(v_a_1290_);
lean_dec_ref_known(v___x_1289_, 1);
if (lean_obj_tag(v_a_1290_) == 1)
{
lean_object* v_val_1291_; 
lean_dec(v_a_1280_);
lean_dec(v_mvarId_1254_);
v_val_1291_ = lean_ctor_get(v_a_1290_, 0);
lean_inc(v_val_1291_);
lean_dec_ref_known(v_a_1290_, 1);
v_mvarId_1254_ = v_val_1291_;
goto _start;
}
else
{
lean_object* v___x_1293_; 
lean_dec(v_a_1290_);
lean_inc(v_mvarId_1254_);
v___x_1293_ = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_1254_, v___x_1278_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1293_) == 0)
{
lean_object* v_a_1294_; 
v_a_1294_ = lean_ctor_get(v___x_1293_, 0);
lean_inc(v_a_1294_);
lean_dec_ref_known(v___x_1293_, 1);
if (lean_obj_tag(v_a_1294_) == 1)
{
lean_object* v_val_1295_; 
lean_dec(v_a_1280_);
lean_dec(v_mvarId_1254_);
v_val_1295_ = lean_ctor_get(v_a_1294_, 0);
lean_inc(v_val_1295_);
lean_dec_ref_known(v_a_1294_, 1);
v_mvarId_1254_ = v_val_1295_;
goto _start;
}
else
{
lean_object* v___x_1297_; lean_object* v___x_1298_; uint8_t v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; uint8_t v___x_1302_; uint8_t v___x_1303_; uint8_t v___x_1304_; uint8_t v___x_1305_; uint8_t v___x_1306_; uint8_t v___x_1307_; uint8_t v___x_1308_; uint8_t v___x_1309_; uint8_t v___x_1310_; uint8_t v___x_1311_; uint8_t v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
lean_dec(v_a_1294_);
v___x_1297_ = lean_unsigned_to_nat(100000u);
v___x_1298_ = lean_unsigned_to_nat(2u);
v___x_1299_ = 0;
v___x_1300_ = lean_box(0);
v___x_1301_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1301_, 0, v___x_1297_);
lean_ctor_set(v___x_1301_, 1, v___x_1298_);
lean_ctor_set(v___x_1301_, 2, v___x_1300_);
v___x_1302_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3, v___x_1302_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 1, v___x_1278_);
v___x_1303_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 2, v___x_1303_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 3, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 4, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 5, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 6, v___x_1299_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 7, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 8, v___x_1278_);
v___x_1304_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 9, v___x_1304_);
v___x_1305_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 10, v___x_1305_);
v___x_1306_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 11, v___x_1306_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 12, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 13, v___x_1278_);
v___x_1307_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 14, v___x_1307_);
v___x_1308_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 15, v___x_1308_);
v___x_1309_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 16, v___x_1309_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 17, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 18, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 19, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 20, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 21, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 22, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 23, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 24, v___x_1278_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 25, v___x_1278_);
v___x_1310_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 26, v___x_1310_);
v___x_1311_ = lean_unbox(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 27, v___x_1311_);
v___x_1312_ = lean_unbox(v_a_1280_);
lean_dec(v_a_1280_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*3 + 28, v___x_1312_);
v___x_1313_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1));
v___x_1314_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__6);
v___x_1315_ = l_Lean_Options_empty;
v___x_1316_ = l_Lean_Meta_Simp_mkContext___redArg(v___x_1301_, v___x_1313_, v___x_1314_, v___x_1315_, v_a_1255_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1316_) == 0)
{
lean_object* v_a_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v_a_1317_ = lean_ctor_get(v___x_1316_, 0);
lean_inc(v_a_1317_);
lean_dec_ref_known(v___x_1316_, 1);
v___x_1318_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11);
lean_inc(v_mvarId_1254_);
v___x_1319_ = l_Lean_Meta_simpTargetStar(v_mvarId_1254_, v_a_1317_, v___x_1313_, v___x_1300_, v___x_1318_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1319_) == 0)
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1390_; 
v_a_1320_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1390_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1390_ == 0)
{
v___x_1322_ = v___x_1319_;
v_isShared_1323_ = v_isSharedCheck_1390_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v___x_1319_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1390_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v_fst_1324_; lean_object* v___x_1326_; uint8_t v_isShared_1327_; uint8_t v_isSharedCheck_1388_; 
v_fst_1324_ = lean_ctor_get(v_a_1320_, 0);
v_isSharedCheck_1388_ = !lean_is_exclusive(v_a_1320_);
if (v_isSharedCheck_1388_ == 0)
{
lean_object* v_unused_1389_; 
v_unused_1389_ = lean_ctor_get(v_a_1320_, 1);
lean_dec(v_unused_1389_);
v___x_1326_ = v_a_1320_;
v_isShared_1327_ = v_isSharedCheck_1388_;
goto v_resetjp_1325_;
}
else
{
lean_inc(v_fst_1324_);
lean_dec(v_a_1320_);
v___x_1326_ = lean_box(0);
v_isShared_1327_ = v_isSharedCheck_1388_;
goto v_resetjp_1325_;
}
v_resetjp_1325_:
{
if (!lean_is_scalar(v_fst_1324_))
{
lean_object* v_mvarId_1386_; 
lean_del_object(v___x_1326_);
lean_del_object(v___x_1322_);
lean_dec(v_mvarId_1254_);
v_mvarId_1386_ = lean_ctor_get(v_fst_1324_, 0);
lean_inc(v_mvarId_1386_);
lean_dec_ref_known(v_fst_1324_, 1);
v_mvarId_1254_ = v_mvarId_1386_;
goto _start;
}
else
switch(lean_unbox(v_fst_1324_))
{
case 0:
{
lean_object* v___x_1328_; lean_object* v___x_1330_; 
lean_del_object(v___x_1326_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v___x_1328_ = lean_box(0);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 0, v___x_1328_);
v___x_1330_ = v___x_1322_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v___x_1328_);
v___x_1330_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
return v___x_1330_;
}
}
case 1:
{
lean_object* v___x_1332_; 
lean_del_object(v___x_1322_);
lean_inc(v_declName_1253_);
lean_inc(v_mvarId_1254_);
v___x_1332_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_1254_, v_declName_1253_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1332_) == 0)
{
lean_object* v_a_1333_; 
v_a_1333_ = lean_ctor_get(v___x_1332_, 0);
lean_inc(v_a_1333_);
lean_dec_ref_known(v___x_1332_, 1);
if (lean_obj_tag(v_a_1333_) == 1)
{
lean_object* v_val_1334_; 
lean_del_object(v___x_1326_);
lean_dec(v_mvarId_1254_);
v_val_1334_ = lean_ctor_get(v_a_1333_, 0);
lean_inc(v_val_1334_);
lean_dec_ref_known(v_a_1333_, 1);
v_mvarId_1254_ = v_val_1334_;
goto _start;
}
else
{
lean_object* v___x_1336_; 
lean_dec(v_a_1333_);
lean_inc(v_mvarId_1254_);
v___x_1336_ = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1336_) == 0)
{
lean_object* v_a_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1369_; 
v_a_1337_ = lean_ctor_get(v___x_1336_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v___x_1336_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1339_ = v___x_1336_;
v_isShared_1340_ = v_isSharedCheck_1369_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_a_1337_);
lean_dec(v___x_1336_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1369_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
if (lean_obj_tag(v_a_1337_) == 1)
{
lean_object* v_val_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; uint8_t v___x_1344_; 
lean_del_object(v___x_1326_);
lean_dec(v_mvarId_1254_);
v_val_1341_ = lean_ctor_get(v_a_1337_, 0);
lean_inc(v_val_1341_);
lean_dec_ref_known(v_a_1337_, 1);
v___x_1342_ = lean_array_get_size(v_val_1341_);
v___x_1343_ = lean_box(0);
v___x_1344_ = lean_nat_dec_lt(v___x_1270_, v___x_1342_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1346_; 
lean_dec(v_val_1341_);
lean_dec(v_declName_1253_);
if (v_isShared_1340_ == 0)
{
lean_ctor_set(v___x_1339_, 0, v___x_1343_);
v___x_1346_ = v___x_1339_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1343_);
v___x_1346_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
return v___x_1346_;
}
}
else
{
size_t v___x_1348_; size_t v___x_1349_; lean_object* v___x_1350_; 
lean_del_object(v___x_1339_);
v___x_1348_ = ((size_t)0ULL);
v___x_1349_ = lean_usize_of_nat(v___x_1342_);
v___x_1350_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(v_declName_1253_, v_val_1341_, v___x_1348_, v___x_1349_, v___x_1343_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
lean_dec(v_val_1341_);
return v___x_1350_;
}
}
else
{
lean_object* v___x_1351_; 
lean_del_object(v___x_1339_);
lean_dec(v_a_1337_);
lean_inc(v_mvarId_1254_);
v___x_1351_ = l_Lean_Meta_splitTarget_x3f(v_mvarId_1254_, v___x_1278_, v___x_1278_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1351_) == 0)
{
lean_object* v_a_1352_; 
v_a_1352_ = lean_ctor_get(v___x_1351_, 0);
lean_inc(v_a_1352_);
lean_dec_ref_known(v___x_1351_, 1);
if (lean_obj_tag(v_a_1352_) == 1)
{
lean_object* v_val_1353_; lean_object* v___x_1354_; 
lean_del_object(v___x_1326_);
lean_dec(v_mvarId_1254_);
v_val_1353_ = lean_ctor_get(v_a_1352_, 0);
lean_inc(v_val_1353_);
lean_dec_ref_known(v_a_1352_, 1);
v___x_1354_ = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1253_, v_val_1353_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
return v___x_1354_;
}
else
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1358_; 
lean_dec(v_a_1352_);
lean_dec(v_declName_1253_);
v___x_1355_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13);
v___x_1356_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1356_, 0, v_mvarId_1254_);
if (v_isShared_1327_ == 0)
{
lean_ctor_set_tag(v___x_1326_, 8);
lean_ctor_set(v___x_1326_, 1, v___x_1356_);
lean_ctor_set(v___x_1326_, 0, v___x_1355_);
v___x_1358_ = v___x_1326_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v___x_1355_);
lean_ctor_set(v_reuseFailAlloc_1360_, 1, v___x_1356_);
v___x_1358_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
lean_object* v___x_1359_; 
v___x_1359_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1358_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
return v___x_1359_;
}
}
}
else
{
lean_object* v_a_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1368_; 
lean_del_object(v___x_1326_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1361_ = lean_ctor_get(v___x_1351_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1351_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1363_ = v___x_1351_;
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_a_1361_);
lean_dec(v___x_1351_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1366_; 
if (v_isShared_1364_ == 0)
{
v___x_1366_ = v___x_1363_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_a_1361_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
}
}
}
}
else
{
lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1377_; 
lean_del_object(v___x_1326_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1370_ = lean_ctor_get(v___x_1336_, 0);
v_isSharedCheck_1377_ = !lean_is_exclusive(v___x_1336_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1372_ = v___x_1336_;
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_dec(v___x_1336_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1375_; 
if (v_isShared_1373_ == 0)
{
v___x_1375_ = v___x_1372_;
goto v_reusejp_1374_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v_a_1370_);
v___x_1375_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1374_;
}
v_reusejp_1374_:
{
return v___x_1375_;
}
}
}
}
}
else
{
lean_object* v_a_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1385_; 
lean_del_object(v___x_1326_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1378_ = lean_ctor_get(v___x_1332_, 0);
v_isSharedCheck_1385_ = !lean_is_exclusive(v___x_1332_);
if (v_isSharedCheck_1385_ == 0)
{
v___x_1380_ = v___x_1332_;
v_isShared_1381_ = v_isSharedCheck_1385_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_a_1378_);
lean_dec(v___x_1332_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1385_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___x_1383_; 
if (v_isShared_1381_ == 0)
{
v___x_1383_ = v___x_1380_;
goto v_reusejp_1382_;
}
else
{
lean_object* v_reuseFailAlloc_1384_; 
v_reuseFailAlloc_1384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1384_, 0, v_a_1378_);
v___x_1383_ = v_reuseFailAlloc_1384_;
goto v_reusejp_1382_;
}
v_reusejp_1382_:
{
return v___x_1383_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
else
{
lean_object* v_a_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1398_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1391_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1398_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1398_ == 0)
{
v___x_1393_ = v___x_1319_;
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_a_1391_);
lean_dec(v___x_1319_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1396_; 
if (v_isShared_1394_ == 0)
{
v___x_1396_ = v___x_1393_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_a_1391_);
v___x_1396_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
return v___x_1396_;
}
}
}
}
else
{
lean_object* v_a_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1406_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1399_ = lean_ctor_get(v___x_1316_, 0);
v_isSharedCheck_1406_ = !lean_is_exclusive(v___x_1316_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1401_ = v___x_1316_;
v_isShared_1402_ = v_isSharedCheck_1406_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_a_1399_);
lean_dec(v___x_1316_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1406_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1404_; 
if (v_isShared_1402_ == 0)
{
v___x_1404_ = v___x_1401_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_a_1399_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
return v___x_1404_;
}
}
}
}
}
else
{
lean_object* v_a_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1414_; 
lean_dec(v_a_1280_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1407_ = lean_ctor_get(v___x_1293_, 0);
v_isSharedCheck_1414_ = !lean_is_exclusive(v___x_1293_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1409_ = v___x_1293_;
v_isShared_1410_ = v_isSharedCheck_1414_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_a_1407_);
lean_dec(v___x_1293_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1414_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1412_; 
if (v_isShared_1410_ == 0)
{
v___x_1412_ = v___x_1409_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_a_1407_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
}
}
}
else
{
lean_object* v_a_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1422_; 
lean_dec(v_a_1280_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1415_ = lean_ctor_get(v___x_1289_, 0);
v_isSharedCheck_1422_ = !lean_is_exclusive(v___x_1289_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1417_ = v___x_1289_;
v_isShared_1418_ = v_isSharedCheck_1422_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_a_1415_);
lean_dec(v___x_1289_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1422_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___x_1420_; 
if (v_isShared_1418_ == 0)
{
v___x_1420_ = v___x_1417_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v_a_1415_);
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
}
else
{
lean_object* v_a_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1430_; 
lean_dec(v_a_1280_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1423_ = lean_ctor_get(v___x_1285_, 0);
v_isSharedCheck_1430_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1430_ == 0)
{
v___x_1425_ = v___x_1285_;
v_isShared_1426_ = v_isSharedCheck_1430_;
goto v_resetjp_1424_;
}
else
{
lean_inc(v_a_1423_);
lean_dec(v___x_1285_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1430_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
lean_object* v___x_1428_; 
if (v_isShared_1426_ == 0)
{
v___x_1428_ = v___x_1425_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v_a_1423_);
v___x_1428_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
return v___x_1428_;
}
}
}
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1433_; 
lean_dec(v_a_1280_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v___x_1431_ = lean_box(0);
if (v_isShared_1283_ == 0)
{
lean_ctor_set(v___x_1282_, 0, v___x_1431_);
v___x_1433_ = v___x_1282_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1431_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
return v___x_1433_;
}
}
}
}
else
{
lean_object* v_a_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1443_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1436_ = lean_ctor_get(v___x_1279_, 0);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___x_1279_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1438_ = v___x_1279_;
v_isShared_1439_ = v_isSharedCheck_1443_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_a_1436_);
lean_dec(v___x_1279_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1443_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1441_; 
if (v_isShared_1439_ == 0)
{
v___x_1441_ = v___x_1438_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_a_1436_);
v___x_1441_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
return v___x_1441_;
}
}
}
}
else
{
lean_object* v___x_1444_; lean_object* v___x_1446_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v___x_1444_ = lean_box(0);
if (v_isShared_1276_ == 0)
{
lean_ctor_set(v___x_1275_, 0, v___x_1444_);
v___x_1446_ = v___x_1275_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v___x_1444_);
v___x_1446_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
return v___x_1446_;
}
}
}
}
else
{
lean_object* v_a_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1456_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1449_ = lean_ctor_get(v___x_1272_, 0);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1272_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1451_ = v___x_1272_;
v_isShared_1452_ = v_isSharedCheck_1456_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_a_1449_);
lean_dec(v___x_1272_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1456_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1454_; 
if (v_isShared_1452_ == 0)
{
v___x_1454_ = v___x_1451_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v_a_1449_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
}
}
}
}
else
{
lean_object* v___f_1457_; lean_object* v_cls_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; uint8_t v___x_1461_; lean_object* v___y_1463_; lean_object* v___y_1464_; lean_object* v_a_1465_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v_a_1477_; lean_object* v___y_1480_; lean_object* v___y_1481_; lean_object* v_a_1482_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v_a_1493_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v_a_1508_; lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v_a_1513_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; 
lean_inc(v_mvarId_1254_);
v___f_1457_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1457_, 0, v_mvarId_1254_);
v_cls_1458_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
v___x_1459_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0));
v___x_1460_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21);
v___x_1461_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1268_, v_options_1267_, v___x_1460_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1816_; uint8_t v___x_1817_; 
v___x_1816_ = l_Lean_trace_profiler;
v___x_1817_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_1267_, v___x_1816_);
if (v___x_1817_ == 0)
{
lean_object* v___x_1818_; 
lean_dec_ref(v___f_1457_);
lean_inc(v_mvarId_1254_);
v___x_1818_ = l_Lean_Elab_Eqns_tryURefl(v_mvarId_1254_, v___x_1271_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1818_) == 0)
{
lean_object* v_a_1819_; uint8_t v___x_1820_; 
v_a_1819_ = lean_ctor_get(v___x_1818_, 0);
lean_inc(v_a_1819_);
lean_dec_ref_known(v___x_1818_, 1);
v___x_1820_ = lean_unbox(v_a_1819_);
lean_dec(v_a_1819_);
if (v___x_1820_ == 0)
{
lean_object* v___x_1821_; 
lean_inc(v_mvarId_1254_);
v___x_1821_ = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1821_) == 0)
{
lean_object* v_a_1822_; uint8_t v___x_1823_; 
v_a_1822_ = lean_ctor_get(v___x_1821_, 0);
lean_inc(v_a_1822_);
lean_dec_ref_known(v___x_1821_, 1);
v___x_1823_ = lean_unbox(v_a_1822_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; 
lean_inc(v_mvarId_1254_);
v___x_1824_ = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1824_) == 0)
{
lean_object* v_a_1825_; 
v_a_1825_ = lean_ctor_get(v___x_1824_, 0);
lean_inc(v_a_1825_);
lean_dec_ref_known(v___x_1824_, 1);
if (lean_obj_tag(v_a_1825_) == 1)
{
lean_dec(v_a_1822_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1826_; 
v_val_1826_ = lean_ctor_get(v_a_1825_, 0);
lean_inc(v_val_1826_);
lean_dec_ref_known(v_a_1825_, 1);
v_mvarId_1254_ = v_val_1826_;
goto _start;
}
else
{
lean_object* v_val_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; 
v_val_1828_ = lean_ctor_get(v_a_1825_, 0);
lean_inc(v_val_1828_);
lean_dec_ref_known(v_a_1825_, 1);
v___x_1829_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23);
v___x_1830_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1829_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1830_) == 0)
{
lean_dec_ref_known(v___x_1830_, 1);
v_mvarId_1254_ = v_val_1828_;
goto _start;
}
else
{
lean_dec(v_val_1828_);
lean_dec(v_declName_1253_);
return v___x_1830_;
}
}
}
else
{
lean_object* v___x_1832_; 
lean_dec(v_a_1825_);
lean_inc(v_mvarId_1254_);
v___x_1832_ = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1832_) == 0)
{
lean_object* v_a_1833_; 
v_a_1833_ = lean_ctor_get(v___x_1832_, 0);
lean_inc(v_a_1833_);
lean_dec_ref_known(v___x_1832_, 1);
if (lean_obj_tag(v_a_1833_) == 1)
{
lean_dec(v_a_1822_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1834_; 
v_val_1834_ = lean_ctor_get(v_a_1833_, 0);
lean_inc(v_val_1834_);
lean_dec_ref_known(v_a_1833_, 1);
v_mvarId_1254_ = v_val_1834_;
goto _start;
}
else
{
lean_object* v_val_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v_val_1836_ = lean_ctor_get(v_a_1833_, 0);
lean_inc(v_val_1836_);
lean_dec_ref_known(v_a_1833_, 1);
v___x_1837_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25);
v___x_1838_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1837_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1838_) == 0)
{
lean_dec_ref_known(v___x_1838_, 1);
v_mvarId_1254_ = v_val_1836_;
goto _start;
}
else
{
lean_dec(v_val_1836_);
lean_dec(v_declName_1253_);
return v___x_1838_;
}
}
}
else
{
lean_object* v___x_1840_; 
lean_dec(v_a_1833_);
lean_inc(v_mvarId_1254_);
v___x_1840_ = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_1254_, v_hasTrace_1269_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1840_) == 0)
{
lean_object* v_a_1841_; 
v_a_1841_ = lean_ctor_get(v___x_1840_, 0);
lean_inc(v_a_1841_);
lean_dec_ref_known(v___x_1840_, 1);
if (lean_obj_tag(v_a_1841_) == 1)
{
lean_dec(v_a_1822_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1842_; 
v_val_1842_ = lean_ctor_get(v_a_1841_, 0);
lean_inc(v_val_1842_);
lean_dec_ref_known(v_a_1841_, 1);
v_mvarId_1254_ = v_val_1842_;
goto _start;
}
else
{
lean_object* v_val_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
v_val_1844_ = lean_ctor_get(v_a_1841_, 0);
lean_inc(v_val_1844_);
lean_dec_ref_known(v_a_1841_, 1);
v___x_1845_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27);
v___x_1846_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1845_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1846_) == 0)
{
lean_dec_ref_known(v___x_1846_, 1);
v_mvarId_1254_ = v_val_1844_;
goto _start;
}
else
{
lean_dec(v_val_1844_);
lean_dec(v_declName_1253_);
return v___x_1846_;
}
}
}
else
{
lean_object* v___x_1848_; lean_object* v___x_1849_; uint8_t v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; uint8_t v___x_1853_; uint8_t v___x_1854_; uint8_t v___x_1855_; uint8_t v___x_1856_; uint8_t v___x_1857_; uint8_t v___x_1858_; uint8_t v___x_1859_; uint8_t v___x_1860_; uint8_t v___x_1861_; uint8_t v___x_1862_; uint8_t v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; 
lean_dec(v_a_1841_);
v___x_1848_ = lean_unsigned_to_nat(100000u);
v___x_1849_ = lean_unsigned_to_nat(2u);
v___x_1850_ = 0;
v___x_1851_ = lean_box(0);
v___x_1852_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1852_, 0, v___x_1848_);
lean_ctor_set(v___x_1852_, 1, v___x_1849_);
lean_ctor_set(v___x_1852_, 2, v___x_1851_);
v___x_1853_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3, v___x_1853_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 1, v_hasTrace_1269_);
v___x_1854_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 2, v___x_1854_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 3, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 4, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 5, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 6, v___x_1850_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 7, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 8, v_hasTrace_1269_);
v___x_1855_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 9, v___x_1855_);
v___x_1856_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 10, v___x_1856_);
v___x_1857_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 11, v___x_1857_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 12, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 13, v_hasTrace_1269_);
v___x_1858_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 14, v___x_1858_);
v___x_1859_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 15, v___x_1859_);
v___x_1860_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 16, v___x_1860_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 17, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 18, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 19, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 20, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 21, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 22, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 23, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 24, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 25, v_hasTrace_1269_);
v___x_1861_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 26, v___x_1861_);
v___x_1862_ = lean_unbox(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 27, v___x_1862_);
v___x_1863_ = lean_unbox(v_a_1822_);
lean_dec(v_a_1822_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 28, v___x_1863_);
v___x_1864_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1));
v___x_1865_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3);
v___x_1866_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1867_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1867_, 0, v___x_1865_);
lean_ctor_set(v___x_1867_, 1, v___x_1866_);
lean_ctor_set_uint8(v___x_1867_, sizeof(void*)*2, v_hasTrace_1269_);
v___x_1868_ = l_Lean_Options_empty;
v___x_1869_ = l_Lean_Meta_Simp_mkContext___redArg(v___x_1852_, v___x_1864_, v___x_1867_, v___x_1868_, v_a_1255_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1869_) == 0)
{
lean_object* v_a_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; 
v_a_1870_ = lean_ctor_get(v___x_1869_, 0);
lean_inc(v_a_1870_);
lean_dec_ref_known(v___x_1869_, 1);
v___x_1871_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11);
lean_inc(v_mvarId_1254_);
v___x_1872_ = l_Lean_Meta_simpTargetStar(v_mvarId_1254_, v_a_1870_, v___x_1864_, v___x_1851_, v___x_1871_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1872_) == 0)
{
lean_object* v_a_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1964_; 
v_a_1873_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1964_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1964_ == 0)
{
v___x_1875_ = v___x_1872_;
v_isShared_1876_ = v_isSharedCheck_1964_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_a_1873_);
lean_dec(v___x_1872_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1964_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v_fst_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1962_; 
v_fst_1877_ = lean_ctor_get(v_a_1873_, 0);
v_isSharedCheck_1962_ = !lean_is_exclusive(v_a_1873_);
if (v_isSharedCheck_1962_ == 0)
{
lean_object* v_unused_1963_; 
v_unused_1963_ = lean_ctor_get(v_a_1873_, 1);
lean_dec(v_unused_1963_);
v___x_1879_ = v_a_1873_;
v_isShared_1880_ = v_isSharedCheck_1962_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_fst_1877_);
lean_dec(v_a_1873_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1962_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
if (!lean_is_scalar(v_fst_1877_))
{
lean_del_object(v___x_1879_);
lean_del_object(v___x_1875_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_mvarId_1956_; 
v_mvarId_1956_ = lean_ctor_get(v_fst_1877_, 0);
lean_inc(v_mvarId_1956_);
lean_dec_ref_known(v_fst_1877_, 1);
v_mvarId_1254_ = v_mvarId_1956_;
goto _start;
}
else
{
lean_object* v_mvarId_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; 
v_mvarId_1958_ = lean_ctor_get(v_fst_1877_, 0);
lean_inc(v_mvarId_1958_);
lean_dec_ref_known(v_fst_1877_, 1);
v___x_1959_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37);
v___x_1960_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1959_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1960_) == 0)
{
lean_dec_ref_known(v___x_1960_, 1);
v_mvarId_1254_ = v_mvarId_1958_;
goto _start;
}
else
{
lean_dec(v_mvarId_1958_);
lean_dec(v_declName_1253_);
return v___x_1960_;
}
}
}
else
switch(lean_unbox(v_fst_1877_))
{
case 0:
{
lean_del_object(v___x_1879_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1881_; lean_object* v___x_1883_; 
v___x_1881_ = lean_box(0);
if (v_isShared_1876_ == 0)
{
lean_ctor_set(v___x_1875_, 0, v___x_1881_);
v___x_1883_ = v___x_1875_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v___x_1881_);
v___x_1883_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
return v___x_1883_;
}
}
else
{
lean_object* v___x_1885_; lean_object* v___x_1886_; 
lean_del_object(v___x_1875_);
v___x_1885_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29);
v___x_1886_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1885_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
return v___x_1886_;
}
}
case 1:
{
lean_object* v___x_1887_; 
lean_del_object(v___x_1875_);
lean_inc(v_declName_1253_);
lean_inc(v_mvarId_1254_);
v___x_1887_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_1254_, v_declName_1253_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1887_) == 0)
{
lean_object* v_a_1888_; 
v_a_1888_ = lean_ctor_get(v___x_1887_, 0);
lean_inc(v_a_1888_);
lean_dec_ref_known(v___x_1887_, 1);
if (lean_obj_tag(v_a_1888_) == 1)
{
lean_del_object(v___x_1879_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1889_; 
v_val_1889_ = lean_ctor_get(v_a_1888_, 0);
lean_inc(v_val_1889_);
lean_dec_ref_known(v_a_1888_, 1);
v_mvarId_1254_ = v_val_1889_;
goto _start;
}
else
{
lean_object* v_val_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
v_val_1891_ = lean_ctor_get(v_a_1888_, 0);
lean_inc(v_val_1891_);
lean_dec_ref_known(v_a_1888_, 1);
v___x_1892_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31);
v___x_1893_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1892_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1893_) == 0)
{
lean_dec_ref_known(v___x_1893_, 1);
v_mvarId_1254_ = v_val_1891_;
goto _start;
}
else
{
lean_dec(v_val_1891_);
lean_dec(v_declName_1253_);
return v___x_1893_;
}
}
}
else
{
lean_object* v___x_1895_; 
lean_dec(v_a_1888_);
lean_inc(v_mvarId_1254_);
v___x_1895_ = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1895_) == 0)
{
lean_object* v_a_1896_; lean_object* v___x_1898_; uint8_t v_isShared_1899_; uint8_t v_isSharedCheck_1939_; 
v_a_1896_ = lean_ctor_get(v___x_1895_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___x_1895_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1898_ = v___x_1895_;
v_isShared_1899_ = v_isSharedCheck_1939_;
goto v_resetjp_1897_;
}
else
{
lean_inc(v_a_1896_);
lean_dec(v___x_1895_);
v___x_1898_ = lean_box(0);
v_isShared_1899_ = v_isSharedCheck_1939_;
goto v_resetjp_1897_;
}
v_resetjp_1897_:
{
if (lean_obj_tag(v_a_1896_) == 1)
{
lean_object* v_val_1900_; lean_object* v___y_1902_; lean_object* v___y_1903_; lean_object* v___y_1904_; lean_object* v___y_1905_; 
lean_del_object(v___x_1879_);
lean_dec(v_mvarId_1254_);
v_val_1900_ = lean_ctor_get(v_a_1896_, 0);
lean_inc(v_val_1900_);
lean_dec_ref_known(v_a_1896_, 1);
if (v___x_1461_ == 0)
{
v___y_1902_ = v_a_1255_;
v___y_1903_ = v_a_1256_;
v___y_1904_ = v_a_1257_;
v___y_1905_ = v_a_1258_;
goto v___jp_1901_;
}
else
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33);
v___x_1916_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1915_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1916_) == 0)
{
lean_dec_ref_known(v___x_1916_, 1);
v___y_1902_ = v_a_1255_;
v___y_1903_ = v_a_1256_;
v___y_1904_ = v_a_1257_;
v___y_1905_ = v_a_1258_;
goto v___jp_1901_;
}
else
{
lean_dec(v_val_1900_);
lean_del_object(v___x_1898_);
lean_dec(v_declName_1253_);
return v___x_1916_;
}
}
v___jp_1901_:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; uint8_t v___x_1908_; 
v___x_1906_ = lean_array_get_size(v_val_1900_);
v___x_1907_ = lean_box(0);
v___x_1908_ = lean_nat_dec_lt(v___x_1270_, v___x_1906_);
if (v___x_1908_ == 0)
{
lean_object* v___x_1910_; 
lean_dec(v_val_1900_);
lean_dec(v_declName_1253_);
if (v_isShared_1899_ == 0)
{
lean_ctor_set(v___x_1898_, 0, v___x_1907_);
v___x_1910_ = v___x_1898_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1907_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
else
{
size_t v___x_1912_; size_t v___x_1913_; lean_object* v___x_1914_; 
lean_del_object(v___x_1898_);
v___x_1912_ = ((size_t)0ULL);
v___x_1913_ = lean_usize_of_nat(v___x_1906_);
v___x_1914_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(v_declName_1253_, v_val_1900_, v___x_1912_, v___x_1913_, v___x_1907_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_);
lean_dec(v_val_1900_);
return v___x_1914_;
}
}
}
else
{
lean_object* v___x_1917_; 
lean_del_object(v___x_1898_);
lean_dec(v_a_1896_);
lean_inc(v_mvarId_1254_);
v___x_1917_ = l_Lean_Meta_splitTarget_x3f(v_mvarId_1254_, v_hasTrace_1269_, v_hasTrace_1269_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1917_) == 0)
{
lean_object* v_a_1918_; 
v_a_1918_ = lean_ctor_get(v___x_1917_, 0);
lean_inc(v_a_1918_);
lean_dec_ref_known(v___x_1917_, 1);
if (lean_obj_tag(v_a_1918_) == 1)
{
lean_del_object(v___x_1879_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1919_; lean_object* v___x_1920_; 
v_val_1919_ = lean_ctor_get(v_a_1918_, 0);
lean_inc(v_val_1919_);
lean_dec_ref_known(v_a_1918_, 1);
v___x_1920_ = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1253_, v_val_1919_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
return v___x_1920_;
}
else
{
lean_object* v_val_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; 
v_val_1921_ = lean_ctor_get(v_a_1918_, 0);
lean_inc(v_val_1921_);
lean_dec_ref_known(v_a_1918_, 1);
v___x_1922_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35);
v___x_1923_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1922_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1923_) == 0)
{
lean_object* v___x_1924_; 
lean_dec_ref_known(v___x_1923_, 1);
v___x_1924_ = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1253_, v_val_1921_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
return v___x_1924_;
}
else
{
lean_dec(v_val_1921_);
lean_dec(v_declName_1253_);
return v___x_1923_;
}
}
}
else
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1928_; 
lean_dec(v_a_1918_);
lean_dec(v_declName_1253_);
v___x_1925_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13);
v___x_1926_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1926_, 0, v_mvarId_1254_);
if (v_isShared_1880_ == 0)
{
lean_ctor_set_tag(v___x_1879_, 8);
lean_ctor_set(v___x_1879_, 1, v___x_1926_);
lean_ctor_set(v___x_1879_, 0, v___x_1925_);
v___x_1928_ = v___x_1879_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v___x_1925_);
lean_ctor_set(v_reuseFailAlloc_1930_, 1, v___x_1926_);
v___x_1928_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
lean_object* v___x_1929_; 
v___x_1929_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1928_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
return v___x_1929_;
}
}
}
else
{
lean_object* v_a_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1938_; 
lean_del_object(v___x_1879_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1931_ = lean_ctor_get(v___x_1917_, 0);
v_isSharedCheck_1938_ = !lean_is_exclusive(v___x_1917_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1933_ = v___x_1917_;
v_isShared_1934_ = v_isSharedCheck_1938_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_a_1931_);
lean_dec(v___x_1917_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1938_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v___x_1936_; 
if (v_isShared_1934_ == 0)
{
v___x_1936_ = v___x_1933_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v_a_1931_);
v___x_1936_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
return v___x_1936_;
}
}
}
}
}
}
else
{
lean_object* v_a_1940_; lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_1947_; 
lean_del_object(v___x_1879_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1940_ = lean_ctor_get(v___x_1895_, 0);
v_isSharedCheck_1947_ = !lean_is_exclusive(v___x_1895_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1942_ = v___x_1895_;
v_isShared_1943_ = v_isSharedCheck_1947_;
goto v_resetjp_1941_;
}
else
{
lean_inc(v_a_1940_);
lean_dec(v___x_1895_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_1947_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v___x_1945_; 
if (v_isShared_1943_ == 0)
{
v___x_1945_ = v___x_1942_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v_a_1940_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
}
}
else
{
lean_object* v_a_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1955_; 
lean_del_object(v___x_1879_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1948_ = lean_ctor_get(v___x_1887_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1887_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1950_ = v___x_1887_;
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_a_1948_);
lean_dec(v___x_1887_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v___x_1953_; 
if (v_isShared_1951_ == 0)
{
v___x_1953_ = v___x_1950_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_a_1948_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
else
{
lean_object* v_a_1965_; lean_object* v___x_1967_; uint8_t v_isShared_1968_; uint8_t v_isSharedCheck_1972_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1965_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1972_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1967_ = v___x_1872_;
v_isShared_1968_ = v_isSharedCheck_1972_;
goto v_resetjp_1966_;
}
else
{
lean_inc(v_a_1965_);
lean_dec(v___x_1872_);
v___x_1967_ = lean_box(0);
v_isShared_1968_ = v_isSharedCheck_1972_;
goto v_resetjp_1966_;
}
v_resetjp_1966_:
{
lean_object* v___x_1970_; 
if (v_isShared_1968_ == 0)
{
v___x_1970_ = v___x_1967_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v_a_1965_);
v___x_1970_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
return v___x_1970_;
}
}
}
}
else
{
lean_object* v_a_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1980_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1973_ = lean_ctor_get(v___x_1869_, 0);
v_isSharedCheck_1980_ = !lean_is_exclusive(v___x_1869_);
if (v_isSharedCheck_1980_ == 0)
{
v___x_1975_ = v___x_1869_;
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_a_1973_);
lean_dec(v___x_1869_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v___x_1978_; 
if (v_isShared_1976_ == 0)
{
v___x_1978_ = v___x_1975_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_a_1973_);
v___x_1978_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
return v___x_1978_;
}
}
}
}
}
else
{
lean_object* v_a_1981_; lean_object* v___x_1983_; uint8_t v_isShared_1984_; uint8_t v_isSharedCheck_1988_; 
lean_dec(v_a_1822_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1981_ = lean_ctor_get(v___x_1840_, 0);
v_isSharedCheck_1988_ = !lean_is_exclusive(v___x_1840_);
if (v_isSharedCheck_1988_ == 0)
{
v___x_1983_ = v___x_1840_;
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
else
{
lean_inc(v_a_1981_);
lean_dec(v___x_1840_);
v___x_1983_ = lean_box(0);
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
v_resetjp_1982_:
{
lean_object* v___x_1986_; 
if (v_isShared_1984_ == 0)
{
v___x_1986_ = v___x_1983_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v_a_1981_);
v___x_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
return v___x_1986_;
}
}
}
}
}
else
{
lean_object* v_a_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_1996_; 
lean_dec(v_a_1822_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1989_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1996_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1996_ == 0)
{
v___x_1991_ = v___x_1832_;
v_isShared_1992_ = v_isSharedCheck_1996_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_a_1989_);
lean_dec(v___x_1832_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_1996_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v___x_1994_; 
if (v_isShared_1992_ == 0)
{
v___x_1994_ = v___x_1991_;
goto v_reusejp_1993_;
}
else
{
lean_object* v_reuseFailAlloc_1995_; 
v_reuseFailAlloc_1995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1995_, 0, v_a_1989_);
v___x_1994_ = v_reuseFailAlloc_1995_;
goto v_reusejp_1993_;
}
v_reusejp_1993_:
{
return v___x_1994_;
}
}
}
}
}
else
{
lean_object* v_a_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2004_; 
lean_dec(v_a_1822_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1997_ = lean_ctor_get(v___x_1824_, 0);
v_isSharedCheck_2004_ = !lean_is_exclusive(v___x_1824_);
if (v_isSharedCheck_2004_ == 0)
{
v___x_1999_ = v___x_1824_;
v_isShared_2000_ = v_isSharedCheck_2004_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_a_1997_);
lean_dec(v___x_1824_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2004_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___x_2002_; 
if (v_isShared_2000_ == 0)
{
v___x_2002_ = v___x_1999_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2003_; 
v_reuseFailAlloc_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2003_, 0, v_a_1997_);
v___x_2002_ = v_reuseFailAlloc_2003_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
return v___x_2002_;
}
}
}
}
else
{
lean_dec(v_a_1822_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
goto v___jp_1263_;
}
else
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
v___x_2005_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39);
v___x_2006_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_2005_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_2006_) == 0)
{
lean_dec_ref_known(v___x_2006_, 1);
goto v___jp_1263_;
}
else
{
return v___x_2006_;
}
}
}
}
else
{
lean_object* v_a_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2014_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_2007_ = lean_ctor_get(v___x_1821_, 0);
v_isSharedCheck_2014_ = !lean_is_exclusive(v___x_1821_);
if (v_isSharedCheck_2014_ == 0)
{
v___x_2009_ = v___x_1821_;
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_a_2007_);
lean_dec(v___x_1821_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2012_; 
if (v_isShared_2010_ == 0)
{
v___x_2012_ = v___x_2009_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_a_2007_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
return v___x_2012_;
}
}
}
}
else
{
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
goto v___jp_1260_;
}
else
{
lean_object* v___x_2015_; lean_object* v___x_2016_; 
v___x_2015_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41);
v___x_2016_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_2015_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_2016_) == 0)
{
lean_dec_ref_known(v___x_2016_, 1);
goto v___jp_1260_;
}
else
{
return v___x_2016_;
}
}
}
}
else
{
lean_object* v_a_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2024_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_2017_ = lean_ctor_get(v___x_1818_, 0);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_1818_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2019_ = v___x_1818_;
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_a_2017_);
lean_dec(v___x_1818_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v___x_2022_; 
if (v_isShared_2020_ == 0)
{
v___x_2022_ = v___x_2019_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_a_2017_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
}
}
else
{
goto v___jp_1521_;
}
}
else
{
goto v___jp_1521_;
}
v___jp_1462_:
{
lean_object* v___x_1466_; double v___x_1467_; double v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1466_ = lean_io_get_num_heartbeats();
v___x_1467_ = lean_float_of_nat(v___y_1464_);
lean_dec(v___y_1464_);
v___x_1468_ = lean_float_of_nat(v___x_1466_);
lean_dec(v___x_1466_);
v___x_1469_ = lean_box_float(v___x_1467_);
v___x_1470_ = lean_box_float(v___x_1468_);
v___x_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1469_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
v___x_1472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1472_, 0, v_a_1465_);
lean_ctor_set(v___x_1472_, 1, v___x_1471_);
v___x_1473_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_1458_, v_hasTrace_1269_, v___x_1459_, v_options_1267_, v___x_1461_, v___y_1463_, v___f_1457_, v___x_1472_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
return v___x_1473_;
}
v___jp_1474_:
{
lean_object* v___x_1478_; 
v___x_1478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1478_, 0, v_a_1477_);
v___y_1463_ = v___y_1475_;
v___y_1464_ = v___y_1476_;
v_a_1465_ = v___x_1478_;
goto v___jp_1462_;
}
v___jp_1479_:
{
lean_object* v___x_1483_; 
v___x_1483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1483_, 0, v_a_1482_);
v___y_1463_ = v___y_1480_;
v___y_1464_ = v___y_1481_;
v_a_1465_ = v___x_1483_;
goto v___jp_1462_;
}
v___jp_1484_:
{
if (lean_ptr_tag(v___y_1487_) == 0)
{
lean_object* v_a_1488_; 
v_a_1488_ = lean_ctor_get(v___y_1487_, 0);
lean_inc(v_a_1488_);
lean_dec_ref_known(v___y_1487_, 1);
v___y_1480_ = v___y_1485_;
v___y_1481_ = v___y_1486_;
v_a_1482_ = v_a_1488_;
goto v___jp_1479_;
}
else
{
lean_object* v_a_1489_; 
v_a_1489_ = lean_ctor_get(v___y_1487_, 0);
lean_inc(v_a_1489_);
lean_dec_ref_known(v___y_1487_, 1);
v___y_1475_ = v___y_1485_;
v___y_1476_ = v___y_1486_;
v_a_1477_ = v_a_1489_;
goto v___jp_1474_;
}
}
v___jp_1490_:
{
lean_object* v___x_1494_; double v___x_1495_; double v___x_1496_; double v___x_1497_; double v___x_1498_; double v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1494_ = lean_io_mono_nanos_now();
v___x_1495_ = lean_float_of_nat(v___y_1492_);
lean_dec(v___y_1492_);
v___x_1496_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1497_ = lean_float_div(v___x_1495_, v___x_1496_);
v___x_1498_ = lean_float_of_nat(v___x_1494_);
lean_dec(v___x_1494_);
v___x_1499_ = lean_float_div(v___x_1498_, v___x_1496_);
v___x_1500_ = lean_box_float(v___x_1497_);
v___x_1501_ = lean_box_float(v___x_1499_);
v___x_1502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___x_1500_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1503_, 0, v_a_1493_);
lean_ctor_set(v___x_1503_, 1, v___x_1502_);
v___x_1504_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_1458_, v_hasTrace_1269_, v___x_1459_, v_options_1267_, v___x_1461_, v___y_1491_, v___f_1457_, v___x_1503_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
return v___x_1504_;
}
v___jp_1505_:
{
lean_object* v___x_1509_; 
v___x_1509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1509_, 0, v_a_1508_);
v___y_1491_ = v___y_1506_;
v___y_1492_ = v___y_1507_;
v_a_1493_ = v___x_1509_;
goto v___jp_1490_;
}
v___jp_1510_:
{
lean_object* v___x_1514_; 
v___x_1514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1514_, 0, v_a_1513_);
v___y_1491_ = v___y_1511_;
v___y_1492_ = v___y_1512_;
v_a_1493_ = v___x_1514_;
goto v___jp_1490_;
}
v___jp_1515_:
{
if (lean_ptr_tag(v___y_1518_) == 0)
{
lean_object* v_a_1519_; 
v_a_1519_ = lean_ctor_get(v___y_1518_, 0);
lean_inc(v_a_1519_);
lean_dec_ref_known(v___y_1518_, 1);
v___y_1506_ = v___y_1516_;
v___y_1507_ = v___y_1517_;
v_a_1508_ = v_a_1519_;
goto v___jp_1505_;
}
else
{
lean_object* v_a_1520_; 
v_a_1520_ = lean_ctor_get(v___y_1518_, 0);
lean_inc(v_a_1520_);
lean_dec_ref_known(v___y_1518_, 1);
v___y_1511_ = v___y_1516_;
v___y_1512_ = v___y_1517_;
v_a_1513_ = v_a_1520_;
goto v___jp_1510_;
}
}
v___jp_1521_:
{
lean_object* v___x_1522_; 
v___x_1522_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v_a_1258_);
if (lean_ptr_tag(v___x_1522_) == 0)
{
lean_object* v_a_1523_; lean_object* v___x_1524_; uint8_t v___x_1525_; 
v_a_1523_ = lean_ctor_get(v___x_1522_, 0);
lean_inc(v_a_1523_);
lean_dec_ref_known(v___x_1522_, 1);
v___x_1524_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1525_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_1267_, v___x_1524_);
if (v___x_1525_ == 0)
{
lean_object* v___x_1526_; lean_object* v___x_1527_; 
v___x_1526_ = lean_io_mono_nanos_now();
lean_inc(v_mvarId_1254_);
v___x_1527_ = l_Lean_Elab_Eqns_tryURefl(v_mvarId_1254_, v___x_1271_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1527_) == 0)
{
lean_object* v_a_1528_; uint8_t v___x_1529_; 
v_a_1528_ = lean_ctor_get(v___x_1527_, 0);
lean_inc(v_a_1528_);
lean_dec_ref_known(v___x_1527_, 1);
v___x_1529_ = lean_unbox(v_a_1528_);
lean_dec(v_a_1528_);
if (v___x_1529_ == 0)
{
lean_object* v___x_1530_; 
lean_inc(v_mvarId_1254_);
v___x_1530_ = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1530_) == 0)
{
lean_object* v_a_1531_; uint8_t v___x_1532_; 
v_a_1531_ = lean_ctor_get(v___x_1530_, 0);
lean_inc(v_a_1531_);
lean_dec_ref_known(v___x_1530_, 1);
v___x_1532_ = lean_unbox(v_a_1531_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; 
lean_inc(v_mvarId_1254_);
v___x_1533_ = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1533_) == 0)
{
lean_object* v_a_1534_; 
v_a_1534_ = lean_ctor_get(v___x_1533_, 0);
lean_inc(v_a_1534_);
lean_dec_ref_known(v___x_1533_, 1);
if (lean_obj_tag(v_a_1534_) == 1)
{
lean_dec(v_a_1531_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1535_; lean_object* v___x_1536_; 
v_val_1535_ = lean_ctor_get(v_a_1534_, 0);
lean_inc(v_val_1535_);
lean_dec_ref_known(v_a_1534_, 1);
v___x_1536_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1535_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1536_;
goto v___jp_1515_;
}
else
{
lean_object* v_val_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; 
v_val_1537_ = lean_ctor_get(v_a_1534_, 0);
lean_inc(v_val_1537_);
lean_dec_ref_known(v_a_1534_, 1);
v___x_1538_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23);
v___x_1539_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1538_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1539_) == 0)
{
lean_object* v___x_1540_; 
lean_dec_ref_known(v___x_1539_, 1);
v___x_1540_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1537_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1540_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1541_; 
lean_dec(v_val_1537_);
lean_dec(v_declName_1253_);
v_a_1541_ = lean_ctor_get(v___x_1539_, 0);
lean_inc(v_a_1541_);
lean_dec_ref_known(v___x_1539_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1541_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v___x_1542_; 
lean_dec(v_a_1534_);
lean_inc(v_mvarId_1254_);
v___x_1542_ = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1542_) == 0)
{
lean_object* v_a_1543_; 
v_a_1543_ = lean_ctor_get(v___x_1542_, 0);
lean_inc(v_a_1543_);
lean_dec_ref_known(v___x_1542_, 1);
if (lean_obj_tag(v_a_1543_) == 1)
{
lean_dec(v_a_1531_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1544_; lean_object* v___x_1545_; 
v_val_1544_ = lean_ctor_get(v_a_1543_, 0);
lean_inc(v_val_1544_);
lean_dec_ref_known(v_a_1543_, 1);
v___x_1545_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1544_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1545_;
goto v___jp_1515_;
}
else
{
lean_object* v_val_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; 
v_val_1546_ = lean_ctor_get(v_a_1543_, 0);
lean_inc(v_val_1546_);
lean_dec_ref_known(v_a_1543_, 1);
v___x_1547_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25);
v___x_1548_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1547_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1548_) == 0)
{
lean_object* v___x_1549_; 
lean_dec_ref_known(v___x_1548_, 1);
v___x_1549_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1546_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1549_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1550_; 
lean_dec(v_val_1546_);
lean_dec(v_declName_1253_);
v_a_1550_ = lean_ctor_get(v___x_1548_, 0);
lean_inc(v_a_1550_);
lean_dec_ref_known(v___x_1548_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1550_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v___x_1551_; 
lean_dec(v_a_1543_);
lean_inc(v_mvarId_1254_);
v___x_1551_ = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_1254_, v_hasTrace_1269_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1551_) == 0)
{
lean_object* v_a_1552_; 
v_a_1552_ = lean_ctor_get(v___x_1551_, 0);
lean_inc(v_a_1552_);
lean_dec_ref_known(v___x_1551_, 1);
if (lean_obj_tag(v_a_1552_) == 1)
{
lean_dec(v_a_1531_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1553_; lean_object* v___x_1554_; 
v_val_1553_ = lean_ctor_get(v_a_1552_, 0);
lean_inc(v_val_1553_);
lean_dec_ref_known(v_a_1552_, 1);
v___x_1554_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1553_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1554_;
goto v___jp_1515_;
}
else
{
lean_object* v_val_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; 
v_val_1555_ = lean_ctor_get(v_a_1552_, 0);
lean_inc(v_val_1555_);
lean_dec_ref_known(v_a_1552_, 1);
v___x_1556_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27);
v___x_1557_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1556_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1557_) == 0)
{
lean_object* v___x_1558_; 
lean_dec_ref_known(v___x_1557_, 1);
v___x_1558_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1555_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1558_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1559_; 
lean_dec(v_val_1555_);
lean_dec(v_declName_1253_);
v_a_1559_ = lean_ctor_get(v___x_1557_, 0);
lean_inc(v_a_1559_);
lean_dec_ref_known(v___x_1557_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1559_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; uint8_t v___x_1565_; uint8_t v___x_1566_; uint8_t v___x_1567_; uint8_t v___x_1568_; uint8_t v___x_1569_; uint8_t v___x_1570_; uint8_t v___x_1571_; uint8_t v___x_1572_; uint8_t v___x_1573_; uint8_t v___x_1574_; uint8_t v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
lean_dec(v_a_1552_);
v___x_1560_ = lean_unsigned_to_nat(100000u);
v___x_1561_ = lean_unsigned_to_nat(2u);
v___x_1562_ = 0;
v___x_1563_ = lean_box(0);
v___x_1564_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1564_, 0, v___x_1560_);
lean_ctor_set(v___x_1564_, 1, v___x_1561_);
lean_ctor_set(v___x_1564_, 2, v___x_1563_);
v___x_1565_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3, v___x_1565_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 1, v_hasTrace_1269_);
v___x_1566_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 2, v___x_1566_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 3, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 4, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 5, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 6, v___x_1562_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 7, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 8, v_hasTrace_1269_);
v___x_1567_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 9, v___x_1567_);
v___x_1568_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 10, v___x_1568_);
v___x_1569_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 11, v___x_1569_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 12, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 13, v_hasTrace_1269_);
v___x_1570_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 14, v___x_1570_);
v___x_1571_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 15, v___x_1571_);
v___x_1572_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 16, v___x_1572_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 17, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 18, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 19, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 20, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 21, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 22, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 23, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 24, v_hasTrace_1269_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 25, v_hasTrace_1269_);
v___x_1573_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 26, v___x_1573_);
v___x_1574_ = lean_unbox(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 27, v___x_1574_);
v___x_1575_ = lean_unbox(v_a_1531_);
lean_dec(v_a_1531_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 28, v___x_1575_);
v___x_1576_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1));
v___x_1577_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3);
v___x_1578_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1579_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1579_, 0, v___x_1577_);
lean_ctor_set(v___x_1579_, 1, v___x_1578_);
lean_ctor_set_uint8(v___x_1579_, sizeof(void*)*2, v_hasTrace_1269_);
v___x_1580_ = l_Lean_Options_empty;
v___x_1581_ = l_Lean_Meta_Simp_mkContext___redArg(v___x_1564_, v___x_1576_, v___x_1579_, v___x_1580_, v_a_1255_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1581_) == 0)
{
lean_object* v_a_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
v_a_1582_ = lean_ctor_get(v___x_1581_, 0);
lean_inc(v_a_1582_);
lean_dec_ref_known(v___x_1581_, 1);
v___x_1583_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11);
lean_inc(v_mvarId_1254_);
v___x_1584_ = l_Lean_Meta_simpTargetStar(v_mvarId_1254_, v_a_1582_, v___x_1576_, v___x_1563_, v___x_1583_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1584_) == 0)
{
lean_object* v_a_1585_; lean_object* v_fst_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1644_; 
v_a_1585_ = lean_ctor_get(v___x_1584_, 0);
lean_inc(v_a_1585_);
lean_dec_ref_known(v___x_1584_, 1);
v_fst_1586_ = lean_ctor_get(v_a_1585_, 0);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_a_1585_);
if (v_isSharedCheck_1644_ == 0)
{
lean_object* v_unused_1645_; 
v_unused_1645_ = lean_ctor_get(v_a_1585_, 1);
lean_dec(v_unused_1645_);
v___x_1588_ = v_a_1585_;
v_isShared_1589_ = v_isSharedCheck_1644_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_fst_1586_);
lean_dec(v_a_1585_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1644_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
if (!lean_is_scalar(v_fst_1586_))
{
lean_del_object(v___x_1588_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_mvarId_1637_; lean_object* v___x_1638_; 
v_mvarId_1637_ = lean_ctor_get(v_fst_1586_, 0);
lean_inc(v_mvarId_1637_);
lean_dec_ref_known(v_fst_1586_, 1);
v___x_1638_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_mvarId_1637_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1638_;
goto v___jp_1515_;
}
else
{
lean_object* v_mvarId_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v_mvarId_1639_ = lean_ctor_get(v_fst_1586_, 0);
lean_inc(v_mvarId_1639_);
lean_dec_ref_known(v_fst_1586_, 1);
v___x_1640_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37);
v___x_1641_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1640_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1641_) == 0)
{
lean_object* v___x_1642_; 
lean_dec_ref_known(v___x_1641_, 1);
v___x_1642_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_mvarId_1639_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1642_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1643_; 
lean_dec(v_mvarId_1639_);
lean_dec(v_declName_1253_);
v_a_1643_ = lean_ctor_get(v___x_1641_, 0);
lean_inc(v_a_1643_);
lean_dec_ref_known(v___x_1641_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1643_;
goto v___jp_1510_;
}
}
}
else
switch(lean_unbox(v_fst_1586_))
{
case 0:
{
lean_del_object(v___x_1588_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1590_; 
v___x_1590_ = lean_box(0);
v___y_1506_ = v_a_1523_;
v___y_1507_ = v___x_1526_;
v_a_1508_ = v___x_1590_;
goto v___jp_1505_;
}
else
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1591_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29);
v___x_1592_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1591_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1592_;
goto v___jp_1515_;
}
}
case 1:
{
lean_object* v___x_1593_; 
lean_inc(v_declName_1253_);
lean_inc(v_mvarId_1254_);
v___x_1593_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_1254_, v_declName_1253_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1593_) == 0)
{
lean_object* v_a_1594_; 
v_a_1594_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_a_1594_);
lean_dec_ref_known(v___x_1593_, 1);
if (lean_obj_tag(v_a_1594_) == 1)
{
lean_del_object(v___x_1588_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1595_; lean_object* v___x_1596_; 
v_val_1595_ = lean_ctor_get(v_a_1594_, 0);
lean_inc(v_val_1595_);
lean_dec_ref_known(v_a_1594_, 1);
v___x_1596_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1595_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1596_;
goto v___jp_1515_;
}
else
{
lean_object* v_val_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v_val_1597_ = lean_ctor_get(v_a_1594_, 0);
lean_inc(v_val_1597_);
lean_dec_ref_known(v_a_1594_, 1);
v___x_1598_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31);
v___x_1599_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1598_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1599_) == 0)
{
lean_object* v___x_1600_; 
lean_dec_ref_known(v___x_1599_, 1);
v___x_1600_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1597_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1600_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1601_; 
lean_dec(v_val_1597_);
lean_dec(v_declName_1253_);
v_a_1601_ = lean_ctor_get(v___x_1599_, 0);
lean_inc(v_a_1601_);
lean_dec_ref_known(v___x_1599_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1601_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v___x_1602_; 
lean_dec(v_a_1594_);
lean_inc(v_mvarId_1254_);
v___x_1602_ = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1602_) == 0)
{
lean_object* v_a_1603_; 
v_a_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1602_, 1);
if (lean_obj_tag(v_a_1603_) == 1)
{
lean_del_object(v___x_1588_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
v_val_1604_ = lean_ctor_get(v_a_1603_, 0);
lean_inc(v_val_1604_);
lean_dec_ref_known(v_a_1603_, 1);
v___x_1605_ = lean_box(0);
v___x_1606_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1604_, v___x_1270_, v_declName_1253_, v___x_1605_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
lean_dec(v_val_1604_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1606_;
goto v___jp_1515_;
}
else
{
lean_object* v_val_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
v_val_1607_ = lean_ctor_get(v_a_1603_, 0);
lean_inc(v_val_1607_);
lean_dec_ref_known(v_a_1603_, 1);
v___x_1608_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33);
v___x_1609_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1608_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1609_) == 0)
{
lean_object* v_a_1610_; lean_object* v___x_1611_; 
v_a_1610_ = lean_ctor_get(v___x_1609_, 0);
lean_inc(v_a_1610_);
lean_dec_ref_known(v___x_1609_, 1);
v___x_1611_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1607_, v___x_1270_, v_declName_1253_, v_a_1610_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
lean_dec(v_val_1607_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1611_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1612_; 
lean_dec(v_val_1607_);
lean_dec(v_declName_1253_);
v_a_1612_ = lean_ctor_get(v___x_1609_, 0);
lean_inc(v_a_1612_);
lean_dec_ref_known(v___x_1609_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1612_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v___x_1613_; 
lean_dec(v_a_1603_);
lean_inc(v_mvarId_1254_);
v___x_1613_ = l_Lean_Meta_splitTarget_x3f(v_mvarId_1254_, v_hasTrace_1269_, v_hasTrace_1269_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1613_) == 0)
{
lean_object* v_a_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1633_; 
v_a_1614_ = lean_ctor_get(v___x_1613_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1613_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1616_ = v___x_1613_;
v_isShared_1617_ = v_isSharedCheck_1633_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_a_1614_);
lean_dec(v___x_1613_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1633_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
if (lean_obj_tag(v_a_1614_) == 1)
{
lean_del_object(v___x_1616_);
lean_del_object(v___x_1588_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1618_; lean_object* v___x_1619_; 
v_val_1618_ = lean_ctor_get(v_a_1614_, 0);
lean_inc(v_val_1618_);
lean_dec_ref_known(v_a_1614_, 1);
v___x_1619_ = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1253_, v_val_1618_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1619_;
goto v___jp_1515_;
}
else
{
lean_object* v_val_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; 
v_val_1620_ = lean_ctor_get(v_a_1614_, 0);
lean_inc(v_val_1620_);
lean_dec_ref_known(v_a_1614_, 1);
v___x_1621_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35);
v___x_1622_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1621_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1622_) == 0)
{
lean_object* v___x_1623_; 
lean_dec_ref_known(v___x_1622_, 1);
v___x_1623_ = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1253_, v_val_1620_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1623_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1624_; 
lean_dec(v_val_1620_);
lean_dec(v_declName_1253_);
v_a_1624_ = lean_ctor_get(v___x_1622_, 0);
lean_inc(v_a_1624_);
lean_dec_ref_known(v___x_1622_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1624_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v___x_1625_; lean_object* v___x_1627_; 
lean_dec(v_a_1614_);
lean_dec(v_declName_1253_);
v___x_1625_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13);
if (v_isShared_1617_ == 0)
{
lean_ctor_set_tag(v___x_1616_, 2);
lean_ctor_set(v___x_1616_, 0, v_mvarId_1254_);
v___x_1627_ = v___x_1616_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_mvarId_1254_);
v___x_1627_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
lean_object* v___x_1629_; 
if (v_isShared_1589_ == 0)
{
lean_ctor_set_tag(v___x_1588_, 8);
lean_ctor_set(v___x_1588_, 1, v___x_1627_);
lean_ctor_set(v___x_1588_, 0, v___x_1625_);
v___x_1629_ = v___x_1588_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v___x_1625_);
lean_ctor_set(v_reuseFailAlloc_1631_, 1, v___x_1627_);
v___x_1629_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
lean_object* v___x_1630_; 
v___x_1630_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1629_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1630_;
goto v___jp_1515_;
}
}
}
}
}
else
{
lean_object* v_a_1634_; 
lean_del_object(v___x_1588_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1634_ = lean_ctor_get(v___x_1613_, 0);
lean_inc(v_a_1634_);
lean_dec_ref_known(v___x_1613_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1634_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v_a_1635_; 
lean_del_object(v___x_1588_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1635_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_a_1635_);
lean_dec_ref_known(v___x_1602_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1635_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v_a_1636_; 
lean_del_object(v___x_1588_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1636_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_a_1636_);
lean_dec_ref_known(v___x_1593_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1636_;
goto v___jp_1510_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_a_1646_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1646_ = lean_ctor_get(v___x_1584_, 0);
lean_inc(v_a_1646_);
lean_dec_ref_known(v___x_1584_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1646_;
goto v___jp_1510_;
}
}
else
{
lean_object* v_a_1647_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1647_ = lean_ctor_get(v___x_1581_, 0);
lean_inc(v_a_1647_);
lean_dec_ref_known(v___x_1581_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1647_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v_a_1648_; 
lean_dec(v_a_1531_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1648_ = lean_ctor_get(v___x_1551_, 0);
lean_inc(v_a_1648_);
lean_dec_ref_known(v___x_1551_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1648_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v_a_1649_; 
lean_dec(v_a_1531_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1649_ = lean_ctor_get(v___x_1542_, 0);
lean_inc(v_a_1649_);
lean_dec_ref_known(v___x_1542_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1649_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v_a_1650_; 
lean_dec(v_a_1531_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1650_ = lean_ctor_get(v___x_1533_, 0);
lean_inc(v_a_1650_);
lean_dec_ref_known(v___x_1533_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1650_;
goto v___jp_1510_;
}
}
else
{
lean_dec(v_a_1531_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1651_; lean_object* v___x_1652_; 
v___x_1651_ = lean_box(0);
v___x_1652_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___x_1651_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1652_;
goto v___jp_1515_;
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1653_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39);
v___x_1654_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1653_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1654_) == 0)
{
lean_object* v_a_1655_; lean_object* v___x_1656_; 
v_a_1655_ = lean_ctor_get(v___x_1654_, 0);
lean_inc(v_a_1655_);
lean_dec_ref_known(v___x_1654_, 1);
v___x_1656_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v_a_1655_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1656_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1657_; 
v_a_1657_ = lean_ctor_get(v___x_1654_, 0);
lean_inc(v_a_1657_);
lean_dec_ref_known(v___x_1654_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1657_;
goto v___jp_1510_;
}
}
}
}
else
{
lean_object* v_a_1658_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1658_ = lean_ctor_get(v___x_1530_, 0);
lean_inc(v_a_1658_);
lean_dec_ref_known(v___x_1530_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1658_;
goto v___jp_1510_;
}
}
else
{
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1659_ = lean_box(0);
v___x_1660_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___x_1659_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1660_;
goto v___jp_1515_;
}
else
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1661_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41);
v___x_1662_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1661_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1662_) == 0)
{
lean_object* v_a_1663_; lean_object* v___x_1664_; 
v_a_1663_ = lean_ctor_get(v___x_1662_, 0);
lean_inc(v_a_1663_);
lean_dec_ref_known(v___x_1662_, 1);
v___x_1664_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v_a_1663_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1516_ = v_a_1523_;
v___y_1517_ = v___x_1526_;
v___y_1518_ = v___x_1664_;
goto v___jp_1515_;
}
else
{
lean_object* v_a_1665_; 
v_a_1665_ = lean_ctor_get(v___x_1662_, 0);
lean_inc(v_a_1665_);
lean_dec_ref_known(v___x_1662_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1665_;
goto v___jp_1510_;
}
}
}
}
else
{
lean_object* v_a_1666_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1666_ = lean_ctor_get(v___x_1527_, 0);
lean_inc(v_a_1666_);
lean_dec_ref_known(v___x_1527_, 1);
v___y_1511_ = v_a_1523_;
v___y_1512_ = v___x_1526_;
v_a_1513_ = v_a_1666_;
goto v___jp_1510_;
}
}
else
{
lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1667_ = lean_io_get_num_heartbeats();
lean_inc(v_mvarId_1254_);
v___x_1668_ = l_Lean_Elab_Eqns_tryURefl(v_mvarId_1254_, v___x_1271_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1668_) == 0)
{
lean_object* v_a_1669_; uint8_t v___x_1670_; 
v_a_1669_ = lean_ctor_get(v___x_1668_, 0);
lean_inc(v_a_1669_);
lean_dec_ref_known(v___x_1668_, 1);
v___x_1670_ = lean_unbox(v_a_1669_);
lean_dec(v_a_1669_);
if (v___x_1670_ == 0)
{
lean_object* v___x_1671_; 
lean_inc(v_mvarId_1254_);
v___x_1671_ = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1671_) == 0)
{
lean_object* v_a_1672_; uint8_t v___x_1673_; 
v_a_1672_ = lean_ctor_get(v___x_1671_, 0);
lean_inc(v_a_1672_);
lean_dec_ref_known(v___x_1671_, 1);
v___x_1673_ = lean_unbox(v_a_1672_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; 
lean_inc(v_mvarId_1254_);
v___x_1674_ = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1674_) == 0)
{
lean_object* v_a_1675_; 
v_a_1675_ = lean_ctor_get(v___x_1674_, 0);
lean_inc(v_a_1675_);
lean_dec_ref_known(v___x_1674_, 1);
if (lean_obj_tag(v_a_1675_) == 1)
{
lean_dec(v_a_1672_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1676_; lean_object* v___x_1677_; 
v_val_1676_ = lean_ctor_get(v_a_1675_, 0);
lean_inc(v_val_1676_);
lean_dec_ref_known(v_a_1675_, 1);
v___x_1677_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1676_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1677_;
goto v___jp_1484_;
}
else
{
lean_object* v_val_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v_val_1678_ = lean_ctor_get(v_a_1675_, 0);
lean_inc(v_val_1678_);
lean_dec_ref_known(v_a_1675_, 1);
v___x_1679_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__23);
v___x_1680_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1679_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1680_) == 0)
{
lean_object* v___x_1681_; 
lean_dec_ref_known(v___x_1680_, 1);
v___x_1681_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1678_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1681_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1682_; 
lean_dec(v_val_1678_);
lean_dec(v_declName_1253_);
v_a_1682_ = lean_ctor_get(v___x_1680_, 0);
lean_inc(v_a_1682_);
lean_dec_ref_known(v___x_1680_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1682_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v___x_1683_; 
lean_dec(v_a_1675_);
lean_inc(v_mvarId_1254_);
v___x_1683_ = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1683_) == 0)
{
lean_object* v_a_1684_; 
v_a_1684_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_a_1684_);
lean_dec_ref_known(v___x_1683_, 1);
if (lean_obj_tag(v_a_1684_) == 1)
{
lean_dec(v_a_1672_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1685_; lean_object* v___x_1686_; 
v_val_1685_ = lean_ctor_get(v_a_1684_, 0);
lean_inc(v_val_1685_);
lean_dec_ref_known(v_a_1684_, 1);
v___x_1686_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1685_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1686_;
goto v___jp_1484_;
}
else
{
lean_object* v_val_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v_val_1687_ = lean_ctor_get(v_a_1684_, 0);
lean_inc(v_val_1687_);
lean_dec_ref_known(v_a_1684_, 1);
v___x_1688_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__25);
v___x_1689_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1688_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1689_) == 0)
{
lean_object* v___x_1690_; 
lean_dec_ref_known(v___x_1689_, 1);
v___x_1690_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1687_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1690_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1691_; 
lean_dec(v_val_1687_);
lean_dec(v_declName_1253_);
v_a_1691_ = lean_ctor_get(v___x_1689_, 0);
lean_inc(v_a_1691_);
lean_dec_ref_known(v___x_1689_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1691_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v___x_1692_; 
lean_dec(v_a_1684_);
lean_inc(v_mvarId_1254_);
v___x_1692_ = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_1254_, v___x_1525_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1692_) == 0)
{
lean_object* v_a_1693_; 
v_a_1693_ = lean_ctor_get(v___x_1692_, 0);
lean_inc(v_a_1693_);
lean_dec_ref_known(v___x_1692_, 1);
if (lean_obj_tag(v_a_1693_) == 1)
{
lean_dec(v_a_1672_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1694_; lean_object* v___x_1695_; 
v_val_1694_ = lean_ctor_get(v_a_1693_, 0);
lean_inc(v_val_1694_);
lean_dec_ref_known(v_a_1693_, 1);
v___x_1695_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1694_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1695_;
goto v___jp_1484_;
}
else
{
lean_object* v_val_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v_val_1696_ = lean_ctor_get(v_a_1693_, 0);
lean_inc(v_val_1696_);
lean_dec_ref_known(v_a_1693_, 1);
v___x_1697_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__27);
v___x_1698_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1697_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1698_) == 0)
{
lean_object* v___x_1699_; 
lean_dec_ref_known(v___x_1698_, 1);
v___x_1699_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1696_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1699_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1700_; 
lean_dec(v_val_1696_);
lean_dec(v_declName_1253_);
v_a_1700_ = lean_ctor_get(v___x_1698_, 0);
lean_inc(v_a_1700_);
lean_dec_ref_known(v___x_1698_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1700_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v___x_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; uint8_t v___x_1706_; uint8_t v___x_1707_; uint8_t v___x_1708_; uint8_t v___x_1709_; uint8_t v___x_1710_; uint8_t v___x_1711_; uint8_t v___x_1712_; uint8_t v___x_1713_; uint8_t v___x_1714_; uint8_t v___x_1715_; uint8_t v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
lean_dec(v_a_1693_);
v___x_1701_ = lean_unsigned_to_nat(100000u);
v___x_1702_ = lean_unsigned_to_nat(2u);
v___x_1703_ = 0;
v___x_1704_ = lean_box(0);
v___x_1705_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1705_, 0, v___x_1701_);
lean_ctor_set(v___x_1705_, 1, v___x_1702_);
lean_ctor_set(v___x_1705_, 2, v___x_1704_);
v___x_1706_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3, v___x_1706_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 1, v___x_1525_);
v___x_1707_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 2, v___x_1707_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 3, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 4, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 5, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 6, v___x_1703_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 7, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 8, v___x_1525_);
v___x_1708_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 9, v___x_1708_);
v___x_1709_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 10, v___x_1709_);
v___x_1710_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 11, v___x_1710_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 12, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 13, v___x_1525_);
v___x_1711_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 14, v___x_1711_);
v___x_1712_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 15, v___x_1712_);
v___x_1713_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 16, v___x_1713_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 17, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 18, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 19, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 20, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 21, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 22, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 23, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 24, v___x_1525_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 25, v___x_1525_);
v___x_1714_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 26, v___x_1714_);
v___x_1715_ = lean_unbox(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 27, v___x_1715_);
v___x_1716_ = lean_unbox(v_a_1672_);
lean_dec(v_a_1672_);
lean_ctor_set_uint8(v___x_1705_, sizeof(void*)*3 + 28, v___x_1716_);
v___x_1717_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__1));
v___x_1718_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__3);
v___x_1719_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__5);
v___x_1720_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1720_, 0, v___x_1718_);
lean_ctor_set(v___x_1720_, 1, v___x_1719_);
lean_ctor_set_uint8(v___x_1720_, sizeof(void*)*2, v___x_1525_);
v___x_1721_ = l_Lean_Options_empty;
v___x_1722_ = l_Lean_Meta_Simp_mkContext___redArg(v___x_1705_, v___x_1717_, v___x_1720_, v___x_1721_, v_a_1255_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1722_) == 0)
{
lean_object* v_a_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v_a_1723_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1723_);
lean_dec_ref_known(v___x_1722_, 1);
v___x_1724_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__11);
lean_inc(v_mvarId_1254_);
v___x_1725_ = l_Lean_Meta_simpTargetStar(v_mvarId_1254_, v_a_1723_, v___x_1717_, v___x_1704_, v___x_1724_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1725_) == 0)
{
lean_object* v_a_1726_; lean_object* v_fst_1727_; lean_object* v___x_1729_; uint8_t v_isShared_1730_; uint8_t v_isSharedCheck_1785_; 
v_a_1726_ = lean_ctor_get(v___x_1725_, 0);
lean_inc(v_a_1726_);
lean_dec_ref_known(v___x_1725_, 1);
v_fst_1727_ = lean_ctor_get(v_a_1726_, 0);
v_isSharedCheck_1785_ = !lean_is_exclusive(v_a_1726_);
if (v_isSharedCheck_1785_ == 0)
{
lean_object* v_unused_1786_; 
v_unused_1786_ = lean_ctor_get(v_a_1726_, 1);
lean_dec(v_unused_1786_);
v___x_1729_ = v_a_1726_;
v_isShared_1730_ = v_isSharedCheck_1785_;
goto v_resetjp_1728_;
}
else
{
lean_inc(v_fst_1727_);
lean_dec(v_a_1726_);
v___x_1729_ = lean_box(0);
v_isShared_1730_ = v_isSharedCheck_1785_;
goto v_resetjp_1728_;
}
v_resetjp_1728_:
{
if (!lean_is_scalar(v_fst_1727_))
{
lean_del_object(v___x_1729_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_mvarId_1778_; lean_object* v___x_1779_; 
v_mvarId_1778_ = lean_ctor_get(v_fst_1727_, 0);
lean_inc(v_mvarId_1778_);
lean_dec_ref_known(v_fst_1727_, 1);
v___x_1779_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_mvarId_1778_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1779_;
goto v___jp_1484_;
}
else
{
lean_object* v_mvarId_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
v_mvarId_1780_ = lean_ctor_get(v_fst_1727_, 0);
lean_inc(v_mvarId_1780_);
lean_dec_ref_known(v_fst_1727_, 1);
v___x_1781_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__37);
v___x_1782_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1781_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1782_) == 0)
{
lean_object* v___x_1783_; 
lean_dec_ref_known(v___x_1782_, 1);
v___x_1783_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_mvarId_1780_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1783_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1784_; 
lean_dec(v_mvarId_1780_);
lean_dec(v_declName_1253_);
v_a_1784_ = lean_ctor_get(v___x_1782_, 0);
lean_inc(v_a_1784_);
lean_dec_ref_known(v___x_1782_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1784_;
goto v___jp_1474_;
}
}
}
else
switch(lean_unbox(v_fst_1727_))
{
case 0:
{
lean_del_object(v___x_1729_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1731_; 
v___x_1731_ = lean_box(0);
v___y_1480_ = v_a_1523_;
v___y_1481_ = v___x_1667_;
v_a_1482_ = v___x_1731_;
goto v___jp_1479_;
}
else
{
lean_object* v___x_1732_; lean_object* v___x_1733_; 
v___x_1732_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__29);
v___x_1733_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1732_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1733_;
goto v___jp_1484_;
}
}
case 1:
{
lean_object* v___x_1734_; 
lean_inc(v_declName_1253_);
lean_inc(v_mvarId_1254_);
v___x_1734_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f(v_mvarId_1254_, v_declName_1253_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1734_) == 0)
{
lean_object* v_a_1735_; 
v_a_1735_ = lean_ctor_get(v___x_1734_, 0);
lean_inc(v_a_1735_);
lean_dec_ref_known(v___x_1734_, 1);
if (lean_obj_tag(v_a_1735_) == 1)
{
lean_del_object(v___x_1729_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1736_; lean_object* v___x_1737_; 
v_val_1736_ = lean_ctor_get(v_a_1735_, 0);
lean_inc(v_val_1736_);
lean_dec_ref_known(v_a_1735_, 1);
v___x_1737_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1736_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1737_;
goto v___jp_1484_;
}
else
{
lean_object* v_val_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
v_val_1738_ = lean_ctor_get(v_a_1735_, 0);
lean_inc(v_val_1738_);
lean_dec_ref_known(v_a_1735_, 1);
v___x_1739_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__31);
v___x_1740_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1739_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1740_) == 0)
{
lean_object* v___x_1741_; 
lean_dec_ref_known(v___x_1740_, 1);
v___x_1741_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_1253_, v_val_1738_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1741_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1742_; 
lean_dec(v_val_1738_);
lean_dec(v_declName_1253_);
v_a_1742_ = lean_ctor_get(v___x_1740_, 0);
lean_inc(v_a_1742_);
lean_dec_ref_known(v___x_1740_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1742_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v___x_1743_; 
lean_dec(v_a_1735_);
lean_inc(v_mvarId_1254_);
v___x_1743_ = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1743_) == 0)
{
lean_object* v_a_1744_; 
v_a_1744_ = lean_ctor_get(v___x_1743_, 0);
lean_inc(v_a_1744_);
lean_dec_ref_known(v___x_1743_, 1);
if (lean_obj_tag(v_a_1744_) == 1)
{
lean_del_object(v___x_1729_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
v_val_1745_ = lean_ctor_get(v_a_1744_, 0);
lean_inc(v_val_1745_);
lean_dec_ref_known(v_a_1744_, 1);
v___x_1746_ = lean_box(0);
v___x_1747_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1745_, v___x_1270_, v_declName_1253_, v___x_1746_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
lean_dec(v_val_1745_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1747_;
goto v___jp_1484_;
}
else
{
lean_object* v_val_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
v_val_1748_ = lean_ctor_get(v_a_1744_, 0);
lean_inc(v_val_1748_);
lean_dec_ref_known(v_a_1744_, 1);
v___x_1749_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__33);
v___x_1750_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1749_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1750_) == 0)
{
lean_object* v_a_1751_; lean_object* v___x_1752_; 
v_a_1751_ = lean_ctor_get(v___x_1750_, 0);
lean_inc(v_a_1751_);
lean_dec_ref_known(v___x_1750_, 1);
v___x_1752_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_1748_, v___x_1270_, v_declName_1253_, v_a_1751_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
lean_dec(v_val_1748_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1752_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1753_; 
lean_dec(v_val_1748_);
lean_dec(v_declName_1253_);
v_a_1753_ = lean_ctor_get(v___x_1750_, 0);
lean_inc(v_a_1753_);
lean_dec_ref_known(v___x_1750_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1753_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v___x_1754_; 
lean_dec(v_a_1744_);
lean_inc(v_mvarId_1254_);
v___x_1754_ = l_Lean_Meta_splitTarget_x3f(v_mvarId_1254_, v___x_1525_, v___x_1525_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1754_) == 0)
{
lean_object* v_a_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1774_; 
v_a_1755_ = lean_ctor_get(v___x_1754_, 0);
v_isSharedCheck_1774_ = !lean_is_exclusive(v___x_1754_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1757_ = v___x_1754_;
v_isShared_1758_ = v_isSharedCheck_1774_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_a_1755_);
lean_dec(v___x_1754_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1774_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
if (lean_obj_tag(v_a_1755_) == 1)
{
lean_del_object(v___x_1757_);
lean_del_object(v___x_1729_);
lean_dec(v_mvarId_1254_);
if (v___x_1461_ == 0)
{
lean_object* v_val_1759_; lean_object* v___x_1760_; 
v_val_1759_ = lean_ctor_get(v_a_1755_, 0);
lean_inc(v_val_1759_);
lean_dec_ref_known(v_a_1755_, 1);
v___x_1760_ = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1253_, v_val_1759_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1760_;
goto v___jp_1484_;
}
else
{
lean_object* v_val_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; 
v_val_1761_ = lean_ctor_get(v_a_1755_, 0);
lean_inc(v_val_1761_);
lean_dec_ref_known(v_a_1755_, 1);
v___x_1762_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__35);
v___x_1763_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1762_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1763_) == 0)
{
lean_object* v___x_1764_; 
lean_dec_ref_known(v___x_1763_, 1);
v___x_1764_ = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_1253_, v_val_1761_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1764_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1765_; 
lean_dec(v_val_1761_);
lean_dec(v_declName_1253_);
v_a_1765_ = lean_ctor_get(v___x_1763_, 0);
lean_inc(v_a_1765_);
lean_dec_ref_known(v___x_1763_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1765_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v___x_1766_; lean_object* v___x_1768_; 
lean_dec(v_a_1755_);
lean_dec(v_declName_1253_);
v___x_1766_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__13);
if (v_isShared_1758_ == 0)
{
lean_ctor_set_tag(v___x_1757_, 2);
lean_ctor_set(v___x_1757_, 0, v_mvarId_1254_);
v___x_1768_ = v___x_1757_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v_mvarId_1254_);
v___x_1768_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
lean_object* v___x_1770_; 
if (v_isShared_1730_ == 0)
{
lean_ctor_set_tag(v___x_1729_, 8);
lean_ctor_set(v___x_1729_, 1, v___x_1768_);
lean_ctor_set(v___x_1729_, 0, v___x_1766_);
v___x_1770_ = v___x_1729_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v___x_1766_);
lean_ctor_set(v_reuseFailAlloc_1772_, 1, v___x_1768_);
v___x_1770_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_1770_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1771_;
goto v___jp_1484_;
}
}
}
}
}
else
{
lean_object* v_a_1775_; 
lean_del_object(v___x_1729_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1775_ = lean_ctor_get(v___x_1754_, 0);
lean_inc(v_a_1775_);
lean_dec_ref_known(v___x_1754_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1775_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v_a_1776_; 
lean_del_object(v___x_1729_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1776_ = lean_ctor_get(v___x_1743_, 0);
lean_inc(v_a_1776_);
lean_dec_ref_known(v___x_1743_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1776_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v_a_1777_; 
lean_del_object(v___x_1729_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1777_ = lean_ctor_get(v___x_1734_, 0);
lean_inc(v_a_1777_);
lean_dec_ref_known(v___x_1734_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1777_;
goto v___jp_1474_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_a_1787_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1787_ = lean_ctor_get(v___x_1725_, 0);
lean_inc(v_a_1787_);
lean_dec_ref_known(v___x_1725_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1787_;
goto v___jp_1474_;
}
}
else
{
lean_object* v_a_1788_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1788_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1788_);
lean_dec_ref_known(v___x_1722_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1788_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v_a_1789_; 
lean_dec(v_a_1672_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1789_ = lean_ctor_get(v___x_1692_, 0);
lean_inc(v_a_1789_);
lean_dec_ref_known(v___x_1692_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1789_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v_a_1790_; 
lean_dec(v_a_1672_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1790_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_a_1790_);
lean_dec_ref_known(v___x_1683_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1790_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v_a_1791_; 
lean_dec(v_a_1672_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1791_ = lean_ctor_get(v___x_1674_, 0);
lean_inc(v_a_1791_);
lean_dec_ref_known(v___x_1674_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1791_;
goto v___jp_1474_;
}
}
else
{
lean_dec(v_a_1672_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___x_1792_ = lean_box(0);
v___x_1793_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___x_1792_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1793_;
goto v___jp_1484_;
}
else
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1794_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__39);
v___x_1795_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1794_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1795_) == 0)
{
lean_object* v_a_1796_; lean_object* v___x_1797_; 
v_a_1796_ = lean_ctor_get(v___x_1795_, 0);
lean_inc(v_a_1796_);
lean_dec_ref_known(v___x_1795_, 1);
v___x_1797_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v_a_1796_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1797_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1798_; 
v_a_1798_ = lean_ctor_get(v___x_1795_, 0);
lean_inc(v_a_1798_);
lean_dec_ref_known(v___x_1795_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1798_;
goto v___jp_1474_;
}
}
}
}
else
{
lean_object* v_a_1799_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1799_ = lean_ctor_get(v___x_1671_, 0);
lean_inc(v_a_1799_);
lean_dec_ref_known(v___x_1671_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1799_;
goto v___jp_1474_;
}
}
else
{
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1800_ = lean_box(0);
v___x_1801_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v___x_1800_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1801_;
goto v___jp_1484_;
}
else
{
lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1802_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__41);
v___x_1803_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_1458_, v___x_1802_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
if (lean_ptr_tag(v___x_1803_) == 0)
{
lean_object* v_a_1804_; lean_object* v___x_1805_; 
v_a_1804_ = lean_ctor_get(v___x_1803_, 0);
lean_inc(v_a_1804_);
lean_dec_ref_known(v___x_1803_, 1);
v___x_1805_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__1(v_a_1804_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v___y_1485_ = v_a_1523_;
v___y_1486_ = v___x_1667_;
v___y_1487_ = v___x_1805_;
goto v___jp_1484_;
}
else
{
lean_object* v_a_1806_; 
v_a_1806_ = lean_ctor_get(v___x_1803_, 0);
lean_inc(v_a_1806_);
lean_dec_ref_known(v___x_1803_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1806_;
goto v___jp_1474_;
}
}
}
}
else
{
lean_object* v_a_1807_; 
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1807_ = lean_ctor_get(v___x_1668_, 0);
lean_inc(v_a_1807_);
lean_dec_ref_known(v___x_1668_, 1);
v___y_1475_ = v_a_1523_;
v___y_1476_ = v___x_1667_;
v_a_1477_ = v_a_1807_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v_a_1808_; lean_object* v___x_1810_; uint8_t v_isShared_1811_; uint8_t v_isSharedCheck_1815_; 
lean_dec_ref(v___f_1457_);
lean_dec(v_mvarId_1254_);
lean_dec(v_declName_1253_);
v_a_1808_ = lean_ctor_get(v___x_1522_, 0);
v_isSharedCheck_1815_ = !lean_is_exclusive(v___x_1522_);
if (v_isSharedCheck_1815_ == 0)
{
v___x_1810_ = v___x_1522_;
v_isShared_1811_ = v_isSharedCheck_1815_;
goto v_resetjp_1809_;
}
else
{
lean_inc(v_a_1808_);
lean_dec(v___x_1522_);
v___x_1810_ = lean_box(0);
v_isShared_1811_ = v_isSharedCheck_1815_;
goto v_resetjp_1809_;
}
v_resetjp_1809_:
{
lean_object* v___x_1813_; 
if (v_isShared_1811_ == 0)
{
v___x_1813_ = v___x_1810_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1814_; 
v_reuseFailAlloc_1814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1814_, 0, v_a_1808_);
v___x_1813_ = v_reuseFailAlloc_1814_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
return v___x_1813_;
}
}
}
}
}
v___jp_1260_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1261_ = lean_box(0);
v___x_1262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1261_);
return v___x_1262_;
}
v___jp_1263_:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = lean_box(0);
v___x_1265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1265_, 0, v___x_1264_);
return v___x_1265_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(lean_object* v_declName_2025_, lean_object* v_as_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_){
_start:
{
if (!lean_is_scalar(v_as_2026_))
{
lean_object* v_head_2034_; lean_object* v_tail_2035_; lean_object* v___x_2036_; 
v_head_2034_ = lean_ctor_get(v_as_2026_, 0);
lean_inc(v_head_2034_);
v_tail_2035_ = lean_ctor_get(v_as_2026_, 1);
lean_inc(v_tail_2035_);
lean_dec_ref_known(v_as_2026_, 2);
lean_inc(v_declName_2025_);
v___x_2036_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2025_, v_head_2034_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
if (lean_ptr_tag(v___x_2036_) == 0)
{
lean_dec_ref_known(v___x_2036_, 1);
v_as_2026_ = v_tail_2035_;
goto _start;
}
else
{
lean_dec(v_tail_2035_);
lean_dec(v_declName_2025_);
return v___x_2036_;
}
}
else
{
lean_object* v___x_2032_; lean_object* v___x_2033_; 
lean_dec(v_declName_2025_);
v___x_2032_ = lean_box(0);
v___x_2033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2032_);
return v___x_2033_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2___boxed(lean_object* v_declName_2038_, lean_object* v_as_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_){
_start:
{
lean_object* v_res_2045_; 
v_res_2045_ = l_List_forM___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__2(v_declName_2038_, v_as_2039_, v___y_2040_, v___y_2041_, v___y_2042_, v___y_2043_);
lean_dec(v___y_2043_);
lean_dec_ref(v___y_2042_);
lean_dec(v___y_2041_);
lean_dec_ref(v___y_2040_);
return v_res_2045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5___boxed(lean_object* v_val_2046_, lean_object* v___x_2047_, lean_object* v_declName_2048_, lean_object* v_____r_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___lam__5(v_val_2046_, v___x_2047_, v_declName_2048_, v_____r_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
lean_dec(v___x_2047_);
lean_dec_ref(v_val_2046_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1___boxed(lean_object* v_declName_2056_, lean_object* v_as_2057_, lean_object* v_i_2058_, lean_object* v_stop_2059_, lean_object* v_b_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_){
_start:
{
size_t v_i_boxed_2066_; size_t v_stop_boxed_2067_; lean_object* v_res_2068_; 
v_i_boxed_2066_ = lean_unbox_usize(v_i_2058_);
lean_dec(v_i_2058_);
v_stop_boxed_2067_ = lean_unbox_usize(v_stop_2059_);
lean_dec(v_stop_2059_);
v_res_2068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__1(v_declName_2056_, v_as_2057_, v_i_boxed_2066_, v_stop_boxed_2067_, v_b_2060_, v___y_2061_, v___y_2062_, v___y_2063_, v___y_2064_);
lean_dec(v___y_2064_);
lean_dec_ref(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec_ref(v___y_2061_);
lean_dec_ref(v_as_2057_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___boxed(lean_object* v_declName_2069_, lean_object* v_mvarId_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_, lean_object* v_a_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_){
_start:
{
lean_object* v_res_2076_; 
v_res_2076_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2069_, v_mvarId_2070_, v_a_2071_, v_a_2072_, v_a_2073_, v_a_2074_);
lean_dec(v_a_2074_);
lean_dec_ref(v_a_2073_);
lean_dec(v_a_2072_);
lean_dec_ref(v_a_2071_);
return v_res_2076_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6(lean_object* v_00_u03b1_2077_, lean_object* v_x_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_){
_start:
{
lean_object* v___x_2084_; 
v___x_2084_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_x_2078_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___boxed(lean_object* v_00_u03b1_2085_, lean_object* v_x_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_){
_start:
{
lean_object* v_res_2092_; 
v_res_2092_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6(v_00_u03b1_2085_, v_x_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_);
lean_dec(v___y_2090_);
lean_dec_ref(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v___y_2087_);
return v_res_2092_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(lean_object* v_constName_2093_, uint8_t v_skipRealize_2094_, lean_object* v___y_2095_){
_start:
{
lean_object* v___x_2097_; lean_object* v_env_2098_; uint8_t v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; 
v___x_2097_ = lean_st_ref_get(v___y_2095_);
v_env_2098_ = lean_ctor_get(v___x_2097_, 0);
lean_inc_ref(v_env_2098_);
lean_dec(v___x_2097_);
v___x_2099_ = l_Lean_Environment_contains(v_env_2098_, v_constName_2093_, v_skipRealize_2094_);
lean_dec_ref(v_env_2098_);
v___x_2100_ = lean_box(v___x_2099_);
v___x_2101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2101_, 0, v___x_2100_);
return v___x_2101_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg___boxed(lean_object* v_constName_2102_, lean_object* v_skipRealize_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_){
_start:
{
uint8_t v_skipRealize_boxed_2106_; lean_object* v_res_2107_; 
v_skipRealize_boxed_2106_ = lean_unbox(v_skipRealize_2103_);
v_res_2107_ = l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(v_constName_2102_, v_skipRealize_boxed_2106_, v___y_2104_);
lean_dec(v___y_2104_);
lean_dec(v_constName_2102_);
return v_res_2107_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0(lean_object* v_constName_2108_, uint8_t v_skipRealize_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_){
_start:
{
lean_object* v___x_2115_; 
v___x_2115_ = l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(v_constName_2108_, v_skipRealize_2109_, v___y_2113_);
return v___x_2115_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___boxed(lean_object* v_constName_2116_, lean_object* v_skipRealize_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
uint8_t v_skipRealize_boxed_2123_; lean_object* v_res_2124_; 
v_skipRealize_boxed_2123_ = lean_unbox(v_skipRealize_2117_);
v_res_2124_ = l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0(v_constName_2116_, v_skipRealize_boxed_2123_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_);
lean_dec(v___y_2121_);
lean_dec_ref(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
lean_dec(v_constName_2116_);
return v_res_2124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0(lean_object* v_snd_2125_, lean_object* v___x_2126_, lean_object* v___x_2127_, lean_object* v_snd_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_){
_start:
{
lean_object* v___x_2134_; 
lean_inc_ref(v_snd_2125_);
v___x_2134_ = l_Lean_Meta_mkCongrArg(v_snd_2125_, v___x_2126_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
if (lean_ptr_tag(v___x_2134_) == 0)
{
lean_object* v_a_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v_a_2135_ = lean_ctor_get(v___x_2134_, 0);
lean_inc(v_a_2135_);
lean_dec_ref_known(v___x_2134_, 1);
v___x_2136_ = l_Lean_Expr_app___override(v_snd_2125_, v___x_2127_);
v___x_2137_ = l_Lean_MVarId_replaceTargetEq(v_snd_2128_, v___x_2136_, v_a_2135_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
return v___x_2137_;
}
else
{
lean_object* v_a_2138_; lean_object* v___x_2140_; uint8_t v_isShared_2141_; uint8_t v_isSharedCheck_2145_; 
lean_dec(v_snd_2128_);
lean_dec_ref(v___x_2127_);
lean_dec_ref(v_snd_2125_);
v_a_2138_ = lean_ctor_get(v___x_2134_, 0);
v_isSharedCheck_2145_ = !lean_is_exclusive(v___x_2134_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2140_ = v___x_2134_;
v_isShared_2141_ = v_isSharedCheck_2145_;
goto v_resetjp_2139_;
}
else
{
lean_inc(v_a_2138_);
lean_dec(v___x_2134_);
v___x_2140_ = lean_box(0);
v_isShared_2141_ = v_isSharedCheck_2145_;
goto v_resetjp_2139_;
}
v_resetjp_2139_:
{
lean_object* v___x_2143_; 
if (v_isShared_2141_ == 0)
{
v___x_2143_ = v___x_2140_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v_a_2138_);
v___x_2143_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
return v___x_2143_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0___boxed(lean_object* v_snd_2146_, lean_object* v___x_2147_, lean_object* v___x_2148_, lean_object* v_snd_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v_res_2155_; 
v_res_2155_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0(v_snd_2146_, v___x_2147_, v___x_2148_, v_snd_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_);
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
return v_res_2155_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__2));
v___x_2161_ = l_Lean_stringToMessageData(v___x_2160_);
return v___x_2161_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5(void){
_start:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2163_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__4));
v___x_2164_ = l_Lean_stringToMessageData(v___x_2163_);
return v___x_2164_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8(void){
_start:
{
lean_object* v___x_2167_; lean_object* v___x_2168_; 
v___x_2167_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__7));
v___x_2168_ = l_Lean_stringToMessageData(v___x_2167_);
return v___x_2168_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10(void){
_start:
{
lean_object* v___x_2170_; lean_object* v___x_2171_; 
v___x_2170_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__9));
v___x_2171_ = l_Lean_stringToMessageData(v___x_2170_);
return v___x_2171_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12(void){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
v___x_2173_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__11));
v___x_2174_ = l_Lean_stringToMessageData(v___x_2173_);
return v___x_2174_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14(void){
_start:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; 
v___x_2176_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__13));
v___x_2177_ = l_Lean_stringToMessageData(v___x_2176_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1(lean_object* v_mvarId_2178_, lean_object* v___x_2179_, lean_object* v_cls_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_){
_start:
{
lean_object* v___x_2186_; 
lean_inc(v_mvarId_2178_);
v___x_2186_ = l_Lean_MVarId_getType(v_mvarId_2178_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
if (lean_ptr_tag(v___x_2186_) == 0)
{
lean_object* v_a_2187_; lean_object* v___x_2188_; 
v_a_2187_ = lean_ctor_get(v___x_2186_, 0);
lean_inc(v_a_2187_);
lean_dec_ref_known(v___x_2186_, 1);
v___x_2188_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS(v_a_2187_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
if (lean_ptr_tag(v___x_2188_) == 0)
{
lean_object* v_a_2189_; lean_object* v_fst_2190_; lean_object* v_snd_2191_; lean_object* v___x_2193_; uint8_t v_isShared_2194_; uint8_t v_isSharedCheck_2356_; 
v_a_2189_ = lean_ctor_get(v___x_2188_, 0);
lean_inc(v_a_2189_);
lean_dec_ref_known(v___x_2188_, 1);
v_fst_2190_ = lean_ctor_get(v_a_2189_, 0);
v_snd_2191_ = lean_ctor_get(v_a_2189_, 1);
v_isSharedCheck_2356_ = !lean_is_exclusive(v_a_2189_);
if (v_isSharedCheck_2356_ == 0)
{
v___x_2193_ = v_a_2189_;
v_isShared_2194_ = v_isSharedCheck_2356_;
goto v_resetjp_2192_;
}
else
{
lean_inc(v_snd_2191_);
lean_inc(v_fst_2190_);
lean_dec(v_a_2189_);
v___x_2193_ = lean_box(0);
v_isShared_2194_ = v_isSharedCheck_2356_;
goto v_resetjp_2192_;
}
v_resetjp_2192_:
{
lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v___y_2199_; uint8_t v___y_2200_; lean_object* v___y_2201_; lean_object* v___y_2202_; lean_object* v___y_2203_; lean_object* v___y_2204_; lean_object* v___y_2237_; lean_object* v___y_2238_; lean_object* v___y_2239_; lean_object* v___y_2240_; lean_object* v___y_2241_; uint8_t v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2325_; uint8_t v___x_2352_; 
v___x_2276_ = l_Lean_Expr_getAppFn(v_fst_2190_);
v___x_2277_ = l_Lean_Expr_constName_x21(v___x_2276_);
v___x_2278_ = l_Lean_Expr_constLevels_x21(v___x_2276_);
lean_dec_ref(v___x_2276_);
v___x_2279_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__6));
v___x_2280_ = l_Lean_Name_str___override(v___x_2277_, v___x_2279_);
v___x_2352_ = l_Lean_Expr_isApp(v_fst_2190_);
if (v___x_2352_ == 0)
{
lean_object* v___x_2353_; 
lean_dec(v_fst_2190_);
v___x_2353_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5));
v___y_2325_ = v___x_2353_;
goto v___jp_2324_;
}
else
{
lean_object* v___x_2354_; lean_object* v___x_2355_; 
v___x_2354_ = l_Lean_Expr_getAppNumArgs(v_fst_2190_);
v___x_2355_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2354_, v_fst_2190_);
lean_dec(v_fst_2190_);
lean_dec(v___x_2354_);
v___y_2325_ = v___x_2355_;
goto v___jp_2324_;
}
v___jp_2195_:
{
lean_object* v___x_2205_; 
lean_inc_ref(v___y_2197_);
v___x_2205_ = lean_infer_type(v___y_2197_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_);
if (lean_ptr_tag(v___x_2205_) == 0)
{
lean_object* v_a_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v_a_2206_ = lean_ctor_get(v___x_2205_, 0);
lean_inc(v_a_2206_);
lean_dec_ref_known(v___x_2205_, 1);
v___x_2207_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__1));
v___x_2208_ = l_Lean_MVarId_define(v_mvarId_2178_, v___x_2207_, v_a_2206_, v___y_2197_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_);
if (lean_ptr_tag(v___x_2208_) == 0)
{
lean_object* v_a_2209_; lean_object* v___x_2210_; 
v_a_2209_ = lean_ctor_get(v___x_2208_, 0);
lean_inc(v_a_2209_);
lean_dec_ref_known(v___x_2208_, 1);
v___x_2210_ = l_Lean_Meta_intro1Core(v_a_2209_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_);
if (lean_ptr_tag(v___x_2210_) == 0)
{
lean_object* v_a_2211_; lean_object* v_fst_2212_; lean_object* v_snd_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___f_2218_; lean_object* v___x_2219_; 
v_a_2211_ = lean_ctor_get(v___x_2210_, 0);
lean_inc(v_a_2211_);
lean_dec_ref_known(v___x_2210_, 1);
v_fst_2212_ = lean_ctor_get(v_a_2211_, 0);
lean_inc(v_fst_2212_);
v_snd_2213_ = lean_ctor_get(v_a_2211_, 1);
lean_inc_n(v_snd_2213_, 2);
lean_dec(v_a_2211_);
v___x_2214_ = l_Lean_Expr_appFn_x21(v___y_2199_);
lean_dec_ref(v___y_2199_);
v___x_2215_ = l_Lean_mkFVar(v_fst_2212_);
v___x_2216_ = l_Lean_Expr_app___override(v___x_2214_, v___x_2215_);
v___x_2217_ = l_Lean_mkAppN(v___y_2196_, v___y_2198_);
lean_dec_ref(v___y_2198_);
v___f_2218_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2218_, 0, v_snd_2191_);
lean_closure_set(v___f_2218_, 1, v___x_2217_);
lean_closure_set(v___f_2218_, 2, v___x_2216_);
lean_closure_set(v___f_2218_, 3, v_snd_2213_);
v___x_2219_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_snd_2213_, v___f_2218_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_);
return v___x_2219_;
}
else
{
lean_object* v_a_2220_; lean_object* v___x_2222_; uint8_t v_isShared_2223_; uint8_t v_isSharedCheck_2227_; 
lean_dec_ref(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec_ref(v___y_2196_);
lean_dec(v_snd_2191_);
v_a_2220_ = lean_ctor_get(v___x_2210_, 0);
v_isSharedCheck_2227_ = !lean_is_exclusive(v___x_2210_);
if (v_isSharedCheck_2227_ == 0)
{
v___x_2222_ = v___x_2210_;
v_isShared_2223_ = v_isSharedCheck_2227_;
goto v_resetjp_2221_;
}
else
{
lean_inc(v_a_2220_);
lean_dec(v___x_2210_);
v___x_2222_ = lean_box(0);
v_isShared_2223_ = v_isSharedCheck_2227_;
goto v_resetjp_2221_;
}
v_resetjp_2221_:
{
lean_object* v___x_2225_; 
if (v_isShared_2223_ == 0)
{
v___x_2225_ = v___x_2222_;
goto v_reusejp_2224_;
}
else
{
lean_object* v_reuseFailAlloc_2226_; 
v_reuseFailAlloc_2226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2226_, 0, v_a_2220_);
v___x_2225_ = v_reuseFailAlloc_2226_;
goto v_reusejp_2224_;
}
v_reusejp_2224_:
{
return v___x_2225_;
}
}
}
}
else
{
lean_dec_ref(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec_ref(v___y_2196_);
lean_dec(v_snd_2191_);
return v___x_2208_;
}
}
else
{
lean_object* v_a_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2235_; 
lean_dec_ref(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec_ref(v___y_2197_);
lean_dec_ref(v___y_2196_);
lean_dec(v_snd_2191_);
lean_dec(v_mvarId_2178_);
v_a_2228_ = lean_ctor_get(v___x_2205_, 0);
v_isSharedCheck_2235_ = !lean_is_exclusive(v___x_2205_);
if (v_isSharedCheck_2235_ == 0)
{
v___x_2230_ = v___x_2205_;
v_isShared_2231_ = v_isSharedCheck_2235_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_a_2228_);
lean_dec(v___x_2205_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2235_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
lean_object* v___x_2233_; 
if (v_isShared_2231_ == 0)
{
v___x_2233_ = v___x_2230_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2234_; 
v_reuseFailAlloc_2234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2234_, 0, v_a_2228_);
v___x_2233_ = v_reuseFailAlloc_2234_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
return v___x_2233_;
}
}
}
}
v___jp_2236_:
{
lean_object* v_toCold_2246_; lean_object* v_options_2247_; lean_object* v_inheritedTraceOptions_2248_; uint8_t v_hasTrace_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; 
v_toCold_2246_ = lean_ctor_get(v___y_2239_, 0);
v_options_2247_ = lean_ctor_get(v_toCold_2246_, 2);
v_inheritedTraceOptions_2248_ = lean_ctor_get(v_toCold_2246_, 11);
v_hasTrace_2249_ = lean_ctor_get_uint8(v_options_2247_, sizeof(void*)*1);
v___x_2250_ = lean_array_get_size(v___y_2245_);
v___x_2251_ = lean_unsigned_to_nat(1u);
v___x_2252_ = lean_nat_sub(v___x_2250_, v___x_2251_);
v___x_2253_ = lean_array_get(v___x_2179_, v___y_2245_, v___x_2252_);
lean_dec(v___x_2252_);
lean_dec_ref(v___y_2245_);
if (v_hasTrace_2249_ == 0)
{
lean_del_object(v___x_2193_);
lean_dec(v_cls_2180_);
v___y_2196_ = v___y_2237_;
v___y_2197_ = v___x_2253_;
v___y_2198_ = v___y_2238_;
v___y_2199_ = v___y_2240_;
v___y_2200_ = v___y_2242_;
v___y_2201_ = v___y_2244_;
v___y_2202_ = v___y_2243_;
v___y_2203_ = v___y_2239_;
v___y_2204_ = v___y_2241_;
goto v___jp_2195_;
}
else
{
lean_object* v___x_2254_; lean_object* v___x_2255_; uint8_t v___x_2256_; 
v___x_2254_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20));
lean_inc(v_cls_2180_);
v___x_2255_ = l_Lean_Name_append(v___x_2254_, v_cls_2180_);
v___x_2256_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2248_, v_options_2247_, v___x_2255_);
lean_dec(v___x_2255_);
if (v___x_2256_ == 0)
{
lean_del_object(v___x_2193_);
lean_dec(v_cls_2180_);
v___y_2196_ = v___y_2237_;
v___y_2197_ = v___x_2253_;
v___y_2198_ = v___y_2238_;
v___y_2199_ = v___y_2240_;
v___y_2200_ = v___y_2242_;
v___y_2201_ = v___y_2244_;
v___y_2202_ = v___y_2243_;
v___y_2203_ = v___y_2239_;
v___y_2204_ = v___y_2241_;
goto v___jp_2195_;
}
else
{
lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2261_; 
v___x_2257_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__3);
v___x_2258_ = lean_unsigned_to_nat(30u);
lean_inc(v___x_2253_);
v___x_2259_ = l_Lean_inlineExpr(v___x_2253_, v___x_2258_);
if (v_isShared_2194_ == 0)
{
lean_ctor_set_tag(v___x_2193_, 8);
lean_ctor_set(v___x_2193_, 1, v___x_2259_);
lean_ctor_set(v___x_2193_, 0, v___x_2257_);
v___x_2261_ = v___x_2193_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v___x_2257_);
lean_ctor_set(v_reuseFailAlloc_2275_, 1, v___x_2259_);
v___x_2261_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; 
v___x_2262_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__5);
v___x_2263_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2263_, 0, v___x_2261_);
lean_ctor_set(v___x_2263_, 1, v___x_2262_);
lean_inc_ref(v___y_2240_);
v___x_2264_ = l_Lean_indentExpr(v___y_2240_);
v___x_2265_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2265_, 0, v___x_2263_);
lean_ctor_set(v___x_2265_, 1, v___x_2264_);
v___x_2266_ = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0(v_cls_2180_, v___x_2265_, v___y_2244_, v___y_2243_, v___y_2239_, v___y_2241_);
if (lean_ptr_tag(v___x_2266_) == 0)
{
lean_dec_ref_known(v___x_2266_, 1);
v___y_2196_ = v___y_2237_;
v___y_2197_ = v___x_2253_;
v___y_2198_ = v___y_2238_;
v___y_2199_ = v___y_2240_;
v___y_2200_ = v___y_2242_;
v___y_2201_ = v___y_2244_;
v___y_2202_ = v___y_2243_;
v___y_2203_ = v___y_2239_;
v___y_2204_ = v___y_2241_;
goto v___jp_2195_;
}
else
{
lean_object* v_a_2267_; lean_object* v___x_2269_; uint8_t v_isShared_2270_; uint8_t v_isSharedCheck_2274_; 
lean_dec(v___x_2253_);
lean_dec_ref(v___y_2240_);
lean_dec_ref(v___y_2238_);
lean_dec_ref(v___y_2237_);
lean_dec(v_snd_2191_);
lean_dec(v_mvarId_2178_);
v_a_2267_ = lean_ctor_get(v___x_2266_, 0);
v_isSharedCheck_2274_ = !lean_is_exclusive(v___x_2266_);
if (v_isSharedCheck_2274_ == 0)
{
v___x_2269_ = v___x_2266_;
v_isShared_2270_ = v_isSharedCheck_2274_;
goto v_resetjp_2268_;
}
else
{
lean_inc(v_a_2267_);
lean_dec(v___x_2266_);
v___x_2269_ = lean_box(0);
v_isShared_2270_ = v_isSharedCheck_2274_;
goto v_resetjp_2268_;
}
v_resetjp_2268_:
{
lean_object* v___x_2272_; 
if (v_isShared_2270_ == 0)
{
v___x_2272_ = v___x_2269_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v_a_2267_);
v___x_2272_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
return v___x_2272_;
}
}
}
}
}
}
}
v___jp_2281_:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; 
lean_inc(v___x_2280_);
v___x_2287_ = l_Lean_mkConst(v___x_2280_, v___x_2278_);
lean_inc_ref(v___x_2287_);
v___x_2288_ = lean_infer_type(v___x_2287_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_);
if (lean_ptr_tag(v___x_2288_) == 0)
{
lean_object* v_a_2289_; lean_object* v___x_2290_; 
v_a_2289_ = lean_ctor_get(v___x_2288_, 0);
lean_inc(v_a_2289_);
lean_dec_ref_known(v___x_2288_, 1);
v___x_2290_ = l_Lean_Meta_instantiateForall(v_a_2289_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_);
if (lean_ptr_tag(v___x_2290_) == 0)
{
lean_object* v_a_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; uint8_t v___x_2294_; 
v_a_2291_ = lean_ctor_get(v___x_2290_, 0);
lean_inc(v_a_2291_);
lean_dec_ref_known(v___x_2290_, 1);
v___x_2292_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS___closed__1));
v___x_2293_ = lean_unsigned_to_nat(3u);
v___x_2294_ = l_Lean_Expr_isAppOfArity(v_a_2291_, v___x_2292_, v___x_2293_);
if (v___x_2294_ == 0)
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; 
lean_dec(v_a_2291_);
lean_dec_ref(v___x_2287_);
lean_dec_ref(v___y_2282_);
lean_del_object(v___x_2193_);
lean_dec(v_snd_2191_);
lean_dec(v_cls_2180_);
v___x_2295_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__8);
v___x_2296_ = l_Lean_MessageData_ofName(v___x_2280_);
v___x_2297_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2297_, 0, v___x_2295_);
lean_ctor_set(v___x_2297_, 1, v___x_2296_);
v___x_2298_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__10);
v___x_2299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2297_);
lean_ctor_set(v___x_2299_, 1, v___x_2298_);
v___x_2300_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2300_, 0, v_mvarId_2178_);
v___x_2301_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2301_, 0, v___x_2299_);
lean_ctor_set(v___x_2301_, 1, v___x_2300_);
v___x_2302_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_2301_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_);
return v___x_2302_;
}
else
{
lean_object* v___x_2303_; uint8_t v___x_2304_; 
lean_dec(v___x_2280_);
v___x_2303_ = l_Lean_Expr_appArg_x21(v_a_2291_);
lean_dec(v_a_2291_);
v___x_2304_ = l_Lean_Expr_isApp(v___x_2303_);
if (v___x_2304_ == 0)
{
lean_object* v___x_2305_; 
v___x_2305_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go___redArg___closed__5));
v___y_2237_ = v___x_2287_;
v___y_2238_ = v___y_2282_;
v___y_2239_ = v___y_2285_;
v___y_2240_ = v___x_2303_;
v___y_2241_ = v___y_2286_;
v___y_2242_ = v___x_2294_;
v___y_2243_ = v___y_2284_;
v___y_2244_ = v___y_2283_;
v___y_2245_ = v___x_2305_;
goto v___jp_2236_;
}
else
{
lean_object* v___x_2306_; lean_object* v___x_2307_; 
v___x_2306_ = l_Lean_Expr_getAppNumArgs(v___x_2303_);
v___x_2307_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2306_, v___x_2303_);
lean_dec(v___x_2306_);
v___y_2237_ = v___x_2287_;
v___y_2238_ = v___y_2282_;
v___y_2239_ = v___y_2285_;
v___y_2240_ = v___x_2303_;
v___y_2241_ = v___y_2286_;
v___y_2242_ = v___x_2294_;
v___y_2243_ = v___y_2284_;
v___y_2244_ = v___y_2283_;
v___y_2245_ = v___x_2307_;
goto v___jp_2236_;
}
}
}
else
{
lean_object* v_a_2308_; lean_object* v___x_2310_; uint8_t v_isShared_2311_; uint8_t v_isSharedCheck_2315_; 
lean_dec_ref(v___x_2287_);
lean_dec_ref(v___y_2282_);
lean_dec(v___x_2280_);
lean_del_object(v___x_2193_);
lean_dec(v_snd_2191_);
lean_dec(v_cls_2180_);
lean_dec(v_mvarId_2178_);
v_a_2308_ = lean_ctor_get(v___x_2290_, 0);
v_isSharedCheck_2315_ = !lean_is_exclusive(v___x_2290_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2310_ = v___x_2290_;
v_isShared_2311_ = v_isSharedCheck_2315_;
goto v_resetjp_2309_;
}
else
{
lean_inc(v_a_2308_);
lean_dec(v___x_2290_);
v___x_2310_ = lean_box(0);
v_isShared_2311_ = v_isSharedCheck_2315_;
goto v_resetjp_2309_;
}
v_resetjp_2309_:
{
lean_object* v___x_2313_; 
if (v_isShared_2311_ == 0)
{
v___x_2313_ = v___x_2310_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v_a_2308_);
v___x_2313_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
return v___x_2313_;
}
}
}
}
else
{
lean_object* v_a_2316_; lean_object* v___x_2318_; uint8_t v_isShared_2319_; uint8_t v_isSharedCheck_2323_; 
lean_dec_ref(v___x_2287_);
lean_dec_ref(v___y_2282_);
lean_dec(v___x_2280_);
lean_del_object(v___x_2193_);
lean_dec(v_snd_2191_);
lean_dec(v_cls_2180_);
lean_dec(v_mvarId_2178_);
v_a_2316_ = lean_ctor_get(v___x_2288_, 0);
v_isSharedCheck_2323_ = !lean_is_exclusive(v___x_2288_);
if (v_isSharedCheck_2323_ == 0)
{
v___x_2318_ = v___x_2288_;
v_isShared_2319_ = v_isSharedCheck_2323_;
goto v_resetjp_2317_;
}
else
{
lean_inc(v_a_2316_);
lean_dec(v___x_2288_);
v___x_2318_ = lean_box(0);
v_isShared_2319_ = v_isSharedCheck_2323_;
goto v_resetjp_2317_;
}
v_resetjp_2317_:
{
lean_object* v___x_2321_; 
if (v_isShared_2319_ == 0)
{
v___x_2321_ = v___x_2318_;
goto v_reusejp_2320_;
}
else
{
lean_object* v_reuseFailAlloc_2322_; 
v_reuseFailAlloc_2322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2322_, 0, v_a_2316_);
v___x_2321_ = v_reuseFailAlloc_2322_;
goto v_reusejp_2320_;
}
v_reusejp_2320_:
{
return v___x_2321_;
}
}
}
}
v___jp_2324_:
{
uint8_t v___x_2326_; lean_object* v___x_2327_; lean_object* v_a_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2351_; 
v___x_2326_ = 1;
v___x_2327_ = l_Lean_hasConst___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold_spec__0___redArg(v___x_2280_, v___x_2326_, v___y_2184_);
v_a_2328_ = lean_ctor_get(v___x_2327_, 0);
v_isSharedCheck_2351_ = !lean_is_exclusive(v___x_2327_);
if (v_isSharedCheck_2351_ == 0)
{
v___x_2330_ = v___x_2327_;
v_isShared_2331_ = v_isSharedCheck_2351_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_a_2328_);
lean_dec(v___x_2327_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2351_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
uint8_t v___x_2332_; 
v___x_2332_ = lean_unbox(v_a_2328_);
lean_dec(v_a_2328_);
if (v___x_2332_ == 0)
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2339_; 
lean_dec_ref(v___y_2325_);
lean_dec(v___x_2278_);
lean_del_object(v___x_2193_);
lean_dec(v_snd_2191_);
lean_dec(v_cls_2180_);
v___x_2333_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__12);
v___x_2334_ = l_Lean_MessageData_ofName(v___x_2280_);
v___x_2335_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2335_, 0, v___x_2333_);
lean_ctor_set(v___x_2335_, 1, v___x_2334_);
v___x_2336_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___closed__14);
v___x_2337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2335_);
lean_ctor_set(v___x_2337_, 1, v___x_2336_);
if (v_isShared_2331_ == 0)
{
lean_ctor_set_tag(v___x_2330_, 2);
lean_ctor_set(v___x_2330_, 0, v_mvarId_2178_);
v___x_2339_ = v___x_2330_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_mvarId_2178_);
v___x_2339_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v_a_2342_; lean_object* v___x_2344_; uint8_t v_isShared_2345_; uint8_t v_isSharedCheck_2349_; 
v___x_2340_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2337_);
lean_ctor_set(v___x_2340_, 1, v___x_2339_);
v___x_2341_ = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__0___redArg(v___x_2340_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
v_a_2342_ = lean_ctor_get(v___x_2341_, 0);
v_isSharedCheck_2349_ = !lean_is_exclusive(v___x_2341_);
if (v_isSharedCheck_2349_ == 0)
{
v___x_2344_ = v___x_2341_;
v_isShared_2345_ = v_isSharedCheck_2349_;
goto v_resetjp_2343_;
}
else
{
lean_inc(v_a_2342_);
lean_dec(v___x_2341_);
v___x_2344_ = lean_box(0);
v_isShared_2345_ = v_isSharedCheck_2349_;
goto v_resetjp_2343_;
}
v_resetjp_2343_:
{
lean_object* v___x_2347_; 
if (v_isShared_2345_ == 0)
{
v___x_2347_ = v___x_2344_;
goto v_reusejp_2346_;
}
else
{
lean_object* v_reuseFailAlloc_2348_; 
v_reuseFailAlloc_2348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2348_, 0, v_a_2342_);
v___x_2347_ = v_reuseFailAlloc_2348_;
goto v_reusejp_2346_;
}
v_reusejp_2346_:
{
return v___x_2347_;
}
}
}
}
else
{
lean_del_object(v___x_2330_);
v___y_2282_ = v___y_2325_;
v___y_2283_ = v___y_2181_;
v___y_2284_ = v___y_2182_;
v___y_2285_ = v___y_2183_;
v___y_2286_ = v___y_2184_;
goto v___jp_2281_;
}
}
}
}
}
else
{
lean_object* v_a_2357_; lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2364_; 
lean_dec(v_cls_2180_);
lean_dec(v_mvarId_2178_);
v_a_2357_ = lean_ctor_get(v___x_2188_, 0);
v_isSharedCheck_2364_ = !lean_is_exclusive(v___x_2188_);
if (v_isSharedCheck_2364_ == 0)
{
v___x_2359_ = v___x_2188_;
v_isShared_2360_ = v_isSharedCheck_2364_;
goto v_resetjp_2358_;
}
else
{
lean_inc(v_a_2357_);
lean_dec(v___x_2188_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2364_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
lean_object* v___x_2362_; 
if (v_isShared_2360_ == 0)
{
v___x_2362_ = v___x_2359_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v_a_2357_);
v___x_2362_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
return v___x_2362_;
}
}
}
}
else
{
lean_object* v_a_2365_; lean_object* v___x_2367_; uint8_t v_isShared_2368_; uint8_t v_isSharedCheck_2372_; 
lean_dec(v_cls_2180_);
lean_dec(v_mvarId_2178_);
v_a_2365_ = lean_ctor_get(v___x_2186_, 0);
v_isSharedCheck_2372_ = !lean_is_exclusive(v___x_2186_);
if (v_isSharedCheck_2372_ == 0)
{
v___x_2367_ = v___x_2186_;
v_isShared_2368_ = v_isSharedCheck_2372_;
goto v_resetjp_2366_;
}
else
{
lean_inc(v_a_2365_);
lean_dec(v___x_2186_);
v___x_2367_ = lean_box(0);
v_isShared_2368_ = v_isSharedCheck_2372_;
goto v_resetjp_2366_;
}
v_resetjp_2366_:
{
lean_object* v___x_2370_; 
if (v_isShared_2368_ == 0)
{
v___x_2370_ = v___x_2367_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v_a_2365_);
v___x_2370_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
return v___x_2370_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___boxed(lean_object* v_mvarId_2373_, lean_object* v___x_2374_, lean_object* v_cls_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_){
_start:
{
lean_object* v_res_2381_; 
v_res_2381_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1(v_mvarId_2373_, v___x_2374_, v_cls_2375_, v___y_2376_, v___y_2377_, v___y_2378_, v___y_2379_);
lean_dec(v___y_2379_);
lean_dec_ref(v___y_2378_);
lean_dec(v___y_2377_);
lean_dec_ref(v___y_2376_);
lean_dec_ref(v___x_2374_);
return v_res_2381_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; 
v___x_2383_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__0));
v___x_2384_ = l_Lean_stringToMessageData(v___x_2383_);
return v___x_2384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2(lean_object* v_mvarId_2385_, lean_object* v_x_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_){
_start:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; 
v___x_2392_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___closed__1);
v___x_2393_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2393_, 0, v_mvarId_2385_);
v___x_2394_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2394_, 0, v___x_2392_);
lean_ctor_set(v___x_2394_, 1, v___x_2393_);
v___x_2395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2395_, 0, v___x_2394_);
return v___x_2395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___boxed(lean_object* v_mvarId_2396_, lean_object* v_x_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_){
_start:
{
lean_object* v_res_2403_; 
v_res_2403_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2(v_mvarId_2396_, v_x_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_);
lean_dec(v___y_2401_);
lean_dec_ref(v___y_2400_);
lean_dec(v___y_2399_);
lean_dec_ref(v___y_2398_);
lean_dec_ref(v_x_2397_);
return v_res_2403_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold(lean_object* v_declName_2404_, lean_object* v_mvarId_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_){
_start:
{
lean_object* v_toCold_2411_; lean_object* v_options_2412_; lean_object* v_inheritedTraceOptions_2413_; uint8_t v_hasTrace_2414_; lean_object* v___x_2415_; lean_object* v_cls_2416_; lean_object* v___f_2417_; 
v_toCold_2411_ = lean_ctor_get(v_a_2408_, 0);
v_options_2412_ = lean_ctor_get(v_toCold_2411_, 2);
v_inheritedTraceOptions_2413_ = lean_ctor_get(v_toCold_2411_, 11);
v_hasTrace_2414_ = lean_ctor_get_uint8(v_options_2412_, sizeof(void*)*1);
v___x_2415_ = l_Lean_instInhabitedExpr;
v_cls_2416_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
lean_inc(v_mvarId_2405_);
v___f_2417_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__1___boxed), 8, 3);
lean_closure_set(v___f_2417_, 0, v_mvarId_2405_);
lean_closure_set(v___f_2417_, 1, v___x_2415_);
lean_closure_set(v___f_2417_, 2, v_cls_2416_);
if (v_hasTrace_2414_ == 0)
{
lean_object* v___x_2418_; 
v___x_2418_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_2405_, v___f_2417_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
if (lean_ptr_tag(v___x_2418_) == 0)
{
lean_object* v_a_2419_; lean_object* v___x_2420_; 
v_a_2419_ = lean_ctor_get(v___x_2418_, 0);
lean_inc(v_a_2419_);
lean_dec_ref_known(v___x_2418_, 1);
v___x_2420_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2404_, v_a_2419_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
return v___x_2420_;
}
else
{
lean_object* v_a_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2428_; 
lean_dec(v_declName_2404_);
v_a_2421_ = lean_ctor_get(v___x_2418_, 0);
v_isSharedCheck_2428_ = !lean_is_exclusive(v___x_2418_);
if (v_isSharedCheck_2428_ == 0)
{
v___x_2423_ = v___x_2418_;
v_isShared_2424_ = v_isSharedCheck_2428_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_a_2421_);
lean_dec(v___x_2418_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2428_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v___x_2426_; 
if (v_isShared_2424_ == 0)
{
v___x_2426_ = v___x_2423_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v_a_2421_);
v___x_2426_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
return v___x_2426_;
}
}
}
}
else
{
lean_object* v___f_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; uint8_t v___x_2432_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v_a_2436_; lean_object* v___y_2449_; lean_object* v___y_2450_; lean_object* v_a_2451_; lean_object* v___y_2454_; lean_object* v___y_2455_; lean_object* v_a_2456_; lean_object* v___y_2466_; lean_object* v___y_2467_; lean_object* v_a_2468_; 
lean_inc(v_mvarId_2405_);
v___f_2429_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___lam__2___boxed), 7, 1);
lean_closure_set(v___f_2429_, 0, v_mvarId_2405_);
v___x_2430_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0));
v___x_2431_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21);
v___x_2432_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2413_, v_options_2412_, v___x_2431_);
if (v___x_2432_ == 0)
{
lean_object* v___x_2503_; uint8_t v___x_2504_; 
v___x_2503_ = l_Lean_trace_profiler;
v___x_2504_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_2412_, v___x_2503_);
if (v___x_2504_ == 0)
{
lean_object* v___x_2505_; 
lean_dec_ref(v___f_2429_);
v___x_2505_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_2405_, v___f_2417_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
if (lean_ptr_tag(v___x_2505_) == 0)
{
lean_object* v_a_2506_; lean_object* v___x_2507_; 
v_a_2506_ = lean_ctor_get(v___x_2505_, 0);
lean_inc(v_a_2506_);
lean_dec_ref_known(v___x_2505_, 1);
v___x_2507_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2404_, v_a_2506_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
return v___x_2507_;
}
else
{
lean_object* v_a_2508_; lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2515_; 
lean_dec(v_declName_2404_);
v_a_2508_ = lean_ctor_get(v___x_2505_, 0);
v_isSharedCheck_2515_ = !lean_is_exclusive(v___x_2505_);
if (v_isSharedCheck_2515_ == 0)
{
v___x_2510_ = v___x_2505_;
v_isShared_2511_ = v_isSharedCheck_2515_;
goto v_resetjp_2509_;
}
else
{
lean_inc(v_a_2508_);
lean_dec(v___x_2505_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2515_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v___x_2513_; 
if (v_isShared_2511_ == 0)
{
v___x_2513_ = v___x_2510_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v_a_2508_);
v___x_2513_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
return v___x_2513_;
}
}
}
}
else
{
goto v___jp_2470_;
}
}
else
{
goto v___jp_2470_;
}
v___jp_2433_:
{
lean_object* v___x_2437_; double v___x_2438_; double v___x_2439_; double v___x_2440_; double v___x_2441_; double v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2437_ = lean_io_mono_nanos_now();
v___x_2438_ = lean_float_of_nat(v___y_2434_);
lean_dec(v___y_2434_);
v___x_2439_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2440_ = lean_float_div(v___x_2438_, v___x_2439_);
v___x_2441_ = lean_float_of_nat(v___x_2437_);
lean_dec(v___x_2437_);
v___x_2442_ = lean_float_div(v___x_2441_, v___x_2439_);
v___x_2443_ = lean_box_float(v___x_2440_);
v___x_2444_ = lean_box_float(v___x_2442_);
v___x_2445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2445_, 0, v___x_2443_);
lean_ctor_set(v___x_2445_, 1, v___x_2444_);
v___x_2446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2446_, 0, v_a_2436_);
lean_ctor_set(v___x_2446_, 1, v___x_2445_);
v___x_2447_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_2416_, v_hasTrace_2414_, v___x_2430_, v_options_2412_, v___x_2432_, v___y_2435_, v___f_2429_, v___x_2446_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
return v___x_2447_;
}
v___jp_2448_:
{
lean_object* v___x_2452_; 
v___x_2452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2452_, 0, v_a_2451_);
v___y_2434_ = v___y_2449_;
v___y_2435_ = v___y_2450_;
v_a_2436_ = v___x_2452_;
goto v___jp_2433_;
}
v___jp_2453_:
{
lean_object* v___x_2457_; double v___x_2458_; double v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; 
v___x_2457_ = lean_io_get_num_heartbeats();
v___x_2458_ = lean_float_of_nat(v___y_2455_);
lean_dec(v___y_2455_);
v___x_2459_ = lean_float_of_nat(v___x_2457_);
lean_dec(v___x_2457_);
v___x_2460_ = lean_box_float(v___x_2458_);
v___x_2461_ = lean_box_float(v___x_2459_);
v___x_2462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2462_, 0, v___x_2460_);
lean_ctor_set(v___x_2462_, 1, v___x_2461_);
v___x_2463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2463_, 0, v_a_2456_);
lean_ctor_set(v___x_2463_, 1, v___x_2462_);
v___x_2464_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5(v_cls_2416_, v_hasTrace_2414_, v___x_2430_, v_options_2412_, v___x_2432_, v___y_2454_, v___f_2429_, v___x_2463_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
return v___x_2464_;
}
v___jp_2465_:
{
lean_object* v___x_2469_; 
v___x_2469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2469_, 0, v_a_2468_);
v___y_2454_ = v___y_2466_;
v___y_2455_ = v___y_2467_;
v_a_2456_ = v___x_2469_;
goto v___jp_2453_;
}
v___jp_2470_:
{
lean_object* v___x_2471_; lean_object* v_a_2472_; lean_object* v___x_2473_; uint8_t v___x_2474_; 
v___x_2471_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v_a_2409_);
v_a_2472_ = lean_ctor_get(v___x_2471_, 0);
lean_inc(v_a_2472_);
lean_dec_ref(v___x_2471_);
v___x_2473_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2474_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_2412_, v___x_2473_);
if (v___x_2474_ == 0)
{
lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2475_ = lean_io_mono_nanos_now();
v___x_2476_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_2405_, v___f_2417_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
if (lean_ptr_tag(v___x_2476_) == 0)
{
lean_object* v_a_2477_; lean_object* v___x_2478_; 
v_a_2477_ = lean_ctor_get(v___x_2476_, 0);
lean_inc(v_a_2477_);
lean_dec_ref_known(v___x_2476_, 1);
v___x_2478_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2404_, v_a_2477_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
if (lean_ptr_tag(v___x_2478_) == 0)
{
lean_object* v_a_2479_; lean_object* v___x_2481_; uint8_t v_isShared_2482_; uint8_t v_isSharedCheck_2486_; 
v_a_2479_ = lean_ctor_get(v___x_2478_, 0);
v_isSharedCheck_2486_ = !lean_is_exclusive(v___x_2478_);
if (v_isSharedCheck_2486_ == 0)
{
v___x_2481_ = v___x_2478_;
v_isShared_2482_ = v_isSharedCheck_2486_;
goto v_resetjp_2480_;
}
else
{
lean_inc(v_a_2479_);
lean_dec(v___x_2478_);
v___x_2481_ = lean_box(0);
v_isShared_2482_ = v_isSharedCheck_2486_;
goto v_resetjp_2480_;
}
v_resetjp_2480_:
{
lean_object* v___x_2484_; 
if (v_isShared_2482_ == 0)
{
lean_ctor_set_tag(v___x_2481_, 1);
v___x_2484_ = v___x_2481_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v_a_2479_);
v___x_2484_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
v___y_2434_ = v___x_2475_;
v___y_2435_ = v_a_2472_;
v_a_2436_ = v___x_2484_;
goto v___jp_2433_;
}
}
}
else
{
lean_object* v_a_2487_; 
v_a_2487_ = lean_ctor_get(v___x_2478_, 0);
lean_inc(v_a_2487_);
lean_dec_ref_known(v___x_2478_, 1);
v___y_2449_ = v___x_2475_;
v___y_2450_ = v_a_2472_;
v_a_2451_ = v_a_2487_;
goto v___jp_2448_;
}
}
else
{
lean_object* v_a_2488_; 
lean_dec(v_declName_2404_);
v_a_2488_ = lean_ctor_get(v___x_2476_, 0);
lean_inc(v_a_2488_);
lean_dec_ref_known(v___x_2476_, 1);
v___y_2449_ = v___x_2475_;
v___y_2450_ = v_a_2472_;
v_a_2451_ = v_a_2488_;
goto v___jp_2448_;
}
}
else
{
lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2489_ = lean_io_get_num_heartbeats();
v___x_2490_ = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_deltaRHS_x3f_spec__0___redArg(v_mvarId_2405_, v___f_2417_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
if (lean_ptr_tag(v___x_2490_) == 0)
{
lean_object* v_a_2491_; lean_object* v___x_2492_; 
v_a_2491_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_a_2491_);
lean_dec_ref_known(v___x_2490_, 1);
v___x_2492_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go(v_declName_2404_, v_a_2491_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
if (lean_ptr_tag(v___x_2492_) == 0)
{
lean_object* v_a_2493_; lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2500_; 
v_a_2493_ = lean_ctor_get(v___x_2492_, 0);
v_isSharedCheck_2500_ = !lean_is_exclusive(v___x_2492_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2495_ = v___x_2492_;
v_isShared_2496_ = v_isSharedCheck_2500_;
goto v_resetjp_2494_;
}
else
{
lean_inc(v_a_2493_);
lean_dec(v___x_2492_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2500_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v___x_2498_; 
if (v_isShared_2496_ == 0)
{
lean_ctor_set_tag(v___x_2495_, 1);
v___x_2498_ = v___x_2495_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v_a_2493_);
v___x_2498_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
v___y_2454_ = v_a_2472_;
v___y_2455_ = v___x_2489_;
v_a_2456_ = v___x_2498_;
goto v___jp_2453_;
}
}
}
else
{
lean_object* v_a_2501_; 
v_a_2501_ = lean_ctor_get(v___x_2492_, 0);
lean_inc(v_a_2501_);
lean_dec_ref_known(v___x_2492_, 1);
v___y_2466_ = v_a_2472_;
v___y_2467_ = v___x_2489_;
v_a_2468_ = v_a_2501_;
goto v___jp_2465_;
}
}
else
{
lean_object* v_a_2502_; 
lean_dec(v_declName_2404_);
v_a_2502_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_a_2502_);
lean_dec_ref_known(v___x_2490_, 1);
v___y_2466_ = v_a_2472_;
v___y_2467_ = v___x_2489_;
v_a_2468_ = v_a_2502_;
goto v___jp_2465_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold___boxed(lean_object* v_declName_2516_, lean_object* v_mvarId_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_){
_start:
{
lean_object* v_res_2523_; 
v_res_2523_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold(v_declName_2516_, v_mvarId_2517_, v_a_2518_, v_a_2519_, v_a_2520_, v_a_2521_);
lean_dec(v_a_2521_);
lean_dec_ref(v_a_2520_);
lean_dec(v_a_2519_);
lean_dec_ref(v_a_2518_);
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(lean_object* v_e_2524_, lean_object* v___y_2525_){
_start:
{
uint8_t v___x_2527_; 
v___x_2527_ = l_Lean_Expr_hasMVar(v_e_2524_);
if (v___x_2527_ == 0)
{
lean_object* v___x_2528_; 
v___x_2528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2528_, 0, v_e_2524_);
return v___x_2528_;
}
else
{
lean_object* v___x_2529_; lean_object* v_mctx_2530_; lean_object* v___x_2531_; lean_object* v_fst_2532_; lean_object* v_snd_2533_; lean_object* v___x_2534_; lean_object* v_cache_2535_; lean_object* v_zetaDeltaFVarIds_2536_; lean_object* v_postponed_2537_; lean_object* v_diag_2538_; lean_object* v___x_2540_; uint8_t v_isShared_2541_; uint8_t v_isSharedCheck_2547_; 
v___x_2529_ = lean_st_ref_get(v___y_2525_);
v_mctx_2530_ = lean_ctor_get(v___x_2529_, 0);
lean_inc_ref(v_mctx_2530_);
lean_dec(v___x_2529_);
v___x_2531_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2524_, v_mctx_2530_);
v_fst_2532_ = lean_ctor_get(v___x_2531_, 0);
lean_inc(v_fst_2532_);
v_snd_2533_ = lean_ctor_get(v___x_2531_, 1);
lean_inc(v_snd_2533_);
lean_dec_ref(v___x_2531_);
v___x_2534_ = lean_st_ref_take(v___y_2525_);
v_cache_2535_ = lean_ctor_get(v___x_2534_, 1);
v_zetaDeltaFVarIds_2536_ = lean_ctor_get(v___x_2534_, 2);
v_postponed_2537_ = lean_ctor_get(v___x_2534_, 3);
v_diag_2538_ = lean_ctor_get(v___x_2534_, 4);
v_isSharedCheck_2547_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2547_ == 0)
{
lean_object* v_unused_2548_; 
v_unused_2548_ = lean_ctor_get(v___x_2534_, 0);
lean_dec(v_unused_2548_);
v___x_2540_ = v___x_2534_;
v_isShared_2541_ = v_isSharedCheck_2547_;
goto v_resetjp_2539_;
}
else
{
lean_inc(v_diag_2538_);
lean_inc(v_postponed_2537_);
lean_inc(v_zetaDeltaFVarIds_2536_);
lean_inc(v_cache_2535_);
lean_dec(v___x_2534_);
v___x_2540_ = lean_box(0);
v_isShared_2541_ = v_isSharedCheck_2547_;
goto v_resetjp_2539_;
}
v_resetjp_2539_:
{
lean_object* v___x_2543_; 
if (v_isShared_2541_ == 0)
{
lean_ctor_set(v___x_2540_, 0, v_snd_2533_);
v___x_2543_ = v___x_2540_;
goto v_reusejp_2542_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v_snd_2533_);
lean_ctor_set(v_reuseFailAlloc_2546_, 1, v_cache_2535_);
lean_ctor_set(v_reuseFailAlloc_2546_, 2, v_zetaDeltaFVarIds_2536_);
lean_ctor_set(v_reuseFailAlloc_2546_, 3, v_postponed_2537_);
lean_ctor_set(v_reuseFailAlloc_2546_, 4, v_diag_2538_);
v___x_2543_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2542_;
}
v_reusejp_2542_:
{
lean_object* v___x_2544_; lean_object* v___x_2545_; 
v___x_2544_ = lean_st_ref_put(v___y_2525_, v___x_2543_);
v___x_2545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2545_, 0, v_fst_2532_);
return v___x_2545_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg___boxed(lean_object* v_e_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(v_e_2549_, v___y_2550_);
lean_dec(v___y_2550_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0(lean_object* v_e_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
lean_object* v___x_2559_; 
v___x_2559_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(v_e_2553_, v___y_2555_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___boxed(lean_object* v_e_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_){
_start:
{
lean_object* v_res_2566_; 
v_res_2566_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0(v_e_2560_, v___y_2561_, v___y_2562_, v___y_2563_, v___y_2564_);
lean_dec(v___y_2564_);
lean_dec_ref(v___y_2563_);
lean_dec(v___y_2562_);
lean_dec_ref(v___y_2561_);
return v_res_2566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg(lean_object* v_k_2567_, uint8_t v_allowLevelAssignments_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_){
_start:
{
lean_object* v___x_2574_; 
v___x_2574_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_2568_, v_k_2567_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_);
if (lean_ptr_tag(v___x_2574_) == 0)
{
lean_object* v_a_2575_; lean_object* v___x_2577_; uint8_t v_isShared_2578_; uint8_t v_isSharedCheck_2582_; 
v_a_2575_ = lean_ctor_get(v___x_2574_, 0);
v_isSharedCheck_2582_ = !lean_is_exclusive(v___x_2574_);
if (v_isSharedCheck_2582_ == 0)
{
v___x_2577_ = v___x_2574_;
v_isShared_2578_ = v_isSharedCheck_2582_;
goto v_resetjp_2576_;
}
else
{
lean_inc(v_a_2575_);
lean_dec(v___x_2574_);
v___x_2577_ = lean_box(0);
v_isShared_2578_ = v_isSharedCheck_2582_;
goto v_resetjp_2576_;
}
v_resetjp_2576_:
{
lean_object* v___x_2580_; 
if (v_isShared_2578_ == 0)
{
v___x_2580_ = v___x_2577_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2581_; 
v_reuseFailAlloc_2581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2581_, 0, v_a_2575_);
v___x_2580_ = v_reuseFailAlloc_2581_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
return v___x_2580_;
}
}
}
else
{
lean_object* v_a_2583_; lean_object* v___x_2585_; uint8_t v_isShared_2586_; uint8_t v_isSharedCheck_2590_; 
v_a_2583_ = lean_ctor_get(v___x_2574_, 0);
v_isSharedCheck_2590_ = !lean_is_exclusive(v___x_2574_);
if (v_isSharedCheck_2590_ == 0)
{
v___x_2585_ = v___x_2574_;
v_isShared_2586_ = v_isSharedCheck_2590_;
goto v_resetjp_2584_;
}
else
{
lean_inc(v_a_2583_);
lean_dec(v___x_2574_);
v___x_2585_ = lean_box(0);
v_isShared_2586_ = v_isSharedCheck_2590_;
goto v_resetjp_2584_;
}
v_resetjp_2584_:
{
lean_object* v___x_2588_; 
if (v_isShared_2586_ == 0)
{
v___x_2588_ = v___x_2585_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v_a_2583_);
v___x_2588_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
return v___x_2588_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg___boxed(lean_object* v_k_2591_, lean_object* v_allowLevelAssignments_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2598_; lean_object* v_res_2599_; 
v_allowLevelAssignments_boxed_2598_ = lean_unbox(v_allowLevelAssignments_2592_);
v_res_2599_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg(v_k_2591_, v_allowLevelAssignments_boxed_2598_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_);
lean_dec(v___y_2596_);
lean_dec_ref(v___y_2595_);
lean_dec(v___y_2594_);
lean_dec_ref(v___y_2593_);
return v_res_2599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1(lean_object* v_00_u03b1_2600_, lean_object* v_k_2601_, uint8_t v_allowLevelAssignments_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_){
_start:
{
lean_object* v___x_2608_; 
v___x_2608_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___redArg(v_k_2601_, v_allowLevelAssignments_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_);
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___boxed(lean_object* v_00_u03b1_2609_, lean_object* v_k_2610_, lean_object* v_allowLevelAssignments_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2617_; lean_object* v_res_2618_; 
v_allowLevelAssignments_boxed_2617_ = lean_unbox(v_allowLevelAssignments_2611_);
v_res_2618_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1(v_00_u03b1_2609_, v_k_2610_, v_allowLevelAssignments_boxed_2617_, v___y_2612_, v___y_2613_, v___y_2614_, v___y_2615_);
lean_dec(v___y_2615_);
lean_dec_ref(v___y_2614_);
lean_dec(v___y_2613_);
lean_dec_ref(v___y_2612_);
return v_res_2618_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__0(lean_object* v___x_2619_, lean_object* v_e_2620_){
_start:
{
lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2621_ = l_Lean_indentD(v_e_2620_);
v___x_2622_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2619_);
lean_ctor_set(v___x_2622_, 1, v___x_2621_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1(lean_object* v_type_2623_, lean_object* v___x_2624_, lean_object* v_declName_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_){
_start:
{
lean_object* v___x_2631_; 
v___x_2631_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_type_2623_, v___x_2624_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
if (lean_ptr_tag(v___x_2631_) == 0)
{
lean_object* v_a_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; 
v_a_2632_ = lean_ctor_get(v___x_2631_, 0);
lean_inc(v_a_2632_);
lean_dec_ref_known(v___x_2631_, 1);
v___x_2633_ = l_Lean_Expr_mvarId_x21(v_a_2632_);
v___x_2634_ = l_Lean_MVarId_intros(v___x_2633_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
if (lean_ptr_tag(v___x_2634_) == 0)
{
lean_object* v_a_2635_; lean_object* v_snd_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; 
v_a_2635_ = lean_ctor_get(v___x_2634_, 0);
lean_inc(v_a_2635_);
lean_dec_ref_known(v___x_2634_, 1);
v_snd_2636_ = lean_ctor_get(v_a_2635_, 1);
lean_inc_n(v_snd_2636_, 2);
lean_dec(v_a_2635_);
v___x_2637_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__0));
v___x_2638_ = l_Lean_Elab_Eqns_tryURefl(v_snd_2636_, v___x_2637_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
if (lean_ptr_tag(v___x_2638_) == 0)
{
lean_object* v_a_2639_; uint8_t v___x_2640_; 
v_a_2639_ = lean_ctor_get(v___x_2638_, 0);
lean_inc(v_a_2639_);
lean_dec_ref_known(v___x_2638_, 1);
v___x_2640_ = lean_unbox(v_a_2639_);
lean_dec(v_a_2639_);
if (v___x_2640_ == 0)
{
lean_object* v___x_2641_; 
v___x_2641_ = l_Lean_Elab_Eqns_deltaLHS(v_snd_2636_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
if (lean_ptr_tag(v___x_2641_) == 0)
{
lean_object* v_a_2642_; lean_object* v___x_2643_; 
v_a_2642_ = lean_ctor_get(v___x_2641_, 0);
lean_inc(v_a_2642_);
lean_dec_ref_known(v___x_2641_, 1);
v___x_2643_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_goUnfold(v_declName_2625_, v_a_2642_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
if (lean_ptr_tag(v___x_2643_) == 0)
{
lean_object* v___x_2644_; 
lean_dec_ref_known(v___x_2643_, 1);
v___x_2644_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(v_a_2632_, v___y_2627_);
return v___x_2644_;
}
else
{
lean_object* v_a_2645_; lean_object* v___x_2647_; uint8_t v_isShared_2648_; uint8_t v_isSharedCheck_2652_; 
lean_dec(v_a_2632_);
v_a_2645_ = lean_ctor_get(v___x_2643_, 0);
v_isSharedCheck_2652_ = !lean_is_exclusive(v___x_2643_);
if (v_isSharedCheck_2652_ == 0)
{
v___x_2647_ = v___x_2643_;
v_isShared_2648_ = v_isSharedCheck_2652_;
goto v_resetjp_2646_;
}
else
{
lean_inc(v_a_2645_);
lean_dec(v___x_2643_);
v___x_2647_ = lean_box(0);
v_isShared_2648_ = v_isSharedCheck_2652_;
goto v_resetjp_2646_;
}
v_resetjp_2646_:
{
lean_object* v___x_2650_; 
if (v_isShared_2648_ == 0)
{
v___x_2650_ = v___x_2647_;
goto v_reusejp_2649_;
}
else
{
lean_object* v_reuseFailAlloc_2651_; 
v_reuseFailAlloc_2651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2651_, 0, v_a_2645_);
v___x_2650_ = v_reuseFailAlloc_2651_;
goto v_reusejp_2649_;
}
v_reusejp_2649_:
{
return v___x_2650_;
}
}
}
}
else
{
lean_object* v_a_2653_; lean_object* v___x_2655_; uint8_t v_isShared_2656_; uint8_t v_isSharedCheck_2660_; 
lean_dec(v_a_2632_);
lean_dec(v_declName_2625_);
v_a_2653_ = lean_ctor_get(v___x_2641_, 0);
v_isSharedCheck_2660_ = !lean_is_exclusive(v___x_2641_);
if (v_isSharedCheck_2660_ == 0)
{
v___x_2655_ = v___x_2641_;
v_isShared_2656_ = v_isSharedCheck_2660_;
goto v_resetjp_2654_;
}
else
{
lean_inc(v_a_2653_);
lean_dec(v___x_2641_);
v___x_2655_ = lean_box(0);
v_isShared_2656_ = v_isSharedCheck_2660_;
goto v_resetjp_2654_;
}
v_resetjp_2654_:
{
lean_object* v___x_2658_; 
if (v_isShared_2656_ == 0)
{
v___x_2658_ = v___x_2655_;
goto v_reusejp_2657_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v_a_2653_);
v___x_2658_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2657_;
}
v_reusejp_2657_:
{
return v___x_2658_;
}
}
}
}
else
{
lean_object* v___x_2661_; 
lean_dec(v_snd_2636_);
lean_dec(v_declName_2625_);
v___x_2661_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__0___redArg(v_a_2632_, v___y_2627_);
return v___x_2661_;
}
}
else
{
lean_object* v_a_2662_; lean_object* v___x_2664_; uint8_t v_isShared_2665_; uint8_t v_isSharedCheck_2669_; 
lean_dec(v_snd_2636_);
lean_dec(v_a_2632_);
lean_dec(v_declName_2625_);
v_a_2662_ = lean_ctor_get(v___x_2638_, 0);
v_isSharedCheck_2669_ = !lean_is_exclusive(v___x_2638_);
if (v_isSharedCheck_2669_ == 0)
{
v___x_2664_ = v___x_2638_;
v_isShared_2665_ = v_isSharedCheck_2669_;
goto v_resetjp_2663_;
}
else
{
lean_inc(v_a_2662_);
lean_dec(v___x_2638_);
v___x_2664_ = lean_box(0);
v_isShared_2665_ = v_isSharedCheck_2669_;
goto v_resetjp_2663_;
}
v_resetjp_2663_:
{
lean_object* v___x_2667_; 
if (v_isShared_2665_ == 0)
{
v___x_2667_ = v___x_2664_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v_a_2662_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
}
else
{
lean_object* v_a_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2677_; 
lean_dec(v_a_2632_);
lean_dec(v_declName_2625_);
v_a_2670_ = lean_ctor_get(v___x_2634_, 0);
v_isSharedCheck_2677_ = !lean_is_exclusive(v___x_2634_);
if (v_isSharedCheck_2677_ == 0)
{
v___x_2672_ = v___x_2634_;
v_isShared_2673_ = v_isSharedCheck_2677_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_a_2670_);
lean_dec(v___x_2634_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2677_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v___x_2675_; 
if (v_isShared_2673_ == 0)
{
v___x_2675_ = v___x_2672_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2676_; 
v_reuseFailAlloc_2676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2676_, 0, v_a_2670_);
v___x_2675_ = v_reuseFailAlloc_2676_;
goto v_reusejp_2674_;
}
v_reusejp_2674_:
{
return v___x_2675_;
}
}
}
}
else
{
lean_dec(v_declName_2625_);
return v___x_2631_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1___boxed(lean_object* v_type_2678_, lean_object* v___x_2679_, lean_object* v_declName_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
lean_object* v_res_2686_; 
v_res_2686_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1(v_type_2678_, v___x_2679_, v_declName_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_);
lean_dec(v___y_2684_);
lean_dec_ref(v___y_2683_);
lean_dec(v___y_2682_);
lean_dec_ref(v___y_2681_);
return v_res_2686_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2688_; lean_object* v___x_2689_; 
v___x_2688_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__0));
v___x_2689_ = l_Lean_stringToMessageData(v___x_2688_);
return v___x_2689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2(lean_object* v_type_2690_, lean_object* v_x_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_){
_start:
{
lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; 
v___x_2697_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___closed__1);
v___x_2698_ = l_Lean_indentExpr(v_type_2690_);
v___x_2699_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2697_);
lean_ctor_set(v___x_2699_, 1, v___x_2698_);
v___x_2700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2699_);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___boxed(lean_object* v_type_2701_, lean_object* v_x_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_){
_start:
{
lean_object* v_res_2708_; 
v_res_2708_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2(v_type_2701_, v_x_2702_, v___y_2703_, v___y_2704_, v___y_2705_, v___y_2706_);
lean_dec(v___y_2706_);
lean_dec_ref(v___y_2705_);
lean_dec(v___y_2704_);
lean_dec_ref(v___y_2703_);
lean_dec_ref(v_x_2702_);
return v_res_2708_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2(lean_object* v_e_2709_){
_start:
{
if (lean_ptr_tag(v_e_2709_) == 0)
{
uint8_t v___x_2710_; 
v___x_2710_ = 2;
return v___x_2710_;
}
else
{
lean_object* v_a_2711_; uint8_t v___x_2712_; 
v_a_2711_ = lean_ctor_get(v_e_2709_, 0);
v___x_2712_ = l_Lean_Expr_hasSyntheticSorry(v_a_2711_);
if (v___x_2712_ == 0)
{
uint8_t v___x_2713_; 
v___x_2713_ = 0;
return v___x_2713_;
}
else
{
uint8_t v___x_2714_; 
v___x_2714_ = 1;
return v___x_2714_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2___boxed(lean_object* v_e_2715_){
_start:
{
uint8_t v_res_2716_; lean_object* v_r_2717_; 
v_res_2716_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2(v_e_2715_);
lean_dec_ref(v_e_2715_);
v_r_2717_ = lean_box(v_res_2716_);
return v_r_2717_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(lean_object* v_cls_2718_, uint8_t v_collapsed_2719_, lean_object* v_tag_2720_, lean_object* v_opts_2721_, uint8_t v_clsEnabled_2722_, lean_object* v_oldTraces_2723_, lean_object* v_msg_2724_, lean_object* v_resStartStop_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_){
_start:
{
lean_object* v_fst_2731_; lean_object* v_snd_2732_; lean_object* v___y_2734_; lean_object* v___y_2735_; lean_object* v_data_2736_; lean_object* v_fst_2747_; lean_object* v_snd_2748_; lean_object* v___x_2749_; uint8_t v___x_2750_; lean_object* v___y_2752_; lean_object* v_a_2753_; uint8_t v___y_2768_; double v___y_2800_; 
v_fst_2731_ = lean_ctor_get(v_resStartStop_2725_, 0);
lean_inc(v_fst_2731_);
v_snd_2732_ = lean_ctor_get(v_resStartStop_2725_, 1);
lean_inc(v_snd_2732_);
lean_dec_ref(v_resStartStop_2725_);
v_fst_2747_ = lean_ctor_get(v_snd_2732_, 0);
lean_inc(v_fst_2747_);
v_snd_2748_ = lean_ctor_get(v_snd_2732_, 1);
lean_inc(v_snd_2748_);
lean_dec(v_snd_2732_);
v___x_2749_ = l_Lean_trace_profiler;
v___x_2750_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_2721_, v___x_2749_);
if (v___x_2750_ == 0)
{
v___y_2768_ = v___x_2750_;
goto v___jp_2767_;
}
else
{
lean_object* v___x_2805_; uint8_t v___x_2806_; 
v___x_2805_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2806_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_opts_2721_, v___x_2805_);
if (v___x_2806_ == 0)
{
lean_object* v___x_2807_; lean_object* v___x_2808_; double v___x_2809_; double v___x_2810_; double v___x_2811_; 
v___x_2807_ = l_Lean_trace_profiler_threshold;
v___x_2808_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_2721_, v___x_2807_);
v___x_2809_ = lean_float_of_nat(v___x_2808_);
lean_dec(v___x_2808_);
v___x_2810_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2811_ = lean_float_div(v___x_2809_, v___x_2810_);
v___y_2800_ = v___x_2811_;
goto v___jp_2799_;
}
else
{
lean_object* v___x_2812_; lean_object* v___x_2813_; double v___x_2814_; 
v___x_2812_ = l_Lean_trace_profiler_threshold;
v___x_2813_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v_opts_2721_, v___x_2812_);
v___x_2814_ = lean_float_of_nat(v___x_2813_);
lean_dec(v___x_2813_);
v___y_2800_ = v___x_2814_;
goto v___jp_2799_;
}
}
v___jp_2733_:
{
lean_object* v___x_2737_; 
lean_inc(v___y_2735_);
v___x_2737_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__5(v_oldTraces_2723_, v_data_2736_, v___y_2735_, v___y_2734_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_);
if (lean_ptr_tag(v___x_2737_) == 0)
{
lean_object* v___x_2738_; 
lean_dec_ref_known(v___x_2737_, 1);
v___x_2738_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_fst_2731_);
return v___x_2738_;
}
else
{
lean_object* v_a_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2746_; 
lean_dec(v_fst_2731_);
v_a_2739_ = lean_ctor_get(v___x_2737_, 0);
v_isSharedCheck_2746_ = !lean_is_exclusive(v___x_2737_);
if (v_isSharedCheck_2746_ == 0)
{
v___x_2741_ = v___x_2737_;
v_isShared_2742_ = v_isSharedCheck_2746_;
goto v_resetjp_2740_;
}
else
{
lean_inc(v_a_2739_);
lean_dec(v___x_2737_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2746_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v___x_2744_; 
if (v_isShared_2742_ == 0)
{
v___x_2744_ = v___x_2741_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v_a_2739_);
v___x_2744_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
return v___x_2744_;
}
}
}
}
v___jp_2751_:
{
uint8_t v_result_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; double v___x_2757_; lean_object* v_data_2758_; 
v_result_2754_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2_spec__2(v_fst_2731_);
v___x_2755_ = lean_box(v_result_2754_);
v___x_2756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2755_);
v___x_2757_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2720_);
lean_inc_ref(v___x_2756_);
lean_inc(v_cls_2718_);
v_data_2758_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2758_, 0, v_cls_2718_);
lean_ctor_set(v_data_2758_, 1, v___x_2756_);
lean_ctor_set(v_data_2758_, 2, v_tag_2720_);
lean_ctor_set_float(v_data_2758_, sizeof(void*)*3, v___x_2757_);
lean_ctor_set_float(v_data_2758_, sizeof(void*)*3 + 8, v___x_2757_);
lean_ctor_set_uint8(v_data_2758_, sizeof(void*)*3 + 16, v_collapsed_2719_);
if (v___x_2750_ == 0)
{
lean_dec_ref_known(v___x_2756_, 1);
lean_dec(v_snd_2748_);
lean_dec(v_fst_2747_);
lean_dec_ref(v_tag_2720_);
lean_dec(v_cls_2718_);
v___y_2734_ = v_a_2753_;
v___y_2735_ = v___y_2752_;
v_data_2736_ = v_data_2758_;
goto v___jp_2733_;
}
else
{
lean_object* v_data_2759_; double v___x_2760_; double v___x_2761_; 
lean_dec_ref_known(v_data_2758_, 3);
v_data_2759_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2759_, 0, v_cls_2718_);
lean_ctor_set(v_data_2759_, 1, v___x_2756_);
lean_ctor_set(v_data_2759_, 2, v_tag_2720_);
v___x_2760_ = lean_unbox_float(v_fst_2747_);
lean_dec(v_fst_2747_);
lean_ctor_set_float(v_data_2759_, sizeof(void*)*3, v___x_2760_);
v___x_2761_ = lean_unbox_float(v_snd_2748_);
lean_dec(v_snd_2748_);
lean_ctor_set_float(v_data_2759_, sizeof(void*)*3 + 8, v___x_2761_);
lean_ctor_set_uint8(v_data_2759_, sizeof(void*)*3 + 16, v_collapsed_2719_);
v___y_2734_ = v_a_2753_;
v___y_2735_ = v___y_2752_;
v_data_2736_ = v_data_2759_;
goto v___jp_2733_;
}
}
v___jp_2762_:
{
lean_object* v_ref_2763_; lean_object* v___x_2764_; 
v_ref_2763_ = lean_ctor_get(v___y_2728_, 2);
lean_inc(v___y_2729_);
lean_inc_ref(v___y_2728_);
lean_inc(v___y_2727_);
lean_inc_ref(v___y_2726_);
lean_inc(v_fst_2731_);
v___x_2764_ = lean_apply_6(v_msg_2724_, v_fst_2731_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_, lean_box(0));
if (lean_ptr_tag(v___x_2764_) == 0)
{
lean_object* v_a_2765_; 
v_a_2765_ = lean_ctor_get(v___x_2764_, 0);
lean_inc(v_a_2765_);
lean_dec_ref_known(v___x_2764_, 1);
v___y_2752_ = v_ref_2763_;
v_a_2753_ = v_a_2765_;
goto v___jp_2751_;
}
else
{
lean_object* v___x_2766_; 
lean_dec_ref_known(v___x_2764_, 1);
v___x_2766_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5___closed__1);
v___y_2752_ = v_ref_2763_;
v_a_2753_ = v___x_2766_;
goto v___jp_2751_;
}
}
v___jp_2767_:
{
if (v_clsEnabled_2722_ == 0)
{
if (v___y_2768_ == 0)
{
lean_object* v___x_2769_; lean_object* v_traceState_2770_; lean_object* v_env_2771_; lean_object* v_nextMacroScope_2772_; lean_object* v_ngen_2773_; lean_object* v_auxDeclNGen_2774_; lean_object* v_cache_2775_; lean_object* v_recordedDeps_2776_; lean_object* v_messages_2777_; lean_object* v_infoState_2778_; lean_object* v_snapshotTasks_2779_; lean_object* v___x_2781_; uint8_t v_isShared_2782_; uint8_t v_isSharedCheck_2798_; 
lean_dec(v_snd_2748_);
lean_dec(v_fst_2747_);
lean_dec_ref(v_msg_2724_);
lean_dec_ref(v_tag_2720_);
lean_dec(v_cls_2718_);
v___x_2769_ = lean_st_ref_take(v___y_2729_);
v_traceState_2770_ = lean_ctor_get(v___x_2769_, 4);
v_env_2771_ = lean_ctor_get(v___x_2769_, 0);
v_nextMacroScope_2772_ = lean_ctor_get(v___x_2769_, 1);
v_ngen_2773_ = lean_ctor_get(v___x_2769_, 2);
v_auxDeclNGen_2774_ = lean_ctor_get(v___x_2769_, 3);
v_cache_2775_ = lean_ctor_get(v___x_2769_, 5);
v_recordedDeps_2776_ = lean_ctor_get(v___x_2769_, 6);
v_messages_2777_ = lean_ctor_get(v___x_2769_, 7);
v_infoState_2778_ = lean_ctor_get(v___x_2769_, 8);
v_snapshotTasks_2779_ = lean_ctor_get(v___x_2769_, 9);
v_isSharedCheck_2798_ = !lean_is_exclusive(v___x_2769_);
if (v_isSharedCheck_2798_ == 0)
{
v___x_2781_ = v___x_2769_;
v_isShared_2782_ = v_isSharedCheck_2798_;
goto v_resetjp_2780_;
}
else
{
lean_inc(v_snapshotTasks_2779_);
lean_inc(v_infoState_2778_);
lean_inc(v_messages_2777_);
lean_inc(v_recordedDeps_2776_);
lean_inc(v_cache_2775_);
lean_inc(v_traceState_2770_);
lean_inc(v_auxDeclNGen_2774_);
lean_inc(v_ngen_2773_);
lean_inc(v_nextMacroScope_2772_);
lean_inc(v_env_2771_);
lean_dec(v___x_2769_);
v___x_2781_ = lean_box(0);
v_isShared_2782_ = v_isSharedCheck_2798_;
goto v_resetjp_2780_;
}
v_resetjp_2780_:
{
uint64_t v_tid_2783_; lean_object* v_traces_2784_; lean_object* v___x_2786_; uint8_t v_isShared_2787_; uint8_t v_isSharedCheck_2797_; 
v_tid_2783_ = lean_ctor_get_uint64(v_traceState_2770_, sizeof(void*)*1);
v_traces_2784_ = lean_ctor_get(v_traceState_2770_, 0);
v_isSharedCheck_2797_ = !lean_is_exclusive(v_traceState_2770_);
if (v_isSharedCheck_2797_ == 0)
{
v___x_2786_ = v_traceState_2770_;
v_isShared_2787_ = v_isSharedCheck_2797_;
goto v_resetjp_2785_;
}
else
{
lean_inc(v_traces_2784_);
lean_dec(v_traceState_2770_);
v___x_2786_ = lean_box(0);
v_isShared_2787_ = v_isSharedCheck_2797_;
goto v_resetjp_2785_;
}
v_resetjp_2785_:
{
lean_object* v___x_2788_; lean_object* v___x_2790_; 
v___x_2788_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2723_, v_traces_2784_);
lean_dec_ref(v_traces_2784_);
if (v_isShared_2787_ == 0)
{
lean_ctor_set(v___x_2786_, 0, v___x_2788_);
v___x_2790_ = v___x_2786_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v___x_2788_);
lean_ctor_set_uint64(v_reuseFailAlloc_2796_, sizeof(void*)*1, v_tid_2783_);
v___x_2790_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
lean_object* v___x_2792_; 
if (v_isShared_2782_ == 0)
{
lean_ctor_set(v___x_2781_, 4, v___x_2790_);
v___x_2792_ = v___x_2781_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v_env_2771_);
lean_ctor_set(v_reuseFailAlloc_2795_, 1, v_nextMacroScope_2772_);
lean_ctor_set(v_reuseFailAlloc_2795_, 2, v_ngen_2773_);
lean_ctor_set(v_reuseFailAlloc_2795_, 3, v_auxDeclNGen_2774_);
lean_ctor_set(v_reuseFailAlloc_2795_, 4, v___x_2790_);
lean_ctor_set(v_reuseFailAlloc_2795_, 5, v_cache_2775_);
lean_ctor_set(v_reuseFailAlloc_2795_, 6, v_recordedDeps_2776_);
lean_ctor_set(v_reuseFailAlloc_2795_, 7, v_messages_2777_);
lean_ctor_set(v_reuseFailAlloc_2795_, 8, v_infoState_2778_);
lean_ctor_set(v_reuseFailAlloc_2795_, 9, v_snapshotTasks_2779_);
v___x_2792_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; 
v___x_2793_ = lean_st_ref_put(v___y_2729_, v___x_2792_);
v___x_2794_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__6___redArg(v_fst_2731_);
return v___x_2794_;
}
}
}
}
}
else
{
goto v___jp_2762_;
}
}
else
{
goto v___jp_2762_;
}
}
v___jp_2799_:
{
double v___x_2801_; double v___x_2802_; double v___x_2803_; uint8_t v___x_2804_; 
v___x_2801_ = lean_unbox_float(v_snd_2748_);
v___x_2802_ = lean_unbox_float(v_fst_2747_);
v___x_2803_ = lean_float_sub(v___x_2801_, v___x_2802_);
v___x_2804_ = lean_float_decLt(v___y_2800_, v___x_2803_);
v___y_2768_ = v___x_2804_;
goto v___jp_2767_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2___boxed(lean_object* v_cls_2815_, lean_object* v_collapsed_2816_, lean_object* v_tag_2817_, lean_object* v_opts_2818_, lean_object* v_clsEnabled_2819_, lean_object* v_oldTraces_2820_, lean_object* v_msg_2821_, lean_object* v_resStartStop_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_){
_start:
{
uint8_t v_collapsed_boxed_2828_; uint8_t v_clsEnabled_boxed_2829_; lean_object* v_res_2830_; 
v_collapsed_boxed_2828_ = lean_unbox(v_collapsed_2816_);
v_clsEnabled_boxed_2829_ = lean_unbox(v_clsEnabled_2819_);
v_res_2830_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(v_cls_2815_, v_collapsed_boxed_2828_, v_tag_2817_, v_opts_2818_, v_clsEnabled_boxed_2829_, v_oldTraces_2820_, v_msg_2821_, v_resStartStop_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
lean_dec(v___y_2826_);
lean_dec_ref(v___y_2825_);
lean_dec(v___y_2824_);
lean_dec_ref(v___y_2823_);
lean_dec_ref(v_opts_2818_);
return v_res_2830_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1(void){
_start:
{
lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___x_2832_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__0));
v___x_2833_ = l_Lean_stringToMessageData(v___x_2832_);
return v___x_2833_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3(void){
_start:
{
lean_object* v___x_2835_; lean_object* v___x_2836_; 
v___x_2835_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__2));
v___x_2836_ = l_Lean_stringToMessageData(v___x_2835_);
return v___x_2836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof(lean_object* v_declName_2837_, lean_object* v_type_2838_, lean_object* v_a_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_){
_start:
{
lean_object* v_toCold_2844_; lean_object* v_options_2845_; lean_object* v_inheritedTraceOptions_2846_; uint8_t v_hasTrace_2847_; uint8_t v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___f_2854_; lean_object* v___x_2855_; lean_object* v___f_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; 
v_toCold_2844_ = lean_ctor_get(v_a_2841_, 0);
v_options_2845_ = lean_ctor_get(v_toCold_2844_, 2);
v_inheritedTraceOptions_2846_ = lean_ctor_get(v_toCold_2844_, 11);
v_hasTrace_2847_ = lean_ctor_get_uint8(v_options_2845_, sizeof(void*)*1);
v___x_2848_ = 0;
lean_inc(v_declName_2837_);
v___x_2849_ = l_Lean_MessageData_ofConstName(v_declName_2837_, v___x_2848_);
v___x_2850_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__1);
v___x_2851_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2851_, 0, v___x_2850_);
lean_ctor_set(v___x_2851_, 1, v___x_2849_);
v___x_2852_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___closed__3);
v___x_2853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2853_, 0, v___x_2851_);
lean_ctor_set(v___x_2853_, 1, v___x_2852_);
v___f_2854_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__0), 2, 1);
lean_closure_set(v___f_2854_, 0, v___x_2853_);
v___x_2855_ = lean_box(0);
lean_inc_ref(v_type_2838_);
v___f_2856_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__1___boxed), 8, 3);
lean_closure_set(v___f_2856_, 0, v_type_2838_);
lean_closure_set(v___f_2856_, 1, v___x_2855_);
lean_closure_set(v___f_2856_, 2, v_declName_2837_);
v___x_2857_ = lean_box(v___x_2848_);
v___x_2858_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__1___boxed), 8, 3);
lean_closure_set(v___x_2858_, 0, lean_box(0));
lean_closure_set(v___x_2858_, 1, v___f_2856_);
lean_closure_set(v___x_2858_, 2, v___x_2857_);
if (v_hasTrace_2847_ == 0)
{
lean_object* v___x_2859_; 
lean_dec_ref(v_type_2838_);
v___x_2859_ = l_Lean_Meta_mapErrorImp___redArg(v___x_2858_, v___f_2854_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_);
if (lean_ptr_tag(v___x_2859_) == 0)
{
lean_object* v_a_2860_; lean_object* v___x_2862_; uint8_t v_isShared_2863_; uint8_t v_isSharedCheck_2867_; 
v_a_2860_ = lean_ctor_get(v___x_2859_, 0);
v_isSharedCheck_2867_ = !lean_is_exclusive(v___x_2859_);
if (v_isSharedCheck_2867_ == 0)
{
v___x_2862_ = v___x_2859_;
v_isShared_2863_ = v_isSharedCheck_2867_;
goto v_resetjp_2861_;
}
else
{
lean_inc(v_a_2860_);
lean_dec(v___x_2859_);
v___x_2862_ = lean_box(0);
v_isShared_2863_ = v_isSharedCheck_2867_;
goto v_resetjp_2861_;
}
v_resetjp_2861_:
{
lean_object* v___x_2865_; 
if (v_isShared_2863_ == 0)
{
v___x_2865_ = v___x_2862_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2866_; 
v_reuseFailAlloc_2866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2866_, 0, v_a_2860_);
v___x_2865_ = v_reuseFailAlloc_2866_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
return v___x_2865_;
}
}
}
else
{
lean_object* v_a_2868_; lean_object* v___x_2870_; uint8_t v_isShared_2871_; uint8_t v_isSharedCheck_2875_; 
v_a_2868_ = lean_ctor_get(v___x_2859_, 0);
v_isSharedCheck_2875_ = !lean_is_exclusive(v___x_2859_);
if (v_isSharedCheck_2875_ == 0)
{
v___x_2870_ = v___x_2859_;
v_isShared_2871_ = v_isSharedCheck_2875_;
goto v_resetjp_2869_;
}
else
{
lean_inc(v_a_2868_);
lean_dec(v___x_2859_);
v___x_2870_ = lean_box(0);
v_isShared_2871_ = v_isSharedCheck_2875_;
goto v_resetjp_2869_;
}
v_resetjp_2869_:
{
lean_object* v___x_2873_; 
if (v_isShared_2871_ == 0)
{
v___x_2873_ = v___x_2870_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v_a_2868_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
return v___x_2873_;
}
}
}
}
else
{
lean_object* v___f_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; uint8_t v___x_2880_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v_a_2884_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v_a_2899_; 
v___f_2876_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___lam__2___boxed), 7, 1);
lean_closure_set(v___f_2876_, 0, v_type_2838_);
v___x_2877_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
v___x_2878_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__0___closed__0));
v___x_2879_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__21);
v___x_2880_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2846_, v_options_2845_, v___x_2879_);
if (v___x_2880_ == 0)
{
lean_object* v___x_2949_; uint8_t v___x_2950_; 
v___x_2949_ = l_Lean_trace_profiler;
v___x_2950_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_2845_, v___x_2949_);
if (v___x_2950_ == 0)
{
lean_object* v___x_2951_; 
lean_dec_ref(v___f_2876_);
v___x_2951_ = l_Lean_Meta_mapErrorImp___redArg(v___x_2858_, v___f_2854_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_);
if (lean_ptr_tag(v___x_2951_) == 0)
{
lean_object* v_a_2952_; lean_object* v___x_2954_; uint8_t v_isShared_2955_; uint8_t v_isSharedCheck_2959_; 
v_a_2952_ = lean_ctor_get(v___x_2951_, 0);
v_isSharedCheck_2959_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_2959_ == 0)
{
v___x_2954_ = v___x_2951_;
v_isShared_2955_ = v_isSharedCheck_2959_;
goto v_resetjp_2953_;
}
else
{
lean_inc(v_a_2952_);
lean_dec(v___x_2951_);
v___x_2954_ = lean_box(0);
v_isShared_2955_ = v_isSharedCheck_2959_;
goto v_resetjp_2953_;
}
v_resetjp_2953_:
{
lean_object* v___x_2957_; 
if (v_isShared_2955_ == 0)
{
v___x_2957_ = v___x_2954_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v_a_2952_);
v___x_2957_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
return v___x_2957_;
}
}
}
else
{
lean_object* v_a_2960_; lean_object* v___x_2962_; uint8_t v_isShared_2963_; uint8_t v_isSharedCheck_2967_; 
v_a_2960_ = lean_ctor_get(v___x_2951_, 0);
v_isSharedCheck_2967_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_2967_ == 0)
{
v___x_2962_ = v___x_2951_;
v_isShared_2963_ = v_isSharedCheck_2967_;
goto v_resetjp_2961_;
}
else
{
lean_inc(v_a_2960_);
lean_dec(v___x_2951_);
v___x_2962_ = lean_box(0);
v_isShared_2963_ = v_isSharedCheck_2967_;
goto v_resetjp_2961_;
}
v_resetjp_2961_:
{
lean_object* v___x_2965_; 
if (v_isShared_2963_ == 0)
{
v___x_2965_ = v___x_2962_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2966_; 
v_reuseFailAlloc_2966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2966_, 0, v_a_2960_);
v___x_2965_ = v_reuseFailAlloc_2966_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
return v___x_2965_;
}
}
}
}
else
{
goto v___jp_2908_;
}
}
else
{
goto v___jp_2908_;
}
v___jp_2881_:
{
lean_object* v___x_2885_; double v___x_2886_; double v___x_2887_; double v___x_2888_; double v___x_2889_; double v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2885_ = lean_io_mono_nanos_now();
v___x_2886_ = lean_float_of_nat(v___y_2883_);
lean_dec(v___y_2883_);
v___x_2887_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2888_ = lean_float_div(v___x_2886_, v___x_2887_);
v___x_2889_ = lean_float_of_nat(v___x_2885_);
lean_dec(v___x_2885_);
v___x_2890_ = lean_float_div(v___x_2889_, v___x_2887_);
v___x_2891_ = lean_box_float(v___x_2888_);
v___x_2892_ = lean_box_float(v___x_2890_);
v___x_2893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2893_, 0, v___x_2891_);
lean_ctor_set(v___x_2893_, 1, v___x_2892_);
v___x_2894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2894_, 0, v_a_2884_);
lean_ctor_set(v___x_2894_, 1, v___x_2893_);
v___x_2895_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(v___x_2877_, v_hasTrace_2847_, v___x_2878_, v_options_2845_, v___x_2880_, v___y_2882_, v___f_2876_, v___x_2894_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_);
return v___x_2895_;
}
v___jp_2896_:
{
lean_object* v___x_2900_; double v___x_2901_; double v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; 
v___x_2900_ = lean_io_get_num_heartbeats();
v___x_2901_ = lean_float_of_nat(v___y_2898_);
lean_dec(v___y_2898_);
v___x_2902_ = lean_float_of_nat(v___x_2900_);
lean_dec(v___x_2900_);
v___x_2903_ = lean_box_float(v___x_2901_);
v___x_2904_ = lean_box_float(v___x_2902_);
v___x_2905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2903_);
lean_ctor_set(v___x_2905_, 1, v___x_2904_);
v___x_2906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2906_, 0, v_a_2899_);
lean_ctor_set(v___x_2906_, 1, v___x_2905_);
v___x_2907_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_spec__2(v___x_2877_, v_hasTrace_2847_, v___x_2878_, v_options_2845_, v___x_2880_, v___y_2897_, v___f_2876_, v___x_2906_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_);
return v___x_2907_;
}
v___jp_2908_:
{
lean_object* v___x_2909_; lean_object* v_a_2910_; lean_object* v___x_2911_; uint8_t v___x_2912_; 
v___x_2909_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__3___redArg(v_a_2842_);
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2910_);
lean_dec_ref(v___x_2909_);
v___x_2911_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2912_ = l_Lean_Option_get___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__4(v_options_2845_, v___x_2911_);
if (v___x_2912_ == 0)
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = lean_io_mono_nanos_now();
v___x_2914_ = l_Lean_Meta_mapErrorImp___redArg(v___x_2858_, v___f_2854_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_);
if (lean_ptr_tag(v___x_2914_) == 0)
{
lean_object* v_a_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2922_; 
v_a_2915_ = lean_ctor_get(v___x_2914_, 0);
v_isSharedCheck_2922_ = !lean_is_exclusive(v___x_2914_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2917_ = v___x_2914_;
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_a_2915_);
lean_dec(v___x_2914_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
lean_object* v___x_2920_; 
if (v_isShared_2918_ == 0)
{
lean_ctor_set_tag(v___x_2917_, 1);
v___x_2920_ = v___x_2917_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v_a_2915_);
v___x_2920_ = v_reuseFailAlloc_2921_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
v___y_2882_ = v_a_2910_;
v___y_2883_ = v___x_2913_;
v_a_2884_ = v___x_2920_;
goto v___jp_2881_;
}
}
}
else
{
lean_object* v_a_2923_; lean_object* v___x_2925_; uint8_t v_isShared_2926_; uint8_t v_isSharedCheck_2930_; 
v_a_2923_ = lean_ctor_get(v___x_2914_, 0);
v_isSharedCheck_2930_ = !lean_is_exclusive(v___x_2914_);
if (v_isSharedCheck_2930_ == 0)
{
v___x_2925_ = v___x_2914_;
v_isShared_2926_ = v_isSharedCheck_2930_;
goto v_resetjp_2924_;
}
else
{
lean_inc(v_a_2923_);
lean_dec(v___x_2914_);
v___x_2925_ = lean_box(0);
v_isShared_2926_ = v_isSharedCheck_2930_;
goto v_resetjp_2924_;
}
v_resetjp_2924_:
{
lean_object* v___x_2928_; 
if (v_isShared_2926_ == 0)
{
lean_ctor_set_tag(v___x_2925_, 0);
v___x_2928_ = v___x_2925_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2929_; 
v_reuseFailAlloc_2929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2929_, 0, v_a_2923_);
v___x_2928_ = v_reuseFailAlloc_2929_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
v___y_2882_ = v_a_2910_;
v___y_2883_ = v___x_2913_;
v_a_2884_ = v___x_2928_;
goto v___jp_2881_;
}
}
}
}
else
{
lean_object* v___x_2931_; lean_object* v___x_2932_; 
v___x_2931_ = lean_io_get_num_heartbeats();
v___x_2932_ = l_Lean_Meta_mapErrorImp___redArg(v___x_2858_, v___f_2854_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_);
if (lean_ptr_tag(v___x_2932_) == 0)
{
lean_object* v_a_2933_; lean_object* v___x_2935_; uint8_t v_isShared_2936_; uint8_t v_isSharedCheck_2940_; 
v_a_2933_ = lean_ctor_get(v___x_2932_, 0);
v_isSharedCheck_2940_ = !lean_is_exclusive(v___x_2932_);
if (v_isSharedCheck_2940_ == 0)
{
v___x_2935_ = v___x_2932_;
v_isShared_2936_ = v_isSharedCheck_2940_;
goto v_resetjp_2934_;
}
else
{
lean_inc(v_a_2933_);
lean_dec(v___x_2932_);
v___x_2935_ = lean_box(0);
v_isShared_2936_ = v_isSharedCheck_2940_;
goto v_resetjp_2934_;
}
v_resetjp_2934_:
{
lean_object* v___x_2938_; 
if (v_isShared_2936_ == 0)
{
lean_ctor_set_tag(v___x_2935_, 1);
v___x_2938_ = v___x_2935_;
goto v_reusejp_2937_;
}
else
{
lean_object* v_reuseFailAlloc_2939_; 
v_reuseFailAlloc_2939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2939_, 0, v_a_2933_);
v___x_2938_ = v_reuseFailAlloc_2939_;
goto v_reusejp_2937_;
}
v_reusejp_2937_:
{
v___y_2897_ = v_a_2910_;
v___y_2898_ = v___x_2931_;
v_a_2899_ = v___x_2938_;
goto v___jp_2896_;
}
}
}
else
{
lean_object* v_a_2941_; lean_object* v___x_2943_; uint8_t v_isShared_2944_; uint8_t v_isSharedCheck_2948_; 
v_a_2941_ = lean_ctor_get(v___x_2932_, 0);
v_isSharedCheck_2948_ = !lean_is_exclusive(v___x_2932_);
if (v_isSharedCheck_2948_ == 0)
{
v___x_2943_ = v___x_2932_;
v_isShared_2944_ = v_isSharedCheck_2948_;
goto v_resetjp_2942_;
}
else
{
lean_inc(v_a_2941_);
lean_dec(v___x_2932_);
v___x_2943_ = lean_box(0);
v_isShared_2944_ = v_isSharedCheck_2948_;
goto v_resetjp_2942_;
}
v_resetjp_2942_:
{
lean_object* v___x_2946_; 
if (v_isShared_2944_ == 0)
{
lean_ctor_set_tag(v___x_2943_, 0);
v___x_2946_ = v___x_2943_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2947_; 
v_reuseFailAlloc_2947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2947_, 0, v_a_2941_);
v___x_2946_ = v_reuseFailAlloc_2947_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
v___y_2897_ = v_a_2910_;
v___y_2898_ = v___x_2931_;
v_a_2899_ = v___x_2946_;
goto v___jp_2896_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___boxed(lean_object* v_declName_2968_, lean_object* v_type_2969_, lean_object* v_a_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_, lean_object* v_a_2973_, lean_object* v_a_2974_){
_start:
{
lean_object* v_res_2975_; 
v_res_2975_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof(v_declName_2968_, v_type_2969_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
lean_dec(v_a_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_a_2971_);
lean_dec_ref(v_a_2970_);
return v_res_2975_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(lean_object* v_env_2976_, lean_object* v_n_2977_, lean_object* v_x_2978_){
_start:
{
uint8_t v___x_2979_; 
v___x_2979_ = l_Lean_Environment_hasExposedBody(v_env_2976_, v_n_2977_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object* v_env_2980_, lean_object* v_n_2981_, lean_object* v_x_2982_){
_start:
{
uint8_t v_res_2983_; lean_object* v_r_2984_; 
v_res_2983_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(v_env_2980_, v_n_2981_, v_x_2982_);
lean_dec_ref(v_x_2982_);
lean_dec(v_n_2981_);
v_r_2984_ = lean_box(v_res_2983_);
return v_r_2984_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_2985_, lean_object* v_x_2986_){
_start:
{
if (!lean_is_scalar(v_x_2986_))
{
lean_object* v_k_2987_; lean_object* v_v_2988_; lean_object* v_l_2989_; lean_object* v_r_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; 
v_k_2987_ = lean_ctor_get(v_x_2986_, 1);
v_v_2988_ = lean_ctor_get(v_x_2986_, 2);
v_l_2989_ = lean_ctor_get(v_x_2986_, 3);
v_r_2990_ = lean_ctor_get(v_x_2986_, 4);
v___x_2991_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_2985_, v_l_2989_);
lean_inc(v_v_2988_);
lean_inc(v_k_2987_);
v___x_2992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2992_, 0, v_k_2987_);
lean_ctor_set(v___x_2992_, 1, v_v_2988_);
v___x_2993_ = lean_array_push(v___x_2991_, v___x_2992_);
v_init_2985_ = v___x_2993_;
v_x_2986_ = v_r_2990_;
goto _start;
}
else
{
return v_init_2985_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_2995_, lean_object* v_x_2996_){
_start:
{
lean_object* v_res_2997_; 
v_res_2997_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_2995_, v_x_2996_);
lean_dec(v_x_2996_);
return v_res_2997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(lean_object* v_env_3000_, lean_object* v_s_3001_){
_start:
{
lean_object* v___f_3002_; lean_object* v___x_3003_; lean_object* v_all_3004_; lean_object* v___x_3005_; lean_object* v_exported_3006_; lean_object* v___x_3007_; 
v___f_3002_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed), 3, 1);
lean_closure_set(v___f_3002_, 0, v_env_3000_);
v___x_3003_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_));
v_all_3004_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v___x_3003_, v_s_3001_);
v___x_3005_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v___f_3002_, v_s_3001_);
v_exported_3006_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v___x_3003_, v___x_3005_);
lean_dec(v___x_3005_);
lean_inc_ref(v_exported_3006_);
v___x_3007_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3007_, 0, v_exported_3006_);
lean_ctor_set(v___x_3007_, 1, v_exported_3006_);
lean_ctor_set(v___x_3007_, 2, v_all_3004_);
return v___x_3007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; uint8_t v___x_3023_; lean_object* v___x_3024_; 
v___f_3020_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_));
v___x_3021_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_));
v___x_3022_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_));
v___x_3023_ = 1;
v___x_3024_ = l_Lean_mkMapDeclarationExtension___redArg(v___x_3021_, v___x_3022_, v___x_3023_, v___f_3020_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2____boxed(lean_object* v_a_3025_){
_start:
{
lean_object* v_res_3026_; 
v_res_3026_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_();
return v_res_3026_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0(lean_object* v_init_3027_, lean_object* v_t_3028_){
_start:
{
lean_object* v___x_3029_; 
v___x_3029_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0_spec__0(v_init_3027_, v_t_3028_);
return v___x_3029_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_3030_, lean_object* v_t_3031_){
_start:
{
lean_object* v_res_3032_; 
v_res_3032_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2__spec__0(v_init_3030_, v_t_3031_);
lean_dec(v_t_3031_);
return v_res_3032_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0(void){
_start:
{
lean_object* v___x_3033_; lean_object* v___x_3034_; 
v___x_3033_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4);
v___x_3034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3034_, 0, v___x_3033_);
return v___x_3034_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__1(void){
_start:
{
lean_object* v___x_3035_; lean_object* v___x_3036_; 
v___x_3035_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__0, &l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0);
v___x_3036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3036_, 0, v___x_3035_);
lean_ctor_set(v___x_3036_, 1, v___x_3035_);
return v___x_3036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_registerEqnsInfo(lean_object* v_preDef_3037_, lean_object* v_declNames_3038_, lean_object* v_recArgPos_3039_, lean_object* v_fixedParamPerms_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_){
_start:
{
lean_object* v_levelParams_3044_; lean_object* v_declName_3045_; lean_object* v_type_3046_; lean_object* v_value_3047_; lean_object* v___x_3048_; 
v_levelParams_3044_ = lean_ctor_get(v_preDef_3037_, 1);
lean_inc(v_levelParams_3044_);
v_declName_3045_ = lean_ctor_get(v_preDef_3037_, 3);
lean_inc_n(v_declName_3045_, 2);
v_type_3046_ = lean_ctor_get(v_preDef_3037_, 6);
lean_inc_ref(v_type_3046_);
v_value_3047_ = lean_ctor_get(v_preDef_3037_, 7);
lean_inc_ref(v_value_3047_);
lean_dec_ref(v_preDef_3037_);
v___x_3048_ = l_Lean_Meta_ensureEqnReservedNamesAvailable(v_declName_3045_, v_a_3041_, v_a_3042_);
if (lean_ptr_tag(v___x_3048_) == 0)
{
lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3082_; 
v_isSharedCheck_3082_ = !lean_is_exclusive(v___x_3048_);
if (v_isSharedCheck_3082_ == 0)
{
lean_object* v_unused_3083_; 
v_unused_3083_ = lean_ctor_get(v___x_3048_, 0);
lean_dec(v_unused_3083_);
v___x_3050_ = v___x_3048_;
v_isShared_3051_ = v_isSharedCheck_3082_;
goto v_resetjp_3049_;
}
else
{
lean_dec(v___x_3048_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3082_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v___x_3052_; lean_object* v_env_3053_; lean_object* v_nextMacroScope_3054_; lean_object* v_ngen_3055_; lean_object* v_auxDeclNGen_3056_; lean_object* v_traceState_3057_; lean_object* v_recordedDeps_3058_; lean_object* v_messages_3059_; lean_object* v_infoState_3060_; lean_object* v_snapshotTasks_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3080_; 
v___x_3052_ = lean_st_ref_take(v_a_3042_);
v_env_3053_ = lean_ctor_get(v___x_3052_, 0);
v_nextMacroScope_3054_ = lean_ctor_get(v___x_3052_, 1);
v_ngen_3055_ = lean_ctor_get(v___x_3052_, 2);
v_auxDeclNGen_3056_ = lean_ctor_get(v___x_3052_, 3);
v_traceState_3057_ = lean_ctor_get(v___x_3052_, 4);
v_recordedDeps_3058_ = lean_ctor_get(v___x_3052_, 6);
v_messages_3059_ = lean_ctor_get(v___x_3052_, 7);
v_infoState_3060_ = lean_ctor_get(v___x_3052_, 8);
v_snapshotTasks_3061_ = lean_ctor_get(v___x_3052_, 9);
v_isSharedCheck_3080_ = !lean_is_exclusive(v___x_3052_);
if (v_isSharedCheck_3080_ == 0)
{
lean_object* v_unused_3081_; 
v_unused_3081_ = lean_ctor_get(v___x_3052_, 5);
lean_dec(v_unused_3081_);
v___x_3063_ = v___x_3052_;
v_isShared_3064_ = v_isSharedCheck_3080_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_snapshotTasks_3061_);
lean_inc(v_infoState_3060_);
lean_inc(v_messages_3059_);
lean_inc(v_recordedDeps_3058_);
lean_inc(v_traceState_3057_);
lean_inc(v_auxDeclNGen_3056_);
lean_inc(v_ngen_3055_);
lean_inc(v_nextMacroScope_3054_);
lean_inc(v_env_3053_);
lean_dec(v___x_3052_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3080_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; uint8_t v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3074_; 
v___x_3065_ = lean_box(0);
v___x_3066_ = l_Lean_Elab_Structural_eqnInfoExt;
lean_inc(v_recArgPos_3039_);
lean_inc_n(v_declName_3045_, 2);
v___x_3067_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_3067_, 0, v_declName_3045_);
lean_ctor_set(v___x_3067_, 1, v_levelParams_3044_);
lean_ctor_set(v___x_3067_, 2, v_type_3046_);
lean_ctor_set(v___x_3067_, 3, v_value_3047_);
lean_ctor_set(v___x_3067_, 4, v_recArgPos_3039_);
lean_ctor_set(v___x_3067_, 5, v_declNames_3038_);
lean_ctor_set(v___x_3067_, 6, v_fixedParamPerms_3040_);
v___x_3068_ = 0;
v___x_3069_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_3066_, v_env_3053_, v_declName_3045_, v___x_3067_, v___x_3068_);
v___x_3070_ = l_Lean_Meta_structuralRecArgPosExt;
v___x_3071_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_3070_, v___x_3069_, v_declName_3045_, v_recArgPos_3039_, v___x_3068_);
v___x_3072_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__1, &l_Lean_Elab_Structural_registerEqnsInfo___closed__1_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__1);
if (v_isShared_3064_ == 0)
{
lean_ctor_set(v___x_3063_, 5, v___x_3072_);
lean_ctor_set(v___x_3063_, 0, v___x_3071_);
v___x_3074_ = v___x_3063_;
goto v_reusejp_3073_;
}
else
{
lean_object* v_reuseFailAlloc_3079_; 
v_reuseFailAlloc_3079_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3079_, 0, v___x_3071_);
lean_ctor_set(v_reuseFailAlloc_3079_, 1, v_nextMacroScope_3054_);
lean_ctor_set(v_reuseFailAlloc_3079_, 2, v_ngen_3055_);
lean_ctor_set(v_reuseFailAlloc_3079_, 3, v_auxDeclNGen_3056_);
lean_ctor_set(v_reuseFailAlloc_3079_, 4, v_traceState_3057_);
lean_ctor_set(v_reuseFailAlloc_3079_, 5, v___x_3072_);
lean_ctor_set(v_reuseFailAlloc_3079_, 6, v_recordedDeps_3058_);
lean_ctor_set(v_reuseFailAlloc_3079_, 7, v_messages_3059_);
lean_ctor_set(v_reuseFailAlloc_3079_, 8, v_infoState_3060_);
lean_ctor_set(v_reuseFailAlloc_3079_, 9, v_snapshotTasks_3061_);
v___x_3074_ = v_reuseFailAlloc_3079_;
goto v_reusejp_3073_;
}
v_reusejp_3073_:
{
lean_object* v___x_3075_; lean_object* v___x_3077_; 
v___x_3075_ = lean_st_ref_put(v_a_3042_, v___x_3074_);
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 0, v___x_3065_);
v___x_3077_ = v___x_3050_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3078_; 
v_reuseFailAlloc_3078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3078_, 0, v___x_3065_);
v___x_3077_ = v_reuseFailAlloc_3078_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
return v___x_3077_;
}
}
}
}
}
else
{
lean_dec_ref(v_value_3047_);
lean_dec_ref(v_type_3046_);
lean_dec(v_declName_3045_);
lean_dec(v_levelParams_3044_);
lean_dec_ref(v_fixedParamPerms_3040_);
lean_dec(v_recArgPos_3039_);
lean_dec_ref(v_declNames_3038_);
return v___x_3048_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_registerEqnsInfo___boxed(lean_object* v_preDef_3084_, lean_object* v_declNames_3085_, lean_object* v_recArgPos_3086_, lean_object* v_fixedParamPerms_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_){
_start:
{
lean_object* v_res_3091_; 
v_res_3091_ = l_Lean_Elab_Structural_registerEqnsInfo(v_preDef_3084_, v_declNames_3085_, v_recArgPos_3086_, v_fixedParamPerms_3087_, v_a_3088_, v_a_3089_);
lean_dec(v_a_3089_);
lean_dec_ref(v_a_3088_);
return v_res_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(lean_object* v_e_3092_, lean_object* v_k_3093_, uint8_t v_cleanupAnnotations_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_){
_start:
{
lean_object* v___f_3100_; uint8_t v___x_3101_; uint8_t v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___f_3100_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_findBRecOnLHS_go_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3100_, 0, v_k_3093_);
v___x_3101_ = 1;
v___x_3102_ = 0;
v___x_3103_ = lean_box(0);
v___x_3104_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_3092_, v___x_3101_, v___x_3102_, v___x_3101_, v___x_3102_, v___x_3103_, v___f_3100_, v_cleanupAnnotations_3094_, v___y_3095_, v___y_3096_, v___y_3097_, v___y_3098_);
if (lean_ptr_tag(v___x_3104_) == 0)
{
lean_object* v_a_3105_; lean_object* v___x_3107_; uint8_t v_isShared_3108_; uint8_t v_isSharedCheck_3112_; 
v_a_3105_ = lean_ctor_get(v___x_3104_, 0);
v_isSharedCheck_3112_ = !lean_is_exclusive(v___x_3104_);
if (v_isSharedCheck_3112_ == 0)
{
v___x_3107_ = v___x_3104_;
v_isShared_3108_ = v_isSharedCheck_3112_;
goto v_resetjp_3106_;
}
else
{
lean_inc(v_a_3105_);
lean_dec(v___x_3104_);
v___x_3107_ = lean_box(0);
v_isShared_3108_ = v_isSharedCheck_3112_;
goto v_resetjp_3106_;
}
v_resetjp_3106_:
{
lean_object* v___x_3110_; 
if (v_isShared_3108_ == 0)
{
v___x_3110_ = v___x_3107_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v_a_3105_);
v___x_3110_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
return v___x_3110_;
}
}
}
else
{
lean_object* v_a_3113_; lean_object* v___x_3115_; uint8_t v_isShared_3116_; uint8_t v_isSharedCheck_3120_; 
v_a_3113_ = lean_ctor_get(v___x_3104_, 0);
v_isSharedCheck_3120_ = !lean_is_exclusive(v___x_3104_);
if (v_isSharedCheck_3120_ == 0)
{
v___x_3115_ = v___x_3104_;
v_isShared_3116_ = v_isSharedCheck_3120_;
goto v_resetjp_3114_;
}
else
{
lean_inc(v_a_3113_);
lean_dec(v___x_3104_);
v___x_3115_ = lean_box(0);
v_isShared_3116_ = v_isSharedCheck_3120_;
goto v_resetjp_3114_;
}
v_resetjp_3114_:
{
lean_object* v___x_3118_; 
if (v_isShared_3116_ == 0)
{
v___x_3118_ = v___x_3115_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3119_; 
v_reuseFailAlloc_3119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3119_, 0, v_a_3113_);
v___x_3118_ = v_reuseFailAlloc_3119_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
return v___x_3118_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg___boxed(lean_object* v_e_3121_, lean_object* v_k_3122_, lean_object* v_cleanupAnnotations_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3129_; lean_object* v_res_3130_; 
v_cleanupAnnotations_boxed_3129_ = lean_unbox(v_cleanupAnnotations_3123_);
v_res_3130_ = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(v_e_3121_, v_k_3122_, v_cleanupAnnotations_boxed_3129_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_);
lean_dec(v___y_3127_);
lean_dec_ref(v___y_3126_);
lean_dec(v___y_3125_);
lean_dec_ref(v___y_3124_);
return v_res_3130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2(lean_object* v_00_u03b1_3131_, lean_object* v_e_3132_, lean_object* v_k_3133_, uint8_t v_cleanupAnnotations_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_){
_start:
{
lean_object* v___x_3140_; 
v___x_3140_ = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(v_e_3132_, v_k_3133_, v_cleanupAnnotations_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_);
return v___x_3140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___boxed(lean_object* v_00_u03b1_3141_, lean_object* v_e_3142_, lean_object* v_k_3143_, lean_object* v_cleanupAnnotations_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3150_; lean_object* v_res_3151_; 
v_cleanupAnnotations_boxed_3150_ = lean_unbox(v_cleanupAnnotations_3144_);
v_res_3151_ = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2(v_00_u03b1_3141_, v_e_3142_, v_k_3143_, v_cleanupAnnotations_boxed_3150_, v___y_3145_, v___y_3146_, v___y_3147_, v___y_3148_);
lean_dec(v___y_3148_);
lean_dec_ref(v___y_3147_);
lean_dec(v___y_3146_);
lean_dec_ref(v___y_3145_);
return v_res_3151_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(lean_object* v___y_3152_, uint8_t v_isExporting_3153_, lean_object* v___x_3154_, lean_object* v___y_3155_, lean_object* v___x_3156_, lean_object* v_a_x3f_3157_){
_start:
{
lean_object* v___x_3159_; lean_object* v_env_3160_; lean_object* v_nextMacroScope_3161_; lean_object* v_ngen_3162_; lean_object* v_auxDeclNGen_3163_; lean_object* v_traceState_3164_; lean_object* v_recordedDeps_3165_; lean_object* v_messages_3166_; lean_object* v_infoState_3167_; lean_object* v_snapshotTasks_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3193_; 
v___x_3159_ = lean_st_ref_take(v___y_3152_);
v_env_3160_ = lean_ctor_get(v___x_3159_, 0);
v_nextMacroScope_3161_ = lean_ctor_get(v___x_3159_, 1);
v_ngen_3162_ = lean_ctor_get(v___x_3159_, 2);
v_auxDeclNGen_3163_ = lean_ctor_get(v___x_3159_, 3);
v_traceState_3164_ = lean_ctor_get(v___x_3159_, 4);
v_recordedDeps_3165_ = lean_ctor_get(v___x_3159_, 6);
v_messages_3166_ = lean_ctor_get(v___x_3159_, 7);
v_infoState_3167_ = lean_ctor_get(v___x_3159_, 8);
v_snapshotTasks_3168_ = lean_ctor_get(v___x_3159_, 9);
v_isSharedCheck_3193_ = !lean_is_exclusive(v___x_3159_);
if (v_isSharedCheck_3193_ == 0)
{
lean_object* v_unused_3194_; 
v_unused_3194_ = lean_ctor_get(v___x_3159_, 5);
lean_dec(v_unused_3194_);
v___x_3170_ = v___x_3159_;
v_isShared_3171_ = v_isSharedCheck_3193_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_snapshotTasks_3168_);
lean_inc(v_infoState_3167_);
lean_inc(v_messages_3166_);
lean_inc(v_recordedDeps_3165_);
lean_inc(v_traceState_3164_);
lean_inc(v_auxDeclNGen_3163_);
lean_inc(v_ngen_3162_);
lean_inc(v_nextMacroScope_3161_);
lean_inc(v_env_3160_);
lean_dec(v___x_3159_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3193_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3172_; lean_object* v___x_3174_; 
v___x_3172_ = l_Lean_Environment_setExporting(v_env_3160_, v_isExporting_3153_);
if (v_isShared_3171_ == 0)
{
lean_ctor_set(v___x_3170_, 5, v___x_3154_);
lean_ctor_set(v___x_3170_, 0, v___x_3172_);
v___x_3174_ = v___x_3170_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v___x_3172_);
lean_ctor_set(v_reuseFailAlloc_3192_, 1, v_nextMacroScope_3161_);
lean_ctor_set(v_reuseFailAlloc_3192_, 2, v_ngen_3162_);
lean_ctor_set(v_reuseFailAlloc_3192_, 3, v_auxDeclNGen_3163_);
lean_ctor_set(v_reuseFailAlloc_3192_, 4, v_traceState_3164_);
lean_ctor_set(v_reuseFailAlloc_3192_, 5, v___x_3154_);
lean_ctor_set(v_reuseFailAlloc_3192_, 6, v_recordedDeps_3165_);
lean_ctor_set(v_reuseFailAlloc_3192_, 7, v_messages_3166_);
lean_ctor_set(v_reuseFailAlloc_3192_, 8, v_infoState_3167_);
lean_ctor_set(v_reuseFailAlloc_3192_, 9, v_snapshotTasks_3168_);
v___x_3174_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v_mctx_3177_; lean_object* v_zetaDeltaFVarIds_3178_; lean_object* v_postponed_3179_; lean_object* v_diag_3180_; lean_object* v___x_3182_; uint8_t v_isShared_3183_; uint8_t v_isSharedCheck_3190_; 
v___x_3175_ = lean_st_ref_put(v___y_3152_, v___x_3174_);
v___x_3176_ = lean_st_ref_take(v___y_3155_);
v_mctx_3177_ = lean_ctor_get(v___x_3176_, 0);
v_zetaDeltaFVarIds_3178_ = lean_ctor_get(v___x_3176_, 2);
v_postponed_3179_ = lean_ctor_get(v___x_3176_, 3);
v_diag_3180_ = lean_ctor_get(v___x_3176_, 4);
v_isSharedCheck_3190_ = !lean_is_exclusive(v___x_3176_);
if (v_isSharedCheck_3190_ == 0)
{
lean_object* v_unused_3191_; 
v_unused_3191_ = lean_ctor_get(v___x_3176_, 1);
lean_dec(v_unused_3191_);
v___x_3182_ = v___x_3176_;
v_isShared_3183_ = v_isSharedCheck_3190_;
goto v_resetjp_3181_;
}
else
{
lean_inc(v_diag_3180_);
lean_inc(v_postponed_3179_);
lean_inc(v_zetaDeltaFVarIds_3178_);
lean_inc(v_mctx_3177_);
lean_dec(v___x_3176_);
v___x_3182_ = lean_box(0);
v_isShared_3183_ = v_isSharedCheck_3190_;
goto v_resetjp_3181_;
}
v_resetjp_3181_:
{
lean_object* v___x_3184_; lean_object* v___x_3186_; 
v___x_3184_ = lean_box(0);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 1, v___x_3156_);
v___x_3186_ = v___x_3182_;
goto v_reusejp_3185_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v_mctx_3177_);
lean_ctor_set(v_reuseFailAlloc_3189_, 1, v___x_3156_);
lean_ctor_set(v_reuseFailAlloc_3189_, 2, v_zetaDeltaFVarIds_3178_);
lean_ctor_set(v_reuseFailAlloc_3189_, 3, v_postponed_3179_);
lean_ctor_set(v_reuseFailAlloc_3189_, 4, v_diag_3180_);
v___x_3186_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3185_;
}
v_reusejp_3185_:
{
lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3187_ = lean_st_ref_put(v___y_3155_, v___x_3186_);
v___x_3188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3188_, 0, v___x_3184_);
return v___x_3188_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v___y_3195_, lean_object* v_isExporting_3196_, lean_object* v___x_3197_, lean_object* v___y_3198_, lean_object* v___x_3199_, lean_object* v_a_x3f_3200_, lean_object* v___y_3201_){
_start:
{
uint8_t v_isExporting_boxed_3202_; lean_object* v_res_3203_; 
v_isExporting_boxed_3202_ = lean_unbox(v_isExporting_3196_);
v_res_3203_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(v___y_3195_, v_isExporting_boxed_3202_, v___x_3197_, v___y_3198_, v___x_3199_, v_a_x3f_3200_);
lean_dec(v_a_x3f_3200_);
lean_dec(v___y_3198_);
lean_dec(v___y_3195_);
return v_res_3203_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_3204_; lean_object* v___x_3205_; 
v___x_3204_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4);
v___x_3205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3205_, 0, v___x_3204_);
return v___x_3205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg(){
_start:
{
lean_object* v___x_3207_; 
v___x_3207_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___closed__0);
return v___x_3207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v___dummy_3208_){
_start:
{
lean_object* v_res_3209_; 
v_res_3209_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg();
return v_res_3209_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_3210_; lean_object* v___x_3211_; 
v___x_3210_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__4);
v___x_3211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3211_, 0, v___x_3210_);
return v___x_3211_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg(){
_start:
{
lean_object* v___x_3213_; 
v___x_3213_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___closed__0);
return v___x_3213_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v___dummy_3214_){
_start:
{
lean_object* v_res_3215_; 
v_res_3215_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg();
return v_res_3215_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3216_; 
v___x_3216_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6___redArg();
return v___x_3216_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3217_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__0, &l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0);
v___x_3218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3217_);
lean_ctor_set(v___x_3218_, 1, v___x_3217_);
return v___x_3218_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3219_ = lean_unsigned_to_nat(0u);
v___x_3220_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__0, &l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0);
v___x_3221_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3221_, 0, v___x_3220_);
lean_ctor_set(v___x_3221_, 1, v___x_3220_);
lean_ctor_set(v___x_3221_, 2, v___x_3219_);
return v___x_3221_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_3222_; 
v___x_3222_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4___redArg();
return v___x_3222_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_3223_; lean_object* v___x_3224_; 
v___x_3223_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3);
v___x_3224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3224_, 0, v___x_3223_);
lean_ctor_set(v___x_3224_, 1, v___x_3223_);
return v___x_3224_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; 
v___x_3225_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3);
v___x_3226_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__4);
v___x_3227_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__2);
v___x_3228_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__1);
v___x_3229_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__0, &l_Lean_Elab_Structural_registerEqnsInfo___closed__0_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__0);
v___x_3230_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0);
v___x_3231_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3231_, 0, v___x_3230_);
lean_ctor_set(v___x_3231_, 1, v___x_3229_);
lean_ctor_set(v___x_3231_, 2, v___x_3228_);
lean_ctor_set(v___x_3231_, 3, v___x_3229_);
lean_ctor_set(v___x_3231_, 4, v___x_3229_);
lean_ctor_set(v___x_3231_, 5, v___x_3229_);
lean_ctor_set(v___x_3231_, 6, v___x_3227_);
lean_ctor_set(v___x_3231_, 7, v___x_3226_);
lean_ctor_set(v___x_3231_, 8, v___x_3225_);
return v___x_3231_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(lean_object* v_x_3232_, uint8_t v_isExporting_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
lean_object* v___x_3239_; lean_object* v_env_3240_; lean_object* v___x_3241_; uint8_t v_isModule_3242_; 
v___x_3239_ = lean_st_ref_get(v___y_3237_);
v_env_3240_ = lean_ctor_get(v___x_3239_, 0);
lean_inc_ref(v_env_3240_);
lean_dec(v___x_3239_);
v___x_3241_ = l_Lean_Environment_header(v_env_3240_);
v_isModule_3242_ = lean_ctor_get_uint8(v___x_3241_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3241_);
if (v_isModule_3242_ == 0)
{
lean_object* v___x_3243_; 
lean_dec_ref(v_env_3240_);
lean_inc(v___y_3237_);
lean_inc_ref(v___y_3236_);
lean_inc(v___y_3235_);
lean_inc_ref(v___y_3234_);
v___x_3243_ = lean_apply_5(v_x_3232_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_, lean_box(0));
return v___x_3243_;
}
else
{
uint8_t v_isExporting_3244_; 
v_isExporting_3244_ = lean_ctor_get_uint8(v_env_3240_, sizeof(void*)*13);
lean_dec_ref(v_env_3240_);
if (v_isExporting_3233_ == 0)
{
if (v_isExporting_3244_ == 0)
{
lean_object* v___x_3311_; 
lean_inc(v___y_3237_);
lean_inc_ref(v___y_3236_);
lean_inc(v___y_3235_);
lean_inc_ref(v___y_3234_);
v___x_3311_ = lean_apply_5(v_x_3232_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_, lean_box(0));
return v___x_3311_;
}
else
{
goto v___jp_3245_;
}
}
else
{
if (v_isExporting_3244_ == 0)
{
goto v___jp_3245_;
}
else
{
lean_object* v___x_3312_; 
lean_inc(v___y_3237_);
lean_inc_ref(v___y_3236_);
lean_inc(v___y_3235_);
lean_inc_ref(v___y_3234_);
v___x_3312_ = lean_apply_5(v_x_3232_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_, lean_box(0));
return v___x_3312_;
}
}
v___jp_3245_:
{
lean_object* v___x_3246_; lean_object* v_env_3247_; lean_object* v_nextMacroScope_3248_; lean_object* v_ngen_3249_; lean_object* v_auxDeclNGen_3250_; lean_object* v_traceState_3251_; lean_object* v_recordedDeps_3252_; lean_object* v_messages_3253_; lean_object* v_infoState_3254_; lean_object* v_snapshotTasks_3255_; lean_object* v___x_3257_; uint8_t v_isShared_3258_; uint8_t v_isSharedCheck_3309_; 
v___x_3246_ = lean_st_ref_take(v___y_3237_);
v_env_3247_ = lean_ctor_get(v___x_3246_, 0);
v_nextMacroScope_3248_ = lean_ctor_get(v___x_3246_, 1);
v_ngen_3249_ = lean_ctor_get(v___x_3246_, 2);
v_auxDeclNGen_3250_ = lean_ctor_get(v___x_3246_, 3);
v_traceState_3251_ = lean_ctor_get(v___x_3246_, 4);
v_recordedDeps_3252_ = lean_ctor_get(v___x_3246_, 6);
v_messages_3253_ = lean_ctor_get(v___x_3246_, 7);
v_infoState_3254_ = lean_ctor_get(v___x_3246_, 8);
v_snapshotTasks_3255_ = lean_ctor_get(v___x_3246_, 9);
v_isSharedCheck_3309_ = !lean_is_exclusive(v___x_3246_);
if (v_isSharedCheck_3309_ == 0)
{
lean_object* v_unused_3310_; 
v_unused_3310_ = lean_ctor_get(v___x_3246_, 5);
lean_dec(v_unused_3310_);
v___x_3257_ = v___x_3246_;
v_isShared_3258_ = v_isSharedCheck_3309_;
goto v_resetjp_3256_;
}
else
{
lean_inc(v_snapshotTasks_3255_);
lean_inc(v_infoState_3254_);
lean_inc(v_messages_3253_);
lean_inc(v_recordedDeps_3252_);
lean_inc(v_traceState_3251_);
lean_inc(v_auxDeclNGen_3250_);
lean_inc(v_ngen_3249_);
lean_inc(v_nextMacroScope_3248_);
lean_inc(v_env_3247_);
lean_dec(v___x_3246_);
v___x_3257_ = lean_box(0);
v_isShared_3258_ = v_isSharedCheck_3309_;
goto v_resetjp_3256_;
}
v_resetjp_3256_:
{
lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3262_; 
v___x_3259_ = l_Lean_Environment_setExporting(v_env_3247_, v_isExporting_3233_);
v___x_3260_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__1, &l_Lean_Elab_Structural_registerEqnsInfo___closed__1_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__1);
if (v_isShared_3258_ == 0)
{
lean_ctor_set(v___x_3257_, 5, v___x_3260_);
lean_ctor_set(v___x_3257_, 0, v___x_3259_);
v___x_3262_ = v___x_3257_;
goto v_reusejp_3261_;
}
else
{
lean_object* v_reuseFailAlloc_3308_; 
v_reuseFailAlloc_3308_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3308_, 0, v___x_3259_);
lean_ctor_set(v_reuseFailAlloc_3308_, 1, v_nextMacroScope_3248_);
lean_ctor_set(v_reuseFailAlloc_3308_, 2, v_ngen_3249_);
lean_ctor_set(v_reuseFailAlloc_3308_, 3, v_auxDeclNGen_3250_);
lean_ctor_set(v_reuseFailAlloc_3308_, 4, v_traceState_3251_);
lean_ctor_set(v_reuseFailAlloc_3308_, 5, v___x_3260_);
lean_ctor_set(v_reuseFailAlloc_3308_, 6, v_recordedDeps_3252_);
lean_ctor_set(v_reuseFailAlloc_3308_, 7, v_messages_3253_);
lean_ctor_set(v_reuseFailAlloc_3308_, 8, v_infoState_3254_);
lean_ctor_set(v_reuseFailAlloc_3308_, 9, v_snapshotTasks_3255_);
v___x_3262_ = v_reuseFailAlloc_3308_;
goto v_reusejp_3261_;
}
v_reusejp_3261_:
{
lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v_mctx_3265_; lean_object* v_zetaDeltaFVarIds_3266_; lean_object* v_postponed_3267_; lean_object* v_diag_3268_; lean_object* v___x_3270_; uint8_t v_isShared_3271_; uint8_t v_isSharedCheck_3306_; 
v___x_3263_ = lean_st_ref_put(v___y_3237_, v___x_3262_);
v___x_3264_ = lean_st_ref_take(v___y_3235_);
v_mctx_3265_ = lean_ctor_get(v___x_3264_, 0);
v_zetaDeltaFVarIds_3266_ = lean_ctor_get(v___x_3264_, 2);
v_postponed_3267_ = lean_ctor_get(v___x_3264_, 3);
v_diag_3268_ = lean_ctor_get(v___x_3264_, 4);
v_isSharedCheck_3306_ = !lean_is_exclusive(v___x_3264_);
if (v_isSharedCheck_3306_ == 0)
{
lean_object* v_unused_3307_; 
v_unused_3307_ = lean_ctor_get(v___x_3264_, 1);
lean_dec(v_unused_3307_);
v___x_3270_ = v___x_3264_;
v_isShared_3271_ = v_isSharedCheck_3306_;
goto v_resetjp_3269_;
}
else
{
lean_inc(v_diag_3268_);
lean_inc(v_postponed_3267_);
lean_inc(v_zetaDeltaFVarIds_3266_);
lean_inc(v_mctx_3265_);
lean_dec(v___x_3264_);
v___x_3270_ = lean_box(0);
v_isShared_3271_ = v_isSharedCheck_3306_;
goto v_resetjp_3269_;
}
v_resetjp_3269_:
{
lean_object* v___x_3272_; lean_object* v___x_3274_; 
v___x_3272_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__5);
if (v_isShared_3271_ == 0)
{
lean_ctor_set(v___x_3270_, 1, v___x_3272_);
v___x_3274_ = v___x_3270_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v_mctx_3265_);
lean_ctor_set(v_reuseFailAlloc_3305_, 1, v___x_3272_);
lean_ctor_set(v_reuseFailAlloc_3305_, 2, v_zetaDeltaFVarIds_3266_);
lean_ctor_set(v_reuseFailAlloc_3305_, 3, v_postponed_3267_);
lean_ctor_set(v_reuseFailAlloc_3305_, 4, v_diag_3268_);
v___x_3274_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
lean_object* v___x_3275_; lean_object* v_r_3276_; 
v___x_3275_ = lean_st_ref_put(v___y_3235_, v___x_3274_);
lean_inc(v___y_3237_);
lean_inc_ref(v___y_3236_);
lean_inc(v___y_3235_);
lean_inc_ref(v___y_3234_);
v_r_3276_ = lean_apply_5(v_x_3232_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_, lean_box(0));
if (lean_ptr_tag(v_r_3276_) == 0)
{
lean_object* v_a_3277_; lean_object* v___x_3279_; uint8_t v_isShared_3280_; uint8_t v_isSharedCheck_3293_; 
v_a_3277_ = lean_ctor_get(v_r_3276_, 0);
v_isSharedCheck_3293_ = !lean_is_exclusive(v_r_3276_);
if (v_isSharedCheck_3293_ == 0)
{
v___x_3279_ = v_r_3276_;
v_isShared_3280_ = v_isSharedCheck_3293_;
goto v_resetjp_3278_;
}
else
{
lean_inc(v_a_3277_);
lean_dec(v_r_3276_);
v___x_3279_ = lean_box(0);
v_isShared_3280_ = v_isSharedCheck_3293_;
goto v_resetjp_3278_;
}
v_resetjp_3278_:
{
lean_object* v___x_3282_; 
lean_inc(v_a_3277_);
if (v_isShared_3280_ == 0)
{
lean_ctor_set_tag(v___x_3279_, 1);
v___x_3282_ = v___x_3279_;
goto v_reusejp_3281_;
}
else
{
lean_object* v_reuseFailAlloc_3292_; 
v_reuseFailAlloc_3292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3292_, 0, v_a_3277_);
v___x_3282_ = v_reuseFailAlloc_3292_;
goto v_reusejp_3281_;
}
v_reusejp_3281_:
{
lean_object* v___x_3283_; lean_object* v___x_3285_; uint8_t v_isShared_3286_; uint8_t v_isSharedCheck_3290_; 
v___x_3283_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(v___y_3237_, v_isExporting_3244_, v___x_3260_, v___y_3235_, v___x_3272_, v___x_3282_);
lean_dec_ref(v___x_3282_);
v_isSharedCheck_3290_ = !lean_is_exclusive(v___x_3283_);
if (v_isSharedCheck_3290_ == 0)
{
lean_object* v_unused_3291_; 
v_unused_3291_ = lean_ctor_get(v___x_3283_, 0);
lean_dec(v_unused_3291_);
v___x_3285_ = v___x_3283_;
v_isShared_3286_ = v_isSharedCheck_3290_;
goto v_resetjp_3284_;
}
else
{
lean_dec(v___x_3283_);
v___x_3285_ = lean_box(0);
v_isShared_3286_ = v_isSharedCheck_3290_;
goto v_resetjp_3284_;
}
v_resetjp_3284_:
{
lean_object* v___x_3288_; 
if (v_isShared_3286_ == 0)
{
lean_ctor_set(v___x_3285_, 0, v_a_3277_);
v___x_3288_ = v___x_3285_;
goto v_reusejp_3287_;
}
else
{
lean_object* v_reuseFailAlloc_3289_; 
v_reuseFailAlloc_3289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3289_, 0, v_a_3277_);
v___x_3288_ = v_reuseFailAlloc_3289_;
goto v_reusejp_3287_;
}
v_reusejp_3287_:
{
return v___x_3288_;
}
}
}
}
}
else
{
lean_object* v_a_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3298_; uint8_t v_isShared_3299_; uint8_t v_isSharedCheck_3303_; 
v_a_3294_ = lean_ctor_get(v_r_3276_, 0);
lean_inc(v_a_3294_);
lean_dec_ref_known(v_r_3276_, 1);
v___x_3295_ = lean_box(0);
v___x_3296_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___lam__0(v___y_3237_, v_isExporting_3244_, v___x_3260_, v___y_3235_, v___x_3272_, v___x_3295_);
v_isSharedCheck_3303_ = !lean_is_exclusive(v___x_3296_);
if (v_isSharedCheck_3303_ == 0)
{
lean_object* v_unused_3304_; 
v_unused_3304_ = lean_ctor_get(v___x_3296_, 0);
lean_dec(v_unused_3304_);
v___x_3298_ = v___x_3296_;
v_isShared_3299_ = v_isSharedCheck_3303_;
goto v_resetjp_3297_;
}
else
{
lean_dec(v___x_3296_);
v___x_3298_ = lean_box(0);
v_isShared_3299_ = v_isSharedCheck_3303_;
goto v_resetjp_3297_;
}
v_resetjp_3297_:
{
lean_object* v___x_3301_; 
if (v_isShared_3299_ == 0)
{
lean_ctor_set_tag(v___x_3298_, 1);
lean_ctor_set(v___x_3298_, 0, v_a_3294_);
v___x_3301_ = v___x_3298_;
goto v_reusejp_3300_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v_a_3294_);
v___x_3301_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3300_;
}
v_reusejp_3300_:
{
return v___x_3301_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___boxed(lean_object* v_x_3313_, lean_object* v_isExporting_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_){
_start:
{
uint8_t v_isExporting_boxed_3320_; lean_object* v_res_3321_; 
v_isExporting_boxed_3320_ = lean_unbox(v_isExporting_3314_);
v_res_3321_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(v_x_3313_, v_isExporting_boxed_3320_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
lean_dec(v___y_3318_);
lean_dec_ref(v___y_3317_);
lean_dec(v___y_3316_);
lean_dec_ref(v___y_3315_);
return v_res_3321_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(lean_object* v_x_3322_, uint8_t v_when_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_){
_start:
{
if (v_when_3323_ == 0)
{
lean_object* v___x_3329_; 
lean_inc(v___y_3327_);
lean_inc_ref(v___y_3326_);
lean_inc(v___y_3325_);
lean_inc_ref(v___y_3324_);
v___x_3329_ = lean_apply_5(v_x_3322_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_, lean_box(0));
return v___x_3329_;
}
else
{
uint8_t v___x_3330_; lean_object* v___x_3331_; 
v___x_3330_ = 0;
v___x_3331_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(v_x_3322_, v___x_3330_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
return v___x_3331_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg___boxed(lean_object* v_x_3332_, lean_object* v_when_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_, lean_object* v___y_3338_){
_start:
{
uint8_t v_when_boxed_3339_; lean_object* v_res_3340_; 
v_when_boxed_3339_ = lean_unbox(v_when_3333_);
v_res_3340_ = l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(v_x_3332_, v_when_boxed_3339_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_);
lean_dec(v___y_3337_);
lean_dec_ref(v___y_3336_);
lean_dec(v___y_3335_);
lean_dec_ref(v___y_3334_);
return v_res_3340_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__0(lean_object* v_a_3341_, lean_object* v_a_3342_){
_start:
{
if (!lean_is_scalar(v_a_3341_))
{
lean_object* v_head_3344_; lean_object* v_tail_3345_; lean_object* v___x_3347_; uint8_t v_isShared_3348_; uint8_t v_isSharedCheck_3354_; 
v_head_3344_ = lean_ctor_get(v_a_3341_, 0);
v_tail_3345_ = lean_ctor_get(v_a_3341_, 1);
v_isSharedCheck_3354_ = !lean_is_exclusive(v_a_3341_);
if (v_isSharedCheck_3354_ == 0)
{
v___x_3347_ = v_a_3341_;
v_isShared_3348_ = v_isSharedCheck_3354_;
goto v_resetjp_3346_;
}
else
{
lean_inc(v_tail_3345_);
lean_inc(v_head_3344_);
lean_dec(v_a_3341_);
v___x_3347_ = lean_box(0);
v_isShared_3348_ = v_isSharedCheck_3354_;
goto v_resetjp_3346_;
}
v_resetjp_3346_:
{
lean_object* v___x_3349_; lean_object* v___x_3351_; 
v___x_3349_ = l_Lean_mkLevelParam(v_head_3344_);
if (v_isShared_3348_ == 0)
{
lean_ctor_set(v___x_3347_, 1, v_a_3342_);
lean_ctor_set(v___x_3347_, 0, v___x_3349_);
v___x_3351_ = v___x_3347_;
goto v_reusejp_3350_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v___x_3349_);
lean_ctor_set(v_reuseFailAlloc_3353_, 1, v_a_3342_);
v___x_3351_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3350_;
}
v_reusejp_3350_:
{
v_a_3341_ = v_tail_3345_;
v_a_3342_ = v___x_3351_;
goto _start;
}
}
}
else
{
lean_object* v___x_3343_; 
v___x_3343_ = l_List_reverse___redArg(v_a_3342_);
return v___x_3343_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0(lean_object* v_levelParams_3355_, lean_object* v_declName_3356_, lean_object* v_name_3357_, lean_object* v_xs_3358_, lean_object* v_body_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_){
_start:
{
lean_object* v___x_3365_; lean_object* v_us_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3365_ = lean_box(0);
lean_inc(v_levelParams_3355_);
v_us_3366_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__0(v_levelParams_3355_, v___x_3365_);
lean_inc(v_declName_3356_);
v___x_3367_ = l_Lean_mkConst(v_declName_3356_, v_us_3366_);
v___x_3368_ = l_Lean_mkAppN(v___x_3367_, v_xs_3358_);
v___x_3369_ = l_Lean_Meta_mkEq(v___x_3368_, v_body_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3369_) == 0)
{
lean_object* v_a_3370_; lean_object* v___x_3371_; uint8_t v___x_3372_; lean_object* v___x_3373_; 
v_a_3370_ = lean_ctor_get(v___x_3369_, 0);
lean_inc_n(v_a_3370_, 2);
lean_dec_ref_known(v___x_3369_, 1);
v___x_3371_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof___boxed), 7, 2);
lean_closure_set(v___x_3371_, 0, v_declName_3356_);
lean_closure_set(v___x_3371_, 1, v_a_3370_);
v___x_3372_ = 1;
v___x_3373_ = l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(v___x_3371_, v___x_3372_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3373_) == 0)
{
lean_object* v_a_3374_; uint8_t v___x_3375_; uint8_t v___x_3376_; lean_object* v___x_3377_; 
v_a_3374_ = lean_ctor_get(v___x_3373_, 0);
lean_inc(v_a_3374_);
lean_dec_ref_known(v___x_3373_, 1);
v___x_3375_ = 0;
v___x_3376_ = 1;
v___x_3377_ = l_Lean_Meta_mkForallFVars(v_xs_3358_, v_a_3370_, v___x_3375_, v___x_3372_, v___x_3372_, v___x_3376_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3377_) == 0)
{
lean_object* v_a_3378_; lean_object* v___x_3379_; 
v_a_3378_ = lean_ctor_get(v___x_3377_, 0);
lean_inc(v_a_3378_);
lean_dec_ref_known(v___x_3377_, 1);
v___x_3379_ = l_Lean_Meta_letToHave(v_a_3378_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3379_) == 0)
{
lean_object* v_a_3380_; lean_object* v___x_3381_; 
v_a_3380_ = lean_ctor_get(v___x_3379_, 0);
lean_inc(v_a_3380_);
lean_dec_ref_known(v___x_3379_, 1);
v___x_3381_ = l_Lean_Meta_mkLambdaFVars(v_xs_3358_, v_a_3374_, v___x_3375_, v___x_3372_, v___x_3375_, v___x_3372_, v___x_3376_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3381_) == 0)
{
lean_object* v_a_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; 
v_a_3382_ = lean_ctor_get(v___x_3381_, 0);
lean_inc(v_a_3382_);
lean_dec_ref_known(v___x_3381_, 1);
lean_inc_n(v_name_3357_, 2);
v___x_3383_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3383_, 0, v_name_3357_);
lean_ctor_set(v___x_3383_, 1, v_levelParams_3355_);
lean_ctor_set(v___x_3383_, 2, v_a_3380_);
v___x_3384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3384_, 0, v_name_3357_);
lean_ctor_set(v___x_3384_, 1, v___x_3365_);
v___x_3385_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3385_, 0, v___x_3383_);
lean_ctor_set(v___x_3385_, 1, v_a_3382_);
lean_ctor_set(v___x_3385_, 2, v___x_3384_);
v___x_3386_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3385_);
v___x_3387_ = l_Lean_addDecl(v___x_3386_, v___x_3375_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3387_) == 0)
{
lean_object* v___x_3388_; 
lean_dec_ref_known(v___x_3387_, 1);
v___x_3388_ = l_Lean_inferDefEqAttr(v_name_3357_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
return v___x_3388_;
}
else
{
lean_dec(v_name_3357_);
return v___x_3387_;
}
}
else
{
lean_object* v_a_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3396_; 
lean_dec(v_a_3380_);
lean_dec(v_name_3357_);
lean_dec(v_levelParams_3355_);
v_a_3389_ = lean_ctor_get(v___x_3381_, 0);
v_isSharedCheck_3396_ = !lean_is_exclusive(v___x_3381_);
if (v_isSharedCheck_3396_ == 0)
{
v___x_3391_ = v___x_3381_;
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_a_3389_);
lean_dec(v___x_3381_);
v___x_3391_ = lean_box(0);
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
v_resetjp_3390_:
{
lean_object* v___x_3394_; 
if (v_isShared_3392_ == 0)
{
v___x_3394_ = v___x_3391_;
goto v_reusejp_3393_;
}
else
{
lean_object* v_reuseFailAlloc_3395_; 
v_reuseFailAlloc_3395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3395_, 0, v_a_3389_);
v___x_3394_ = v_reuseFailAlloc_3395_;
goto v_reusejp_3393_;
}
v_reusejp_3393_:
{
return v___x_3394_;
}
}
}
}
else
{
lean_object* v_a_3397_; lean_object* v___x_3399_; uint8_t v_isShared_3400_; uint8_t v_isSharedCheck_3404_; 
lean_dec(v_a_3374_);
lean_dec(v_name_3357_);
lean_dec(v_levelParams_3355_);
v_a_3397_ = lean_ctor_get(v___x_3379_, 0);
v_isSharedCheck_3404_ = !lean_is_exclusive(v___x_3379_);
if (v_isSharedCheck_3404_ == 0)
{
v___x_3399_ = v___x_3379_;
v_isShared_3400_ = v_isSharedCheck_3404_;
goto v_resetjp_3398_;
}
else
{
lean_inc(v_a_3397_);
lean_dec(v___x_3379_);
v___x_3399_ = lean_box(0);
v_isShared_3400_ = v_isSharedCheck_3404_;
goto v_resetjp_3398_;
}
v_resetjp_3398_:
{
lean_object* v___x_3402_; 
if (v_isShared_3400_ == 0)
{
v___x_3402_ = v___x_3399_;
goto v_reusejp_3401_;
}
else
{
lean_object* v_reuseFailAlloc_3403_; 
v_reuseFailAlloc_3403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3403_, 0, v_a_3397_);
v___x_3402_ = v_reuseFailAlloc_3403_;
goto v_reusejp_3401_;
}
v_reusejp_3401_:
{
return v___x_3402_;
}
}
}
}
else
{
lean_object* v_a_3405_; lean_object* v___x_3407_; uint8_t v_isShared_3408_; uint8_t v_isSharedCheck_3412_; 
lean_dec(v_a_3374_);
lean_dec(v_name_3357_);
lean_dec(v_levelParams_3355_);
v_a_3405_ = lean_ctor_get(v___x_3377_, 0);
v_isSharedCheck_3412_ = !lean_is_exclusive(v___x_3377_);
if (v_isSharedCheck_3412_ == 0)
{
v___x_3407_ = v___x_3377_;
v_isShared_3408_ = v_isSharedCheck_3412_;
goto v_resetjp_3406_;
}
else
{
lean_inc(v_a_3405_);
lean_dec(v___x_3377_);
v___x_3407_ = lean_box(0);
v_isShared_3408_ = v_isSharedCheck_3412_;
goto v_resetjp_3406_;
}
v_resetjp_3406_:
{
lean_object* v___x_3410_; 
if (v_isShared_3408_ == 0)
{
v___x_3410_ = v___x_3407_;
goto v_reusejp_3409_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v_a_3405_);
v___x_3410_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3409_;
}
v_reusejp_3409_:
{
return v___x_3410_;
}
}
}
}
else
{
lean_object* v_a_3413_; lean_object* v___x_3415_; uint8_t v_isShared_3416_; uint8_t v_isSharedCheck_3420_; 
lean_dec(v_a_3370_);
lean_dec(v_name_3357_);
lean_dec(v_levelParams_3355_);
v_a_3413_ = lean_ctor_get(v___x_3373_, 0);
v_isSharedCheck_3420_ = !lean_is_exclusive(v___x_3373_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3415_ = v___x_3373_;
v_isShared_3416_ = v_isSharedCheck_3420_;
goto v_resetjp_3414_;
}
else
{
lean_inc(v_a_3413_);
lean_dec(v___x_3373_);
v___x_3415_ = lean_box(0);
v_isShared_3416_ = v_isSharedCheck_3420_;
goto v_resetjp_3414_;
}
v_resetjp_3414_:
{
lean_object* v___x_3418_; 
if (v_isShared_3416_ == 0)
{
v___x_3418_ = v___x_3415_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v_a_3413_);
v___x_3418_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
return v___x_3418_;
}
}
}
}
else
{
lean_object* v_a_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3428_; 
lean_dec(v_name_3357_);
lean_dec(v_declName_3356_);
lean_dec(v_levelParams_3355_);
v_a_3421_ = lean_ctor_get(v___x_3369_, 0);
v_isSharedCheck_3428_ = !lean_is_exclusive(v___x_3369_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3423_ = v___x_3369_;
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_a_3421_);
lean_dec(v___x_3369_);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0___boxed(lean_object* v_levelParams_3429_, lean_object* v_declName_3430_, lean_object* v_name_3431_, lean_object* v_xs_3432_, lean_object* v_body_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_){
_start:
{
lean_object* v_res_3439_; 
v_res_3439_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0(v_levelParams_3429_, v_declName_3430_, v_name_3431_, v_xs_3432_, v_body_3433_, v___y_3434_, v___y_3435_, v___y_3436_, v___y_3437_);
lean_dec(v___y_3437_);
lean_dec_ref(v___y_3436_);
lean_dec(v___y_3435_);
lean_dec_ref(v___y_3434_);
lean_dec_ref(v_xs_3432_);
return v_res_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4(lean_object* v_o_3440_, lean_object* v_k_3441_, uint8_t v_v_3442_){
_start:
{
lean_object* v_map_3443_; uint8_t v_hasTrace_3444_; lean_object* v___x_3446_; uint8_t v_isShared_3447_; uint8_t v_isSharedCheck_3458_; 
v_map_3443_ = lean_ctor_get(v_o_3440_, 0);
v_hasTrace_3444_ = lean_ctor_get_uint8(v_o_3440_, sizeof(void*)*1);
v_isSharedCheck_3458_ = !lean_is_exclusive(v_o_3440_);
if (v_isSharedCheck_3458_ == 0)
{
v___x_3446_ = v_o_3440_;
v_isShared_3447_ = v_isSharedCheck_3458_;
goto v_resetjp_3445_;
}
else
{
lean_inc(v_map_3443_);
lean_dec(v_o_3440_);
v___x_3446_ = lean_box(0);
v_isShared_3447_ = v_isSharedCheck_3458_;
goto v_resetjp_3445_;
}
v_resetjp_3445_:
{
lean_object* v___x_3448_; lean_object* v___x_3449_; 
v___x_3448_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_3448_, 0, v_v_3442_);
lean_inc(v_k_3441_);
v___x_3449_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_3441_, v___x_3448_, v_map_3443_);
if (v_hasTrace_3444_ == 0)
{
lean_object* v___x_3450_; uint8_t v___x_3451_; lean_object* v___x_3453_; 
v___x_3450_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__20));
v___x_3451_ = l_Lean_Name_isPrefixOf(v___x_3450_, v_k_3441_);
lean_dec(v_k_3441_);
if (v_isShared_3447_ == 0)
{
lean_ctor_set(v___x_3446_, 0, v___x_3449_);
v___x_3453_ = v___x_3446_;
goto v_reusejp_3452_;
}
else
{
lean_object* v_reuseFailAlloc_3454_; 
v_reuseFailAlloc_3454_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_3454_, 0, v___x_3449_);
v___x_3453_ = v_reuseFailAlloc_3454_;
goto v_reusejp_3452_;
}
v_reusejp_3452_:
{
lean_ctor_set_uint8(v___x_3453_, sizeof(void*)*1, v___x_3451_);
return v___x_3453_;
}
}
else
{
lean_object* v___x_3456_; 
lean_dec(v_k_3441_);
if (v_isShared_3447_ == 0)
{
lean_ctor_set(v___x_3446_, 0, v___x_3449_);
v___x_3456_ = v___x_3446_;
goto v_reusejp_3455_;
}
else
{
lean_object* v_reuseFailAlloc_3457_; 
v_reuseFailAlloc_3457_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_3457_, 0, v___x_3449_);
lean_ctor_set_uint8(v_reuseFailAlloc_3457_, sizeof(void*)*1, v_hasTrace_3444_);
v___x_3456_ = v_reuseFailAlloc_3457_;
goto v_reusejp_3455_;
}
v_reusejp_3455_:
{
return v___x_3456_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4___boxed(lean_object* v_o_3459_, lean_object* v_k_3460_, lean_object* v_v_3461_){
_start:
{
uint8_t v_v_boxed_3462_; lean_object* v_res_3463_; 
v_v_boxed_3462_ = lean_unbox(v_v_3461_);
v_res_3463_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4(v_o_3459_, v_k_3460_, v_v_boxed_3462_);
return v_res_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3(lean_object* v_opts_3464_, lean_object* v_opt_3465_, uint8_t v_val_3466_){
_start:
{
lean_object* v_name_3467_; lean_object* v___x_3468_; 
v_name_3467_ = lean_ctor_get(v_opt_3465_, 0);
lean_inc(v_name_3467_);
lean_dec_ref(v_opt_3465_);
v___x_3468_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3_spec__4(v_opts_3464_, v_name_3467_, v_val_3466_);
return v___x_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3___boxed(lean_object* v_opts_3469_, lean_object* v_opt_3470_, lean_object* v_val_3471_){
_start:
{
uint8_t v_val_boxed_3472_; lean_object* v_res_3473_; 
v_val_boxed_3472_ = lean_unbox(v_val_3471_);
v_res_3473_ = l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3(v_opts_3469_, v_opt_3470_, v_val_boxed_3472_);
return v_res_3473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize(lean_object* v_declName_3474_, lean_object* v_info_3475_, lean_object* v_name_3476_, lean_object* v_a_3477_, lean_object* v_a_3478_, lean_object* v_a_3479_, lean_object* v_a_3480_){
_start:
{
lean_object* v_toCold_3482_; lean_object* v_levelParams_3483_; lean_object* v_value_3484_; lean_object* v_currRecDepth_3485_; lean_object* v_ref_3486_; uint8_t v_suppressElabErrors_3487_; uint8_t v_checkDeprecated_3488_; uint8_t v_isRecordingDeps_3489_; lean_object* v_fileName_3490_; lean_object* v_fileMap_3491_; lean_object* v_options_3492_; lean_object* v_currNamespace_3493_; lean_object* v_openDecls_3494_; lean_object* v_initHeartbeats_3495_; lean_object* v_maxHeartbeats_3496_; lean_object* v_quotContext_3497_; lean_object* v_currMacroScope_3498_; lean_object* v_cancelTk_x3f_3499_; lean_object* v_inheritedTraceOptions_3500_; lean_object* v___f_3501_; uint8_t v___x_3502_; uint16_t v___y_3504_; lean_object* v___y_3505_; lean_object* v_fileName_3506_; lean_object* v_fileMap_3507_; lean_object* v_currNamespace_3508_; lean_object* v_openDecls_3509_; lean_object* v_initHeartbeats_3510_; lean_object* v_maxHeartbeats_3511_; lean_object* v_quotContext_3512_; lean_object* v_currMacroScope_3513_; lean_object* v_cancelTk_x3f_3514_; lean_object* v_inheritedTraceOptions_3515_; lean_object* v_currRecDepth_3516_; lean_object* v_ref_3517_; uint8_t v_suppressElabErrors_3518_; uint8_t v_checkDeprecated_3519_; uint8_t v_isRecordingDeps_3520_; lean_object* v___y_3521_; uint16_t v___y_3528_; uint8_t v___y_3529_; lean_object* v___y_3530_; lean_object* v___y_3553_; 
v_toCold_3482_ = lean_ctor_get(v_a_3479_, 0);
v_levelParams_3483_ = lean_ctor_get(v_info_3475_, 1);
lean_inc(v_levelParams_3483_);
v_value_3484_ = lean_ctor_get(v_info_3475_, 3);
lean_inc_ref(v_value_3484_);
lean_dec_ref(v_info_3475_);
v_currRecDepth_3485_ = lean_ctor_get(v_a_3479_, 1);
v_ref_3486_ = lean_ctor_get(v_a_3479_, 2);
v_suppressElabErrors_3487_ = lean_ctor_get_uint8(v_a_3479_, sizeof(void*)*3 + 2);
v_checkDeprecated_3488_ = lean_ctor_get_uint8(v_a_3479_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3489_ = lean_ctor_get_uint8(v_a_3479_, sizeof(void*)*3 + 4);
v_fileName_3490_ = lean_ctor_get(v_toCold_3482_, 0);
v_fileMap_3491_ = lean_ctor_get(v_toCold_3482_, 1);
v_options_3492_ = lean_ctor_get(v_toCold_3482_, 2);
v_currNamespace_3493_ = lean_ctor_get(v_toCold_3482_, 4);
v_openDecls_3494_ = lean_ctor_get(v_toCold_3482_, 5);
v_initHeartbeats_3495_ = lean_ctor_get(v_toCold_3482_, 6);
v_maxHeartbeats_3496_ = lean_ctor_get(v_toCold_3482_, 7);
v_quotContext_3497_ = lean_ctor_get(v_toCold_3482_, 8);
v_currMacroScope_3498_ = lean_ctor_get(v_toCold_3482_, 9);
v_cancelTk_x3f_3499_ = lean_ctor_get(v_toCold_3482_, 10);
v_inheritedTraceOptions_3500_ = lean_ctor_get(v_toCold_3482_, 11);
v___f_3501_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3501_, 0, v_levelParams_3483_);
lean_closure_set(v___f_3501_, 1, v_declName_3474_);
lean_closure_set(v___f_3501_, 2, v_name_3476_);
v___x_3502_ = 0;
if (v_isRecordingDeps_3489_ == 0)
{
lean_object* v___x_3563_; lean_object* v___x_3564_; 
v___x_3563_ = l_Lean_Meta_tactic_hygienic;
lean_inc_ref(v_options_3492_);
v___x_3564_ = l_Lean_Option_set___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__3(v_options_3492_, v___x_3563_, v_isRecordingDeps_3489_);
v___y_3553_ = v___x_3564_;
goto v___jp_3552_;
}
else
{
lean_object* v___x_3565_; 
lean_inc_ref(v_options_3492_);
v___x_3565_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_3492_);
v___y_3553_ = v___x_3565_;
goto v___jp_3552_;
}
v___jp_3503_:
{
lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; 
v___x_3522_ = l_Lean_maxRecDepth;
v___x_3523_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go_spec__5_spec__8(v___y_3505_, v___x_3522_);
v___x_3524_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3524_, 0, v_fileName_3506_);
lean_ctor_set(v___x_3524_, 1, v_fileMap_3507_);
lean_ctor_set(v___x_3524_, 2, v___y_3505_);
lean_ctor_set(v___x_3524_, 3, v___x_3523_);
lean_ctor_set(v___x_3524_, 4, v_currNamespace_3508_);
lean_ctor_set(v___x_3524_, 5, v_openDecls_3509_);
lean_ctor_set(v___x_3524_, 6, v_initHeartbeats_3510_);
lean_ctor_set(v___x_3524_, 7, v_maxHeartbeats_3511_);
lean_ctor_set(v___x_3524_, 8, v_quotContext_3512_);
lean_ctor_set(v___x_3524_, 9, v_currMacroScope_3513_);
lean_ctor_set(v___x_3524_, 10, v_cancelTk_x3f_3514_);
lean_ctor_set(v___x_3524_, 11, v_inheritedTraceOptions_3515_);
lean_inc(v_ref_3517_);
lean_inc(v_currRecDepth_3516_);
v___x_3525_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3525_, 0, v___x_3524_);
lean_ctor_set(v___x_3525_, 1, v_currRecDepth_3516_);
lean_ctor_set(v___x_3525_, 2, v_ref_3517_);
lean_ctor_set_uint16(v___x_3525_, sizeof(void*)*3, v___y_3504_);
lean_ctor_set_uint8(v___x_3525_, sizeof(void*)*3 + 2, v_suppressElabErrors_3518_);
lean_ctor_set_uint8(v___x_3525_, sizeof(void*)*3 + 3, v_checkDeprecated_3519_);
lean_ctor_set_uint8(v___x_3525_, sizeof(void*)*3 + 4, v_isRecordingDeps_3520_);
v___x_3526_ = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__2___redArg(v_value_3484_, v___f_3501_, v___x_3502_, v_a_3477_, v_a_3478_, v___x_3525_, v___y_3521_);
lean_dec_ref_known(v___x_3525_, 3);
return v___x_3526_;
}
v___jp_3527_:
{
lean_object* v___x_3531_; lean_object* v_env_3532_; lean_object* v_nextMacroScope_3533_; lean_object* v_ngen_3534_; lean_object* v_auxDeclNGen_3535_; lean_object* v_traceState_3536_; lean_object* v_recordedDeps_3537_; lean_object* v_messages_3538_; lean_object* v_infoState_3539_; lean_object* v_snapshotTasks_3540_; lean_object* v___x_3542_; uint8_t v_isShared_3543_; uint8_t v_isSharedCheck_3550_; 
v___x_3531_ = lean_st_ref_take(v_a_3480_);
v_env_3532_ = lean_ctor_get(v___x_3531_, 0);
v_nextMacroScope_3533_ = lean_ctor_get(v___x_3531_, 1);
v_ngen_3534_ = lean_ctor_get(v___x_3531_, 2);
v_auxDeclNGen_3535_ = lean_ctor_get(v___x_3531_, 3);
v_traceState_3536_ = lean_ctor_get(v___x_3531_, 4);
v_recordedDeps_3537_ = lean_ctor_get(v___x_3531_, 6);
v_messages_3538_ = lean_ctor_get(v___x_3531_, 7);
v_infoState_3539_ = lean_ctor_get(v___x_3531_, 8);
v_snapshotTasks_3540_ = lean_ctor_get(v___x_3531_, 9);
v_isSharedCheck_3550_ = !lean_is_exclusive(v___x_3531_);
if (v_isSharedCheck_3550_ == 0)
{
lean_object* v_unused_3551_; 
v_unused_3551_ = lean_ctor_get(v___x_3531_, 5);
lean_dec(v_unused_3551_);
v___x_3542_ = v___x_3531_;
v_isShared_3543_ = v_isSharedCheck_3550_;
goto v_resetjp_3541_;
}
else
{
lean_inc(v_snapshotTasks_3540_);
lean_inc(v_infoState_3539_);
lean_inc(v_messages_3538_);
lean_inc(v_recordedDeps_3537_);
lean_inc(v_traceState_3536_);
lean_inc(v_auxDeclNGen_3535_);
lean_inc(v_ngen_3534_);
lean_inc(v_nextMacroScope_3533_);
lean_inc(v_env_3532_);
lean_dec(v___x_3531_);
v___x_3542_ = lean_box(0);
v_isShared_3543_ = v_isSharedCheck_3550_;
goto v_resetjp_3541_;
}
v_resetjp_3541_:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3547_; 
v___x_3544_ = l_Lean_Kernel_enableDiag(v_env_3532_, v___y_3529_);
v___x_3545_ = lean_obj_once(&l_Lean_Elab_Structural_registerEqnsInfo___closed__1, &l_Lean_Elab_Structural_registerEqnsInfo___closed__1_once, _init_l_Lean_Elab_Structural_registerEqnsInfo___closed__1);
if (v_isShared_3543_ == 0)
{
lean_ctor_set(v___x_3542_, 5, v___x_3545_);
lean_ctor_set(v___x_3542_, 0, v___x_3544_);
v___x_3547_ = v___x_3542_;
goto v_reusejp_3546_;
}
else
{
lean_object* v_reuseFailAlloc_3549_; 
v_reuseFailAlloc_3549_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3549_, 0, v___x_3544_);
lean_ctor_set(v_reuseFailAlloc_3549_, 1, v_nextMacroScope_3533_);
lean_ctor_set(v_reuseFailAlloc_3549_, 2, v_ngen_3534_);
lean_ctor_set(v_reuseFailAlloc_3549_, 3, v_auxDeclNGen_3535_);
lean_ctor_set(v_reuseFailAlloc_3549_, 4, v_traceState_3536_);
lean_ctor_set(v_reuseFailAlloc_3549_, 5, v___x_3545_);
lean_ctor_set(v_reuseFailAlloc_3549_, 6, v_recordedDeps_3537_);
lean_ctor_set(v_reuseFailAlloc_3549_, 7, v_messages_3538_);
lean_ctor_set(v_reuseFailAlloc_3549_, 8, v_infoState_3539_);
lean_ctor_set(v_reuseFailAlloc_3549_, 9, v_snapshotTasks_3540_);
v___x_3547_ = v_reuseFailAlloc_3549_;
goto v_reusejp_3546_;
}
v_reusejp_3546_:
{
lean_object* v___x_3548_; 
v___x_3548_ = lean_st_ref_put(v_a_3480_, v___x_3547_);
lean_inc_ref(v_inheritedTraceOptions_3500_);
lean_inc(v_cancelTk_x3f_3499_);
lean_inc(v_currMacroScope_3498_);
lean_inc(v_quotContext_3497_);
lean_inc(v_maxHeartbeats_3496_);
lean_inc(v_initHeartbeats_3495_);
lean_inc(v_openDecls_3494_);
lean_inc(v_currNamespace_3493_);
lean_inc_ref(v_fileMap_3491_);
lean_inc_ref(v_fileName_3490_);
v___y_3504_ = v___y_3528_;
v___y_3505_ = v___y_3530_;
v_fileName_3506_ = v_fileName_3490_;
v_fileMap_3507_ = v_fileMap_3491_;
v_currNamespace_3508_ = v_currNamespace_3493_;
v_openDecls_3509_ = v_openDecls_3494_;
v_initHeartbeats_3510_ = v_initHeartbeats_3495_;
v_maxHeartbeats_3511_ = v_maxHeartbeats_3496_;
v_quotContext_3512_ = v_quotContext_3497_;
v_currMacroScope_3513_ = v_currMacroScope_3498_;
v_cancelTk_x3f_3514_ = v_cancelTk_x3f_3499_;
v_inheritedTraceOptions_3515_ = v_inheritedTraceOptions_3500_;
v_currRecDepth_3516_ = v_currRecDepth_3485_;
v_ref_3517_ = v_ref_3486_;
v_suppressElabErrors_3518_ = v_suppressElabErrors_3487_;
v_checkDeprecated_3519_ = v_checkDeprecated_3488_;
v_isRecordingDeps_3520_ = v_isRecordingDeps_3489_;
v___y_3521_ = v_a_3480_;
goto v___jp_3503_;
}
}
}
v___jp_3552_:
{
uint16_t v___x_3554_; lean_object* v___x_3555_; lean_object* v_env_3556_; uint8_t v___x_3557_; uint16_t v___x_3558_; uint16_t v___x_3559_; uint16_t v___x_3560_; uint8_t v___x_3561_; 
v___x_3554_ = l_Lean_OptionFlags_ofOptions(v___y_3553_);
v___x_3555_ = lean_st_ref_get(v_a_3480_);
v_env_3556_ = lean_ctor_get(v___x_3555_, 0);
lean_inc_ref(v_env_3556_);
lean_dec(v___x_3555_);
v___x_3557_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3556_);
lean_dec_ref(v_env_3556_);
v___x_3558_ = 512;
v___x_3559_ = lean_uint16_land(v___x_3554_, v___x_3558_);
v___x_3560_ = 0;
v___x_3561_ = lean_uint16_dec_eq(v___x_3559_, v___x_3560_);
if (v___x_3561_ == 0)
{
if (v___x_3557_ == 0)
{
uint8_t v___x_3562_; 
v___x_3562_ = 1;
v___y_3528_ = v___x_3554_;
v___y_3529_ = v___x_3562_;
v___y_3530_ = v___y_3553_;
goto v___jp_3527_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_3500_);
lean_inc(v_cancelTk_x3f_3499_);
lean_inc(v_currMacroScope_3498_);
lean_inc(v_quotContext_3497_);
lean_inc(v_maxHeartbeats_3496_);
lean_inc(v_initHeartbeats_3495_);
lean_inc(v_openDecls_3494_);
lean_inc(v_currNamespace_3493_);
lean_inc_ref(v_fileMap_3491_);
lean_inc_ref(v_fileName_3490_);
v___y_3504_ = v___x_3554_;
v___y_3505_ = v___y_3553_;
v_fileName_3506_ = v_fileName_3490_;
v_fileMap_3507_ = v_fileMap_3491_;
v_currNamespace_3508_ = v_currNamespace_3493_;
v_openDecls_3509_ = v_openDecls_3494_;
v_initHeartbeats_3510_ = v_initHeartbeats_3495_;
v_maxHeartbeats_3511_ = v_maxHeartbeats_3496_;
v_quotContext_3512_ = v_quotContext_3497_;
v_currMacroScope_3513_ = v_currMacroScope_3498_;
v_cancelTk_x3f_3514_ = v_cancelTk_x3f_3499_;
v_inheritedTraceOptions_3515_ = v_inheritedTraceOptions_3500_;
v_currRecDepth_3516_ = v_currRecDepth_3485_;
v_ref_3517_ = v_ref_3486_;
v_suppressElabErrors_3518_ = v_suppressElabErrors_3487_;
v_checkDeprecated_3519_ = v_checkDeprecated_3488_;
v_isRecordingDeps_3520_ = v_isRecordingDeps_3489_;
v___y_3521_ = v_a_3480_;
goto v___jp_3503_;
}
}
else
{
if (v___x_3557_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_3500_);
lean_inc(v_cancelTk_x3f_3499_);
lean_inc(v_currMacroScope_3498_);
lean_inc(v_quotContext_3497_);
lean_inc(v_maxHeartbeats_3496_);
lean_inc(v_initHeartbeats_3495_);
lean_inc(v_openDecls_3494_);
lean_inc(v_currNamespace_3493_);
lean_inc_ref(v_fileMap_3491_);
lean_inc_ref(v_fileName_3490_);
v___y_3504_ = v___x_3554_;
v___y_3505_ = v___y_3553_;
v_fileName_3506_ = v_fileName_3490_;
v_fileMap_3507_ = v_fileMap_3491_;
v_currNamespace_3508_ = v_currNamespace_3493_;
v_openDecls_3509_ = v_openDecls_3494_;
v_initHeartbeats_3510_ = v_initHeartbeats_3495_;
v_maxHeartbeats_3511_ = v_maxHeartbeats_3496_;
v_quotContext_3512_ = v_quotContext_3497_;
v_currMacroScope_3513_ = v_currMacroScope_3498_;
v_cancelTk_x3f_3514_ = v_cancelTk_x3f_3499_;
v_inheritedTraceOptions_3515_ = v_inheritedTraceOptions_3500_;
v_currRecDepth_3516_ = v_currRecDepth_3485_;
v_ref_3517_ = v_ref_3486_;
v_suppressElabErrors_3518_ = v_suppressElabErrors_3487_;
v_checkDeprecated_3519_ = v_checkDeprecated_3488_;
v_isRecordingDeps_3520_ = v_isRecordingDeps_3489_;
v___y_3521_ = v_a_3480_;
goto v___jp_3503_;
}
else
{
v___y_3528_ = v___x_3554_;
v___y_3529_ = v___x_3502_;
v___y_3530_ = v___y_3553_;
goto v___jp_3527_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___boxed(lean_object* v_declName_3566_, lean_object* v_info_3567_, lean_object* v_name_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_){
_start:
{
lean_object* v_res_3574_; 
v_res_3574_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize(v_declName_3566_, v_info_3567_, v_name_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_);
lean_dec(v_a_3572_);
lean_dec_ref(v_a_3571_);
lean_dec(v_a_3570_);
lean_dec_ref(v_a_3569_);
return v_res_3574_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1(lean_object* v_00_u03b1_3575_, lean_object* v_x_3576_, uint8_t v_when_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_){
_start:
{
lean_object* v___x_3583_; 
v___x_3583_ = l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___redArg(v_x_3576_, v_when_3577_, v___y_3578_, v___y_3579_, v___y_3580_, v___y_3581_);
return v___x_3583_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1___boxed(lean_object* v_00_u03b1_3584_, lean_object* v_x_3585_, lean_object* v_when_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_){
_start:
{
uint8_t v_when_boxed_3592_; lean_object* v_res_3593_; 
v_when_boxed_3592_ = lean_unbox(v_when_3586_);
v_res_3593_ = l_Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1(v_00_u03b1_3584_, v_x_3585_, v_when_boxed_3592_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_);
lean_dec(v___y_3590_);
lean_dec_ref(v___y_3589_);
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3587_);
return v_res_3593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_3594_){
_start:
{
lean_object* v___x_3595_; 
v___x_3595_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__3);
return v___x_3595_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1(lean_object* v_00_u03b1_3596_, lean_object* v_x_3597_, uint8_t v_isExporting_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_){
_start:
{
lean_object* v___x_3604_; 
v___x_3604_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg(v_x_3597_, v_isExporting_3598_, v___y_3599_, v___y_3600_, v___y_3601_, v___y_3602_);
return v___x_3604_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___boxed(lean_object* v_00_u03b1_3605_, lean_object* v_x_3606_, lean_object* v_isExporting_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_){
_start:
{
uint8_t v_isExporting_boxed_3613_; lean_object* v_res_3614_; 
v_isExporting_boxed_3613_ = lean_unbox(v_isExporting_3607_);
v_res_3614_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1(v_00_u03b1_3605_, v_x_3606_, v_isExporting_boxed_3613_, v___y_3608_, v___y_3609_, v___y_3610_, v___y_3611_);
lean_dec(v___y_3611_);
lean_dec_ref(v___y_3610_);
lean_dec(v___y_3609_);
lean_dec_ref(v___y_3608_);
return v_res_3614_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_3615_){
_start:
{
lean_object* v___x_3616_; 
v___x_3616_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0);
return v___x_3616_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg(){
_start:
{
lean_object* v___x_3618_; 
v___x_3618_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0);
return v___x_3618_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v___dummy_3619_){
_start:
{
lean_object* v_res_3620_; 
v_res_3620_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3___redArg();
return v_res_3620_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_3621_){
_start:
{
lean_object* v___x_3622_; 
v___x_3622_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize_spec__1_spec__1___redArg___closed__0);
return v___x_3622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq(lean_object* v_declName_3623_, lean_object* v_info_3624_, lean_object* v_a_3625_, lean_object* v_a_3626_, lean_object* v_a_3627_, lean_object* v_a_3628_){
_start:
{
lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v_env_3632_; lean_object* v_declName_3633_; lean_object* v_declNames_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; 
v___x_3630_ = lean_box(0);
v___x_3631_ = lean_st_ref_get(v_a_3628_);
v_env_3632_ = lean_ctor_get(v___x_3631_, 0);
lean_inc_ref(v_env_3632_);
lean_dec(v___x_3631_);
v_declName_3633_ = lean_ctor_get(v_info_3624_, 0);
v_declNames_3634_ = lean_ctor_get(v_info_3624_, 5);
v___x_3635_ = l_Lean_Meta_unfoldThmSuffix;
lean_inc(v_declName_3633_);
v___x_3636_ = l_Lean_Meta_mkEqLikeNameFor(v_env_3632_, v_declName_3633_, v___x_3635_);
v___x_3637_ = lean_unsigned_to_nat(0u);
v___x_3638_ = lean_array_get(v___x_3630_, v_declNames_3634_, v___x_3637_);
lean_inc_n(v___x_3636_, 2);
lean_inc(v_declName_3623_);
v___x_3639_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq_doRealize___boxed), 8, 3);
lean_closure_set(v___x_3639_, 0, v_declName_3623_);
lean_closure_set(v___x_3639_, 1, v_info_3624_);
lean_closure_set(v___x_3639_, 2, v___x_3636_);
v___x_3640_ = lean_alloc_closure((void*)(l_Lean_Meta_withEqnOptions___boxed), 8, 3);
lean_closure_set(v___x_3640_, 0, lean_box(0));
lean_closure_set(v___x_3640_, 1, v_declName_3623_);
lean_closure_set(v___x_3640_, 2, v___x_3639_);
v___x_3641_ = l_Lean_Meta_realizeConst(v___x_3638_, v___x_3636_, v___x_3640_, v_a_3625_, v_a_3626_, v_a_3627_, v_a_3628_);
if (lean_ptr_tag(v___x_3641_) == 0)
{
lean_object* v___x_3643_; uint8_t v_isShared_3644_; uint8_t v_isSharedCheck_3648_; 
v_isSharedCheck_3648_ = !lean_is_exclusive(v___x_3641_);
if (v_isSharedCheck_3648_ == 0)
{
lean_object* v_unused_3649_; 
v_unused_3649_ = lean_ctor_get(v___x_3641_, 0);
lean_dec(v_unused_3649_);
v___x_3643_ = v___x_3641_;
v_isShared_3644_ = v_isSharedCheck_3648_;
goto v_resetjp_3642_;
}
else
{
lean_dec(v___x_3641_);
v___x_3643_ = lean_box(0);
v_isShared_3644_ = v_isSharedCheck_3648_;
goto v_resetjp_3642_;
}
v_resetjp_3642_:
{
lean_object* v___x_3646_; 
if (v_isShared_3644_ == 0)
{
lean_ctor_set(v___x_3643_, 0, v___x_3636_);
v___x_3646_ = v___x_3643_;
goto v_reusejp_3645_;
}
else
{
lean_object* v_reuseFailAlloc_3647_; 
v_reuseFailAlloc_3647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3647_, 0, v___x_3636_);
v___x_3646_ = v_reuseFailAlloc_3647_;
goto v_reusejp_3645_;
}
v_reusejp_3645_:
{
return v___x_3646_;
}
}
}
else
{
lean_object* v_a_3650_; lean_object* v___x_3652_; uint8_t v_isShared_3653_; uint8_t v_isSharedCheck_3657_; 
lean_dec(v___x_3636_);
v_a_3650_ = lean_ctor_get(v___x_3641_, 0);
v_isSharedCheck_3657_ = !lean_is_exclusive(v___x_3641_);
if (v_isSharedCheck_3657_ == 0)
{
v___x_3652_ = v___x_3641_;
v_isShared_3653_ = v_isSharedCheck_3657_;
goto v_resetjp_3651_;
}
else
{
lean_inc(v_a_3650_);
lean_dec(v___x_3641_);
v___x_3652_ = lean_box(0);
v_isShared_3653_ = v_isSharedCheck_3657_;
goto v_resetjp_3651_;
}
v_resetjp_3651_:
{
lean_object* v___x_3655_; 
if (v_isShared_3653_ == 0)
{
v___x_3655_ = v___x_3652_;
goto v_reusejp_3654_;
}
else
{
lean_object* v_reuseFailAlloc_3656_; 
v_reuseFailAlloc_3656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3656_, 0, v_a_3650_);
v___x_3655_ = v_reuseFailAlloc_3656_;
goto v_reusejp_3654_;
}
v_reusejp_3654_:
{
return v___x_3655_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq___boxed(lean_object* v_declName_3658_, lean_object* v_info_3659_, lean_object* v_a_3660_, lean_object* v_a_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_){
_start:
{
lean_object* v_res_3665_; 
v_res_3665_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq(v_declName_3658_, v_info_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_);
lean_dec(v_a_3663_);
lean_dec_ref(v_a_3662_);
lean_dec(v_a_3661_);
lean_dec_ref(v_a_3660_);
return v_res_3665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f(lean_object* v_declName_3666_, lean_object* v_a_3667_, lean_object* v_a_3668_, lean_object* v_a_3669_, lean_object* v_a_3670_){
_start:
{
lean_object* v___x_3672_; lean_object* v_env_3673_; lean_object* v___x_3674_; lean_object* v_toEnvExtension_3675_; lean_object* v_asyncMode_3676_; uint8_t v___x_3677_; lean_object* v___x_3678_; 
v___x_3672_ = lean_st_ref_get(v_a_3670_);
v_env_3673_ = lean_ctor_get(v___x_3672_, 0);
lean_inc_ref(v_env_3673_);
lean_dec(v___x_3672_);
v___x_3674_ = l_Lean_Elab_Structural_eqnInfoExt;
v_toEnvExtension_3675_ = lean_ctor_get(v___x_3674_, 0);
v_asyncMode_3676_ = lean_ctor_get(v_toEnvExtension_3675_, 2);
v___x_3677_ = 0;
lean_inc(v_declName_3666_);
v___x_3678_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_3674_, v_env_3673_, v_declName_3666_, v_asyncMode_3676_, v___x_3677_);
lean_dec_ref(v_env_3673_);
if (lean_obj_tag(v___x_3678_) == 1)
{
lean_object* v_val_3679_; lean_object* v___x_3681_; uint8_t v_isShared_3682_; uint8_t v_isSharedCheck_3703_; 
v_val_3679_ = lean_ctor_get(v___x_3678_, 0);
v_isSharedCheck_3703_ = !lean_is_exclusive(v___x_3678_);
if (v_isSharedCheck_3703_ == 0)
{
v___x_3681_ = v___x_3678_;
v_isShared_3682_ = v_isSharedCheck_3703_;
goto v_resetjp_3680_;
}
else
{
lean_inc(v_val_3679_);
lean_dec(v___x_3678_);
v___x_3681_ = lean_box(0);
v_isShared_3682_ = v_isSharedCheck_3703_;
goto v_resetjp_3680_;
}
v_resetjp_3680_:
{
lean_object* v___x_3683_; 
v___x_3683_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkUnfoldEq(v_declName_3666_, v_val_3679_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
if (lean_ptr_tag(v___x_3683_) == 0)
{
lean_object* v_a_3684_; lean_object* v___x_3686_; uint8_t v_isShared_3687_; uint8_t v_isSharedCheck_3694_; 
v_a_3684_ = lean_ctor_get(v___x_3683_, 0);
v_isSharedCheck_3694_ = !lean_is_exclusive(v___x_3683_);
if (v_isSharedCheck_3694_ == 0)
{
v___x_3686_ = v___x_3683_;
v_isShared_3687_ = v_isSharedCheck_3694_;
goto v_resetjp_3685_;
}
else
{
lean_inc(v_a_3684_);
lean_dec(v___x_3683_);
v___x_3686_ = lean_box(0);
v_isShared_3687_ = v_isSharedCheck_3694_;
goto v_resetjp_3685_;
}
v_resetjp_3685_:
{
lean_object* v___x_3689_; 
if (v_isShared_3682_ == 0)
{
lean_ctor_set(v___x_3681_, 0, v_a_3684_);
v___x_3689_ = v___x_3681_;
goto v_reusejp_3688_;
}
else
{
lean_object* v_reuseFailAlloc_3693_; 
v_reuseFailAlloc_3693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3693_, 0, v_a_3684_);
v___x_3689_ = v_reuseFailAlloc_3693_;
goto v_reusejp_3688_;
}
v_reusejp_3688_:
{
lean_object* v___x_3691_; 
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 0, v___x_3689_);
v___x_3691_ = v___x_3686_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v___x_3689_);
v___x_3691_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
return v___x_3691_;
}
}
}
}
else
{
lean_object* v_a_3695_; lean_object* v___x_3697_; uint8_t v_isShared_3698_; uint8_t v_isSharedCheck_3702_; 
lean_del_object(v___x_3681_);
v_a_3695_ = lean_ctor_get(v___x_3683_, 0);
v_isSharedCheck_3702_ = !lean_is_exclusive(v___x_3683_);
if (v_isSharedCheck_3702_ == 0)
{
v___x_3697_ = v___x_3683_;
v_isShared_3698_ = v_isSharedCheck_3702_;
goto v_resetjp_3696_;
}
else
{
lean_inc(v_a_3695_);
lean_dec(v___x_3683_);
v___x_3697_ = lean_box(0);
v_isShared_3698_ = v_isSharedCheck_3702_;
goto v_resetjp_3696_;
}
v_resetjp_3696_:
{
lean_object* v___x_3700_; 
if (v_isShared_3698_ == 0)
{
v___x_3700_ = v___x_3697_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3701_; 
v_reuseFailAlloc_3701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3701_, 0, v_a_3695_);
v___x_3700_ = v_reuseFailAlloc_3701_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
return v___x_3700_;
}
}
}
}
}
else
{
lean_object* v___x_3704_; lean_object* v___x_3705_; 
lean_dec(v___x_3678_);
lean_dec(v_declName_3666_);
v___x_3704_ = lean_box(0);
v___x_3705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3705_, 0, v___x_3704_);
return v___x_3705_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f___boxed(lean_object* v_declName_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_){
_start:
{
lean_object* v_res_3712_; 
v_res_3712_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f(v_declName_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_);
lean_dec(v_a_3710_);
lean_dec_ref(v_a_3709_);
lean_dec(v_a_3708_);
lean_dec_ref(v_a_3707_);
return v_res_3712_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; 
v___x_3770_ = lean_unsigned_to_nat(2295916746u);
v___x_3771_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_));
v___x_3772_ = l_Lean_Name_num___override(v___x_3771_, v___x_3770_);
return v___x_3772_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; 
v___x_3774_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_));
v___x_3775_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_);
v___x_3776_ = l_Lean_Name_str___override(v___x_3775_, v___x_3774_);
return v___x_3776_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; 
v___x_3778_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_));
v___x_3779_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_);
v___x_3780_ = l_Lean_Name_str___override(v___x_3779_, v___x_3778_);
return v___x_3780_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; 
v___x_3781_ = lean_unsigned_to_nat(2u);
v___x_3782_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_);
v___x_3783_ = l_Lean_Name_num___override(v___x_3782_, v___x_3781_);
return v___x_3783_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3785_; lean_object* v___x_3786_; 
v___x_3785_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_));
v___x_3786_ = l_Lean_Meta_registerGetUnfoldEqnFn(v___x_3785_);
if (lean_ptr_tag(v___x_3786_) == 0)
{
lean_object* v___x_3787_; uint8_t v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; 
lean_dec_ref_known(v___x_3786_, 1);
v___x_3787_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_mkProof_go___closed__18));
v___x_3788_ = 0;
v___x_3789_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_, &l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_);
v___x_3790_ = l_Lean_registerTraceClass(v___x_3787_, v___x_3788_, v___x_3789_);
return v___x_3790_;
}
else
{
return v___x_3786_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2____boxed(lean_object* v_a_3791_){
_start:
{
lean_object* v_res_3792_; 
v_res_3792_ = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_();
return v_res_3792_;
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
res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_Structural_eqnInfoExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_Structural_eqnInfoExt);
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2295916746____hygCtx___hyg_2_();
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
